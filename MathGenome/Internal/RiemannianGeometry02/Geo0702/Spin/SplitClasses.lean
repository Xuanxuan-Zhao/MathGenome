import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.SplitClasses
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.ProjectiveFibre
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.ProjectiveFormula
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.RelativeCupProduct

import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.StiefelWhitney
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

noncomputable section

namespace Geo0702.Spin.SplitClasses

open CategoryTheory
open scoped DirectSum TensorProduct
open P202Specs.CupProduct (H HStar CohomologyRing NaturalCohomologyRing hPullback)
open P202Specs.CohomologyPairs (cochainSequence ordinaryCohomologyFunctor)
open P202Specs.RelativeSingularChains (Pair)
open P202Specs.RelativeCupProduct (HR forget TwoSubspaces NaturalRelativeCupProduct)
open Specs.Geo0702.Spin.ProjectiveFormula (F₂)
open Specs.Geo0702.Spin.SplitClasses

universe u

private theorem product_of {X : TopCat.{u}} (C : CohomologyRing F₂ X)
    (p q : ℕ) (a : H F₂ X p) (b : H F₂ X q) :
    letI := C.gradedRing
    DirectSum.of (H F₂ X) p a * DirectSum.of (H F₂ X) q b =
      DirectSum.of (H F₂ X) (p+q) (C.product p q a b) := by
  letI := C.gradedRing
  rw [DirectSum.of_mul_of, C.product_eq]

@[instance_reducible] private def commRing {X : TopCat.{u}} (C : CohomologyRing F₂ X) :
    CommRing (HStar F₂ X) := by
  letI := C.gradedRing
  refine { (inferInstance : Ring (HStar F₂ X)) with mul_comm := ?_ }
  intro a b
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a a' ha ha' => simp only [add_mul, mul_add, ha, ha']
  | of p a =>
    induction b using DirectSum.induction_on with
    | zero => simp
    | add b b' hb hb' => simp only [mul_add, add_mul, hb, hb']
    | of q b =>
      rw [product_of C, product_of C]
      apply DirectSum.of_eq_of_gradedMonoid_eq
      have h := C.graded_commutative p q a b
      rw [← Int.cast_smul_eq_zsmul F₂, Int.cast_pow, Int.cast_neg, Int.cast_one,
        show (-1 : F₂) = 1 by decide, one_pow, one_smul] at h
      exact h

/-- The middle exactness of the cohomology sequence of a pair. -/
private theorem pair_exact (P : Pair.{u}) (n : ℕ) :
    Function.Exact (forget F₂ P n) (hPullback F₂ P.inclusion n) := by
  obtain ⟨_, h, _⟩ := P202.RelativeCupProduct.pairLongExact.{0,u} F₂
  let S := cochainSequence F₂ F₂ P
  let f := HomologicalComplex.homologyMap S.f (n : ℤ)
  let g := HomologicalComplex.homologyMap S.g (n : ℤ)
  have hz : f ≫ g = 0 := by
    rw [← HomologicalComplex.homologyMap_comp, S.zero, HomologicalComplex.homologyMap_zero]
  let K := ShortComplex.mk f g hz
  have hK : K.Exact :=
    (ShortComplex.exact_iff_exact_toComposableArrows K).mpr ((h P).1 n)
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact K).mp hK

private theorem forget_univ {X : TopCat.{u}} (n : ℕ)
    (a : HR F₂ (⟨X, Set.univ⟩ : Pair.{u}) n) :
    forget F₂ (⟨X, Set.univ⟩ : Pair.{u}) n a = 0 := by
  let P : Pair.{u} := ⟨X, Set.univ⟩
  let r : X ⟶ P.sub := TopCat.ofHom
    ⟨fun x => ⟨x, Set.mem_univ x⟩, continuous_id.subtype_mk _⟩
  have hcomp : r ≫ P.inclusion = 𝟙 X := by ext x; rfl
  have h := (pair_exact P n (forget F₂ P n a)).mpr ⟨a, rfl⟩
  have hl : (hPullback F₂ r n).comp (hPullback F₂ P.inclusion n) = LinearMap.id := by
    let F := ordinaryCohomologyFunctor F₂ F₂ (n : ℤ)
    change (F.map P.inclusion.op ≫ F.map r.op).hom = _
    rw [← F.map_comp, ← op_comp, hcomp, op_id, F.map_id]
    rfl
  have hh := DFunLike.congr_fun hl (forget F₂ P n a)
  change hPullback F₂ r n (hPullback F₂ P.inclusion n (forget F₂ P n a)) =
    forget F₂ P n a at hh
  rw [h, map_zero] at hh
  exact hh.symm

private theorem product_lifts {X : TopCat.{u}} (C : CohomologyRing F₂ X)
    {ι : Type*} (V : ι → Set X) (hV : ∀ i, IsOpen (V i)) (x : ι → H F₂ X 1)
    (hx : ∀ i, hPullback F₂ (Pair.inclusion ⟨X, V i⟩) 1 (x i) = 0)
    (s : Finset ι) (hs : s.Nonempty) :
    letI := commRing C
    ∃ a : HR F₂ (⟨X, ⋃ i ∈ s, V i⟩ : Pair.{u}) s.card,
      DirectSum.of (H F₂ X) s.card (forget F₂ ⟨X, ⋃ i ∈ s, V i⟩ s.card a) =
        ∏ i ∈ s, DirectSum.of (H F₂ X) 1 (x i) := by
  classical
  letI := commRing C
  let R := Classical.choice (P202.RelativeCupProduct.product.{0,u} F₂)
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s hi ih =>
    obtain ⟨b, hb⟩ := (pair_exact ⟨X, V i⟩ 1 (x i)).mp (hx i)
    by_cases he : s.Nonempty
    · obtain ⟨a, ha⟩ := ih he
      let P : TwoSubspaces.{u} := ⟨X, ⋃ j ∈ s, V j, V i⟩
      have hP : P.IsOpen := ⟨isOpen_iUnion (fun j => isOpen_iUnion fun _ => hV j), hV i⟩
      have hU : (⋃ j ∈ insert i s, V j) = P.unionPair.subspace := by
        simp [P, Set.union_comm]
      have hc : (insert i s).card = s.card+1 := Finset.card_insert_of_notMem hi
      rw [Finset.prod_insert hi]
      rw [hU, hc]
      refine ⟨R.product P hP s.card 1 (a ⊗ₜ[F₂] b), ?_⟩
      change DirectSum.of (H F₂ X) (s.card+1)
        (forget F₂ P.unionPair (s.card+1) (R.product P hP s.card 1 (a ⊗ₜ[F₂] b))) = _
      rw [R.absolute P hP, ← product_of C, hb, ha, mul_comm]
    · have h0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
      subst s
      rw [Finset.insert_empty, Finset.card_singleton, Finset.prod_singleton]
      rw [show (⋃ j ∈ ({i} : Finset ι), V j) = V i by simp]
      exact ⟨b, congrArg (DirectSum.of (H F₂ X) 1) hb⟩

/-- A finite product of classes vanishes if each factor restricts to zero on
one member of an open cover. -/
private theorem product_vanishes {X : TopCat.{u}} (C : CohomologyRing F₂ X)
    {ι : Type*} [Fintype ι] [Nonempty ι] (V : ι → Set X) (hV : ∀ i, IsOpen (V i))
    (hcover : (⋃ i, V i) = Set.univ) (x : ι → H F₂ X 1)
    (hx : ∀ i, hPullback F₂ (Pair.inclusion ⟨X, V i⟩) 1 (x i) = 0) :
    letI := commRing C
    ∏ i, DirectSum.of (H F₂ X) 1 (x i) = 0 := by
  letI := commRing C
  have h := product_lifts C V hV x hx Finset.univ Finset.univ_nonempty
  have hU : (⋃ i ∈ (Finset.univ : Finset ι), V i) = Set.univ := by simpa using hcover
  rw [hU] at h
  obtain ⟨a, ha⟩ := h
  rw [forget_univ, map_zero] at ha
  exact ha.symm

section Geometry

open Bundle Set
open SmoothManifolds.ModelData (Euclidean)
open Specs.Geo0702.Spin.Projectivization (MetricBundle)
open Specs.Geo0702.Spin.ProjectiveFormula (projection)
open Specs.Geo0702.Spin.Lines (Sign RealMetricLine frameCore liftTransitions dual
  FramePrincipalType FramePrincipalFormula)
open Specs.Geo0702.Spin.OrientationClass (w1)
open private continuous_sameFibrePairing from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.ProjectiveFibre
open private sign_cases from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Lines
open private frameCoord frameCoord_change from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.OrientationClass

universe v s

variable {Y : Type u} [TopologicalSpace Y] {ι : Type v} {E : Y → Type u}
  [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)] {m : ℕ}
  [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
  {B : MetricBundle m ι E}
  {κ : Type s} (S : LineSplitting B κ)
  {η : Type (max u v)} (T : B.TautologicalPresentation η)

private def pairing (a : Fin (m+1)) (l : B.Space) (i : η) (j : κ)
    (hi : l ∈ T.transitions.baseSet i) (hj : B.projection l ∈ (S.line a).baseSet j) : ℝ :=
  B.metric (B.projection l) (S.frame a j ⟨_, hj⟩) (T.frame i ⟨l, hi⟩).val

private theorem pairing_change (a : Fin (m+1)) (l : B.Space) (i i' : η) (j j' : κ)
    (hi : l ∈ T.transitions.baseSet i) (hj : B.projection l ∈ (S.line a).baseSet j)
    (hi' : l ∈ T.transitions.baseSet i') (hj' : B.projection l ∈ (S.line a).baseSet j') :
    pairing S T a l i' j' hi' hj' =
      ((S.line a).g j j' (B.projection l) : ℝ) * (T.transitions.g i i' l : ℝ) *
      pairing S T a l i j hi hj := by
  have ht := congrArg Subtype.val (T.change_frame i i' l hi hi')
  change (T.frame i' ⟨l, hi'⟩).val =
    (T.transitions.g i i' l : ℝ) • (T.frame i ⟨l, hi⟩).val at ht
  unfold pairing
  rw [ht, S.change_frame a j j' _ hj hj']
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

private def nonzeroPatch (a : Fin (m+1)) (i : η) (j : κ) : Set B.Space :=
  {l | ∃ (hi : l ∈ T.transitions.baseSet i) (hj : B.projection l ∈ (S.line a).baseSet j),
    pairing S T a l i j hi hj ≠ 0}

private theorem continuous_pairing (a : Fin (m+1)) (i : η) (j : κ) :
    Continuous (fun l : ↥(T.transitions.baseSet i ∩
        (B.projection ⁻¹' (S.line a).baseSet j)) =>
      pairing S T a l.val i j l.property.1 l.property.2) := by
  let V := T.transitions.baseSet i ∩ (B.projection ⁻¹' (S.line a).baseSet j)
  let x : V → (S.line a).baseSet j := fun l => ⟨B.projection l.val, l.property.2⟩
  let y : V → T.transitions.baseSet i := fun l => ⟨l.val, l.property.1⟩
  have hx : Continuous x :=
    ((Geo0702.Spin.Projectivization.continuous_projection B).comp continuous_subtype_val).subtype_mk _
  have hy : Continuous y := continuous_subtype_val.subtype_mk _
  exact continuous_sameFibrePairing B
    (fun l : V => (TotalSpace.mk (B.projection l.val) (T.frame i (y l)).val :
      TotalSpace (Euclidean (m + 1)) E))
    (fun l => S.frame a j (x l))
    (by
      letI := B.subbundleTopology B.tautological
      exact (continuous_induced_rng.mp ((T.continuous_frame i).comp hy)).snd)
    ((S.continuous_frame a j).comp hx)

private theorem nonzeroPatch_open (a : Fin (m+1)) (i : η) (j : κ) :
    IsOpen (nonzeroPatch S T a i j) := by
  let V := T.transitions.baseSet i ∩ (B.projection ⁻¹' (S.line a).baseSet j)
  have hV : IsOpen V :=
    (T.transitions.isOpen_baseSet i).inter ((S.line a).isOpen_baseSet j |>.preimage
      (Geo0702.Spin.Projectivization.continuous_projection B))
  let W : Set V :=
    {l | pairing S T a l.val i j l.property.1 l.property.2 ≠ 0}
  have hW : IsOpen W :=
    isOpen_compl_singleton.preimage (continuous_pairing S T a i j)
  have hEq : nonzeroPatch S T a i j = Subtype.val '' W := by
    ext l
    constructor
    · rintro ⟨hi, hj, h⟩
      exact ⟨⟨l, hi, hj⟩, h, rfl⟩
    · rintro ⟨l, hl, rfl⟩
      exact ⟨l.property.1, l.property.2, hl⟩
  rw [hEq]
  exact hV.isOpenMap_subtype_val W hW

private def nonzeroOpen (a : Fin (m+1)) : Set B.Space :=
  ⋃ i, ⋃ j, nonzeroPatch S T a i j

private theorem nonzeroOpen_cover : (⋃ a, nonzeroOpen S T a) = Set.univ := by
  classical
  refine Set.eq_univ_of_forall fun l => ?_
  obtain ⟨i, hi⟩ := T.transitions.covers l
  let j (a : Fin (m+1)) := ((S.line a).covers (B.projection l)).choose
  have hj (a : Fin (m+1)) : B.projection l ∈ (S.line a).baseSet (j a) :=
    ((S.line a).covers (B.projection l)).choose_spec
  by_contra h
  let t := (T.frame i ⟨l, hi⟩).val
  let L : E (B.projection l) →ₗ[ℝ] ℝ := B.metric (B.projection l) t
  have hL : Submodule.span ℝ (Set.range fun a => S.frame a (j a) ⟨_, hj a⟩) ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    change B.metric (B.projection l) t (S.frame a (j a) ⟨_, hj a⟩) = 0
    rw [B.symmetric]
    by_contra ha
    exact h (Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr
      ⟨i, Set.mem_iUnion.mpr ⟨j a, hi, hj a, ha⟩⟩⟩)
  rw [S.spans (B.projection l) j hj] at hL
  have hz : L t = 0 := hL (Submodule.mem_top : t ∈ (⊤ : Submodule ℝ (E (B.projection l))))
  have ht : L t = 1 := T.unit i ⟨l, hi⟩
  exact zero_ne_one (hz.symm.trans ht)


private def normalized (x : ℝ) (h : x ≠ 0) : Sign :=
  ⟨x / |x|, by
    apply mem_sphere_zero_iff_norm.mpr
    rw [Real.norm_eq_abs, abs_div, abs_abs, div_self (abs_ne_zero.mpr h)]⟩

private theorem abs_sign (a : Sign) : |(a : ℝ)| = 1 := by
  rw [← Real.norm_eq_abs]
  exact mem_sphere_zero_iff_norm.mp a.property

private theorem normalized_mul (a b : Sign) {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : y = (a : ℝ) * (b : ℝ) * x) :
    normalized y hy = a * b * normalized x hx := by
  apply Subtype.ext
  change y / |y| = (a : ℝ) * (b : ℝ) * (x / |x|)
  rw [h, abs_mul, abs_mul, abs_sign, abs_sign, one_mul, one_mul, mul_div_assoc]

private theorem patch_of_mem (a : Fin (m+1)) (l : B.Space) (hl : l ∈ nonzeroOpen S T a)
    (i : η) (j : κ) (hi : l ∈ T.transitions.baseSet i)
    (hj : B.projection l ∈ (S.line a).baseSet j) :
    pairing S T a l i j hi hj ≠ 0 := by
  obtain ⟨i', hi'⟩ := Set.mem_iUnion.mp hl
  obtain ⟨j', hi', hj', h⟩ := Set.mem_iUnion.mp hi'
  rw [pairing_change S T a l i' i j' j hi' hj' hi hj]
  have hn (b : Sign) : (b : ℝ) ≠ 0 := by
    intro hb
    simpa [hb] using abs_sign b
  exact mul_ne_zero (mul_ne_zero (hn _) (hn _)) h

private theorem opposite_transition {X : Type u} [TopologicalSpace X] {I : Type*}
    (L : RealMetricLine X I) (i j : I) (x : X)
    (hi : x ∈ L.baseSet i) (hj : x ∈ L.baseSet j) : L.g j i x = L.g i j x := by
  have h := (L.comp i j i x hi hj hi).trans (L.self i x hi)
  have hs (a : Sign) : a * a = 1 := by
    rcases sign_cases a with rfl | rfl
    · exact one_mul _
    · apply Subtype.ext
      change (-1 : ℝ) * (-1) = 1
      norm_num
  exact mul_left_cancel (h.trans (hs _).symm)

private abbrev FrameSpace {X : Type u} [TopologicalSpace X] {I : Type*}
    (L : RealMetricLine X I) := (frameCore (liftTransitions L)).TotalSpace

private def projectFrame (a : Fin (m+1)) :
    {p : FrameSpace T.transitions // p.proj ∈ nonzeroOpen S T a} →
    FrameSpace (S.line a) := fun p =>
  let l := p.val.proj
  let y := B.projection l
  let Z := frameCore (liftTransitions T.transitions)
  let W := frameCore (liftTransitions (S.line a))
  let i := Z.indexAt l
  let j := W.indexAt y
  let hi : l ∈ T.transitions.baseSet i := Z.mem_baseSet_at l
  let hj : y ∈ (S.line a).baseSet j := W.mem_baseSet_at y
  ⟨y, ULift.up (normalized (pairing S T a l i j hi hj)
    (patch_of_mem S T a l p.property i j hi hj)) * (show ULift.{u} Sign from p.val.2)⟩

private theorem projectFrame_coord (a : Fin (m+1))
    (p : {p : FrameSpace T.transitions // p.proj ∈ nonzeroOpen S T a})
    (i : η) (j : κ) (hi : p.val.proj ∈ T.transitions.baseSet i)
    (hj : B.projection p.val.proj ∈ (S.line a).baseSet j) :
    frameCoord (S.line a) j (projectFrame S T a p) =
      ULift.up (normalized (pairing S T a p.val.proj i j hi hj)
        (patch_of_mem S T a p.val.proj p.property i j hi hj)) * frameCoord T.transitions i p.val := by
  let l := p.val.proj
  let y := B.projection l
  let Z := frameCore (liftTransitions T.transitions)
  let W := frameCore (liftTransitions (S.line a))
  let i₀ := Z.indexAt l
  let j₀ := W.indexAt y
  have hi₀ : l ∈ T.transitions.baseSet i₀ := Z.mem_baseSet_at l
  have hj₀ : y ∈ (S.line a).baseSet j₀ := W.mem_baseSet_at y
  let n := normalized (pairing S T a l i₀ j₀ hi₀ hj₀)
    (patch_of_mem S T a l p.property i₀ j₀ hi₀ hj₀)
  have hn := normalized_mul ((S.line a).g j₀ j y) (T.transitions.g i₀ i l)
    (patch_of_mem S T a l p.property i₀ j₀ hi₀ hj₀)
    (patch_of_mem S T a l p.property i j hi hj)
    (pairing_change S T a l i₀ i j₀ j hi₀ hj₀ hi hj)
  change ULift.up ((S.line a).g j j₀ y) *
    (ULift.up n * (show ULift.{u} Sign from p.val.2)) = _
  rw [opposite_transition (S.line a) j₀ j y hj₀ hj, hn]
  have hc : ULift.up (T.transitions.g i₀ i l) *
      frameCoord T.transitions i p.val = (show ULift.{u} Sign from p.val.2) := by
    rw [frameCoord_change T.transitions i₀ i p.val hi₀ hi]
    change ULift.up (T.transitions.g i₀ i₀ l) * (show ULift.{u} Sign from p.val.2) = _
    rw [T.transitions.self _ _ hi₀]
    exact one_mul _
  rw [← hc]
  change ULift.up ((S.line a).g j₀ j y) *
      (ULift.up n * (ULift.up (T.transitions.g i₀ i l) * frameCoord T.transitions i p.val)) =
    (ULift.up ((S.line a).g j₀ j y) * ULift.up (T.transitions.g i₀ i l) * ULift.up n) *
      frameCoord T.transitions i p.val
  ac_rfl

private theorem continuous_projectFrame (a : Fin (m+1)) :
    Continuous (projectFrame S T a) := by
  let Z := frameCore (liftTransitions T.transitions)
  let W := frameCore (liftTransitions (S.line a))
  let := Z.toTopologicalSpace
  let := W.toTopologicalSpace
  let Q := {p : FrameSpace T.transitions // p.proj ∈ nonzeroOpen S T a}
  let F := projectFrame S T a
  have hl : Continuous (fun p : Q => p.val.proj) :=
    Z.continuous_proj.comp continuous_subtype_val
  have hy : Continuous (fun p : Q => B.projection p.val.proj) :=
    (Geo0702.Spin.Projectivization.continuous_projection B).comp hl
  rw [continuous_iff_continuousAt]
  intro p
  refine (FiberBundle.continuousAt_totalSpace (ULift.{u} Sign) F).mpr ⟨hy.continuousAt, ?_⟩
  let i := Z.indexAt p.val.proj
  let j := W.indexAt (B.projection p.val.proj)
  let V : Set Q := (fun q => q.val.proj) ⁻¹' T.transitions.baseSet i ∩
    (fun q => B.projection q.val.proj) ⁻¹' (S.line a).baseSet j
  have hV : IsOpen V := ((T.transitions.isOpen_baseSet i).preimage hl).inter
    (((S.line a).isOpen_baseSet j).preimage hy)
  have hp : p ∈ V := ⟨Z.mem_baseSet_at _, W.mem_baseSet_at _⟩
  change ContinuousAt (fun q : Q => frameCoord (S.line a) j (F q)) p
  apply ContinuousOn.continuousAt (s := V) _ (hV.mem_nhds hp)
  rw [continuousOn_iff_continuous_domRestrict]
  let G (q : V) := pairing S T a q.val.val.proj i j q.property.1 q.property.2
  have hG : Continuous G := (continuous_pairing S T a i j).comp
    ((hl.comp continuous_subtype_val).subtype_mk
      (fun q : V => ⟨q.property.1, q.property.2⟩))
  have hne (q : V) : G q ≠ 0 :=
    patch_of_mem S T a q.val.val.proj q.val.property i j q.property.1 q.property.2
  have hnorm : Continuous (fun q : V => ULift.up (normalized (G q) (hne q)) :
      V → ULift.{u} Sign) := by
    apply Homeomorph.ulift.symm.continuous.comp
    apply Continuous.subtype_mk
    exact hG.div hG.abs (fun q => abs_ne_zero.mpr (hne q))
  have hcoord : Continuous (fun q : V => frameCoord T.transitions i q.val.val) :=
    ((Z.localTriv i).continuousOn.comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val)
      (fun q : V => (Z.localTriv i).mem_source.mpr q.property.1)).snd
  convert hnorm.mul hcoord using 1
  funext q
  exact projectFrame_coord S T a q.val i j q.property.1 q.property.2

private theorem pullback_comp_apply {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (n : ℕ) (a : H F₂ Z n) :
    hPullback F₂ (f ≫ g) n a = hPullback F₂ f n (hPullback F₂ g n a) := by
  let F := ordinaryCohomologyFunctor F₂ F₂ (n : ℤ)
  change (F.map (f ≫ g).op) a = _
  rw [op_comp, F.map_comp]
  rfl

/-- Orthogonal projection, normalized on its nonzero locus, induces an
equivariant map of the actual double covers. -/
private theorem factor_restricts_zero
    (D : FramePrincipalType (liftTransitions (dual T.transitions)))
    (hD : FramePrincipalFormula (liftTransitions (dual T.transitions)) D)
    (a : Fin (m+1)) (A : FramePrincipalType (liftTransitions (S.line a)))
    (hA : FramePrincipalFormula (liftTransitions (S.line a)) A) :
    hPullback F₂ (Pair.inclusion ⟨TopCat.of B.Space, nonzeroOpen S T a⟩) 1
      (w1 D + hPullback F₂ (projection B) 1 (w1 A)) = 0 := by
  let V := nonzeroOpen S T a
  let Z := frameCore (liftTransitions T.transitions)
  let W := frameCore (liftTransitions (S.line a))
  let := Z.toTopologicalSpace
  let := W.toTopologicalSpace
  obtain ⟨C, hC⟩ := Geo0702.Spin.Lines.realizeFrames (liftTransitions T.transitions)
  let i : C(V, B.Space) := ⟨Subtype.val, continuous_subtype_val⟩
  let f := (projection B).hom.comp i
  let Q := Specs.Geo0702.Core.Principal.pullback C i i.continuous
  let F₁ : C(Specs.Geo0702.Core.Principal.PullbackTotal C i, FrameSpace T.transitions) :=
    ⟨fun p => p.val.2, continuous_snd.comp continuous_subtype_val⟩
  have hp (p : Specs.Geo0702.Core.Principal.PullbackTotal C i) :
      p.val.2.proj ∈ V := by
    have h : p.val.1.val = p.val.2.proj := p.property.trans (hC.1 _)
    rw [← h]
    exact p.val.1.property
  let F₂map : C(Specs.Geo0702.Core.Principal.PullbackTotal C i, FrameSpace (S.line a)) :=
    ⟨fun p => projectFrame S T a ⟨p.val.2, hp p⟩,
      (continuous_projectFrame S T a).comp (F₁.continuous.subtype_mk _)⟩
  have h1 := Geo0702.Spin.OrientationClass.natural i C Q F₁
    (fun p => p.property.symm) (fun _ _ => rfl)
  have h2 := Geo0702.Spin.OrientationClass.natural f A Q F₂map
    (fun p => by
      rw [show A.proj (F₂map p) = _ from hA.1 _]
      change B.projection p.val.2.proj = B.projection p.val.1.val
      exact congrArg B.projection (p.property.trans (hC.1 _)).symm)
    (fun p g => by
      change projectFrame S T a ⟨C.action.act p.val.2 g, _⟩ =
        A.action.act (projectFrame S T a ⟨p.val.2, hp p⟩) g
      simp only [hC.2.1, hA.2.1]
      change (⟨B.projection p.val.2.proj, _ * ((show ULift.{u} Sign from p.val.2.2) * g)⟩ : FrameSpace (S.line a)) =
        ⟨B.projection p.val.2.proj, (_ * (show ULift.{u} Sign from p.val.2.2)) * g⟩
      rw [mul_assoc])
  have hd := Geo0702.Spin.OrientationClass.dual T.transitions C D hC hD
  have he : hPullback F₂ (TopCat.ofHom i) 1 (w1 C) =
      hPullback F₂ (TopCat.ofHom f) 1 (w1 A) := h1.symm.trans h2
  change hPullback _ (TopCat.ofHom i) 1 (w1 D + hPullback _ (projection B) 1 (w1 A)) = 0
  rw [map_add, hd, he, ← pullback_comp_apply]
  change hPullback _ (TopCat.ofHom f) 1 (w1 A) +
    hPullback _ (TopCat.ofHom f) 1 (w1 A) = 0
  rw [← two_smul F₂, show (2 : F₂) = 0 by decide, zero_smul]

end Geometry


section Coefficients

open P202Specs.RealProjectiveRing (cupPower)
open P202.Cohomology.RealProjectiveRing (cupPower_homogeneous)
open Specs.Geo0702.Spin.ProjectiveFormula (Coefficient term formula)

private def subsetProduct {X : TopCat.{u}} (C : CohomologyRing F₂ X)
    {I : Type*} (x : I → H F₂ X 1) (t : Finset I) : H F₂ X t.card :=
  letI := commRing C
  DirectSum.component F₂ ℕ (H F₂ X) t.card (∏ i ∈ t, DirectSum.of (H F₂ X) 1 (x i))

private theorem subsetProduct_of {X : TopCat.{u}} (C : CohomologyRing F₂ X)
    {I : Type*} (x : I → H F₂ X 1) (t : Finset I) :
    letI := commRing C
    DirectSum.of (H F₂ X) t.card (subsetProduct C x t) =
      ∏ i ∈ t, DirectSum.of (H F₂ X) 1 (x i) := by
  classical
  letI := commRing C
  have h : ∃ a : H F₂ X t.card, DirectSum.of (H F₂ X) t.card a =
      ∏ i ∈ t, DirectSum.of (H F₂ X) 1 (x i) := by
    induction t using Finset.induction_on with
    | empty => exact ⟨cupPower C 0 0, by simp [← cupPower_homogeneous X C 0 0]⟩
    | @insert i t hi ih =>
      obtain ⟨a, ha⟩ := ih
      rw [Finset.card_insert_of_notMem hi, Finset.prod_insert hi, ← ha, mul_comm, product_of C]
      exact ⟨_, rfl⟩
  obtain ⟨a, ha⟩ := h
  rw [subsetProduct, ← ha]
  exact congrArg (DirectSum.of (H F₂ X) t.card) (DFinsupp.single_eq_same)

private theorem of_degreeCast {X : TopCat.{u}} {p q : ℕ} (h : p = q) (a : H F₂ X p) :
    DirectSum.of (H F₂ X) q (cast (congrArg (H F₂ X) h) a) =
      DirectSum.of (H F₂ X) p a := by
  subst q
  rfl

private def elementary {X : TopCat.{u}} (C : CohomologyRing F₂ X)
    {I : Type*} (x : I → H F₂ X 1) (s : Finset I) (k : ℕ) : H F₂ X k :=
  ∑ t ∈ s.powersetCard k,
    DirectSum.component F₂ ℕ (H F₂ X) k (DirectSum.of (H F₂ X) t.card (subsetProduct C x t))

private theorem elementary_of {X : TopCat.{u}} (C : CohomologyRing F₂ X)
    {I : Type*} (x : I → H F₂ X 1) (s : Finset I) (k : ℕ) :
    letI := commRing C
    DirectSum.of (H F₂ X) k (elementary C x s k) =
      ∑ t ∈ s.powersetCard k, ∏ i ∈ t, DirectSum.of (H F₂ X) 1 (x i) := by
  classical
  letI := commRing C
  rw [elementary, map_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hc := (Finset.mem_powersetCard.mp ht).2
  subst k
  rw [show DirectSum.component F₂ ℕ (H F₂ X) t.card
    (DirectSum.of (H F₂ X) t.card (subsetProduct C x t)) = subsetProduct C x t
      from DFinsupp.single_eq_same]
  exact subsetProduct_of C x t

/-- Ordered pairs index the two-element subsets with no multiplicity. -/
private theorem sum_doubletons {I R : Type*} [LinearOrder I] [Fintype I] [CommMonoid R]
    [AddCommMonoid R] (x : I → R) :
    (∑ t ∈ (Finset.univ : Finset I).powersetCard 2, ∏ i ∈ t, x i) =
      ∑ a : I, ∑ b ∈ Finset.univ.filter (fun b => a < b), x a * x b := by
  classical
  rw [Finset.sum_sigma' Finset.univ _ (fun a b => x a * x b)]
  symm
  refine Finset.sum_bij (fun ab _ => {ab.1, ab.2}) ?_ ?_ ?_ ?_
  · intro ab hab
    have hlt : ab.1 < ab.2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hab).2).2
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_eq_two.mpr
      ⟨ab.1, ab.2, hlt.ne, rfl⟩⟩
  · rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd h
    have hab' : a < b := (Finset.mem_filter.mp (Finset.mem_sigma.mp hab).2).2
    have hcd' : c < d := (Finset.mem_filter.mp (Finset.mem_sigma.mp hcd).2).2
    have ha : a = c ∨ a = d := by
      have : a ∈ ({c, d} : Finset I) := h ▸ (Finset.mem_insert_self _ _)
      simpa using this
    have hc : c = a ∨ c = b := by
      have : c ∈ ({a, b} : Finset I) := h.symm ▸ (Finset.mem_insert_self _ _)
      simpa using this
    have hac : a = c := by
      rcases ha with h' | h'
      · exact h'
      · rcases hc with h'' | h''
        · exact h''.symm
        · exact False.elim (hcd'.not_gt (h'' ▸ h' ▸ hab'))
    subst c
    have hb : b = a ∨ b = d := by
      have : b ∈ ({a, d} : Finset I) := h ▸ (by simp : b ∈ ({a,b} : Finset I))
      simpa using this
    obtain rfl := hb.resolve_left hab'.ne'
    rfl
  · intro t ht
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp ht).2
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨⟨a,b⟩, by simp [h], rfl⟩
    · exact ⟨⟨b,a⟩, by simp [h], Finset.pair_comm _ _⟩
  · rintro ⟨a, b⟩ hab
    have h : a < b := (Finset.mem_filter.mp (Finset.mem_sigma.mp hab).2).2
    simp [Finset.prod_pair h.ne]

private theorem elementary_two {X : TopCat.{u}} (C : CohomologyRing F₂ X)
    {I : Type*} [Fintype I] [LinearOrder I] (x : I → H F₂ X 1) :
    elementary C x Finset.univ 2 =
      ∑ a : I, ∑ b ∈ Finset.univ.filter (fun b => a < b), C.product 1 1 (x a) (x b) := by
  classical
  letI := commRing C
  apply DirectSum.of_injective (β := H F₂ X) 2
  rw [elementary_of, sum_doubletons]
  simp only [map_sum, product_of C]

private def elementaryCoefficients {Y : TopCat.{u}} (C : CohomologyRing F₂ Y)
    {m : ℕ} (x : Fin (m+1) → H F₂ Y 1) (j : Fin (m+1)) :
    Coefficient Y (m+1) j.val :=
  cast (congrArg (fun d : ℤ => (Geo0702.Cohomology.Spec.Absolute F₂ Y d : Type u))
    (show (((m+1-j.val : ℕ) : ℤ)) = (m+1 : ℕ) - (j.val : ℤ) by
      have := j.isLt
      omega))
    (elementary C x Finset.univ (m+1-j.val))

private theorem term_elementary_of {X Y : TopCat.{u}} (f : X ⟶ Y)
    (μ : NaturalCohomologyRing.{0,u} F₂) (z₁ : H F₂ X 1)
    {m : ℕ} (x : Fin (m+1) → H F₂ Y 1) (j : Fin (m+1)) :
    letI := commRing (μ.ring X)
    letI := commRing (μ.ring Y)
    letI := (μ.ring X).algebra
    letI := (μ.ring Y).algebra
    DirectSum.of (H F₂ X) (m+1) (term f μ z₁ (m+1) j.val
      (elementaryCoefficients (μ.ring Y) x j)) =
      μ.pullback f (∑ t ∈ (Finset.univ : Finset (Fin (m+1))).powersetCard (m+1-j.val),
        ∏ i ∈ t, DirectSum.of (H F₂ Y) 1 (x i)) * (DirectSum.of (H F₂ X) 1 z₁) ^ j.val := by
  letI := commRing (μ.ring X)
  letI := commRing (μ.ring Y)
  letI := (μ.ring X).algebra
  letI := (μ.ring Y).algebra
  have h : j.val ≤ m+1 := j.isLt.le
  unfold term
  rw [dite_eq_left h]
  dsimp only
  rw [of_degreeCast (Nat.sub_add_cancel h), ← product_of (μ.ring X), ← cupPower_homogeneous,
    ← μ.pullback_homogeneous, ← elementary_of]
  congr 3
  unfold elementaryCoefficients
  rw [cast_cast, cast_eq]


private theorem linearFactorExpansion {R : Type*} [CommRing R] {m : ℕ}
    (a : Fin (m+1) → R) (t : R) :
    ∏ i, (t + a i) = t ^ (m+1) +
      ∑ j : Fin (m+1),
        (∑ s ∈ (Finset.univ : Finset (Fin (m+1))).powersetCard (m+1-j.val),
          ∏ i ∈ s, a i) * t ^ j.val := by
  classical
  let all : Finset (Fin (m+1)) := Finset.univ
  let weight : Finset (Fin (m+1)) → R := fun s =>
    (∏ i ∈ s, a i) * t ^ (m+1-s.card)
  have hprod : (∏ i, (t + a i)) = ∑ s ∈ all.powerset, weight s := by
    simp_rw [add_comm t]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hh := Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hs)
    rw [Finset.prod_const, hh]
    simp [weight, all]
  rw [hprod, ← Finset.sum_erase_add _ _ (Finset.empty_mem_powerset all)]
  have hzero : weight ∅ = t ^ (m+1) := by simp [weight]
  rw [hzero, add_comm]
  congr 1
  let idx (s : Finset (Fin (m+1))) : Fin (m+1) :=
    ⟨m+1-max 1 s.card, by omega⟩
  rw [← Finset.sum_fiberwise (all.powerset.erase ∅) idx weight]
  apply Finset.sum_congr rfl
  intro j _
  have hfilter : ((all.powerset.erase ∅).filter fun s => idx s = j) =
      all.powersetCard (m+1-j.val) := by
    ext s
    have hs : s.card ≤ m+1 := by simpa using Finset.card_le_univ s
    have hj := j.isLt
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hne, hsub⟩, he⟩
      have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      have he' := congrArg Fin.val he
      change m+1-max 1 s.card = j.val at he'
      exact ⟨hsub, by omega⟩
    · rintro ⟨hsub, he⟩
      have hne : s.Nonempty := Finset.card_pos.mp (by omega)
      exact ⟨⟨hne.ne_empty, hsub⟩, Fin.ext (by dsimp [idx]; omega)⟩
  rw [hfilter, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hc := (Finset.mem_powersetCard.mp hs).2
  have hj := j.isLt
  have he : m+1-s.card = j.val := by omega
  simp only [weight, he]

private theorem product_relation {X Y : TopCat.{u}} (f : X ⟶ Y)
    (μ : NaturalCohomologyRing.{0,u} F₂) (z₁ : H F₂ X 1)
    {m : ℕ} (x : Fin (m+1) → H F₂ Y 1)
    (hv : letI := commRing (μ.ring X)
      ∏ i, DirectSum.of (H F₂ X) 1 (z₁ + hPullback F₂ f 1 (x i)) = 0) :
    cupPower (μ.ring X) z₁ (m+1) +
      formula f μ z₁ (m+1) (m+1) (elementaryCoefficients (μ.ring Y) x) = 0 := by
  letI := commRing (μ.ring X)
  letI := commRing (μ.ring Y)
  letI := (μ.ring X).algebra
  letI := (μ.ring Y).algebra
  apply DirectSum.of_injective (β := H F₂ X) (m+1)
  rw [map_zero, map_add, formula, map_sum, ← cupPower_homogeneous]
  simp_rw [term_elementary_of, map_sum, map_prod, μ.pullback_homogeneous]
  rw [← linearFactorExpansion]
  simpa only [map_add] using hv

end Coefficients


open TopologicalSpace
open Specs.Geo0702.Spin.Lines (dual liftTransitions)
open Specs.Geo0702.Spin.OrientationClass (w1)
open Specs.Geo0702.Spin.ProjectiveFormula (projection formula)
open Specs.Geo0702.Spin.StiefelWhitney (UniqueRelation SatisfiesRelation coefficients w)

/-- Conditional on the canonical projective relation for the chosen classes. -/
theorem splitSecondClass_conditional.{base,atlas,line,cover}
    (unique : UniqueRelation.{base,atlas,cover}) : SplitSecondClass.{base,atlas,line,cover} := by
  classical
  intro Y _ _ _ ι E _ _ m _ B κ S D hD α _ U hU μ hr
  obtain ⟨η, T⟩ := Geo0702.Spin.Projectivization.tautologicalPresentation B
  obtain ⟨A, hA⟩ := Geo0702.Spin.Lines.realizeFrames (liftTransitions (dual T.transitions))
  let X := TopCat.of B.Space
  let y := TopCat.of Y
  let x (a : Fin (m+1)) := w1 (D a)
  let z₁ := w1 A
  have hprod := product_vanishes (X := X) (μ.ring X) (nonzeroOpen S T)
    (fun a => isOpen_iUnion fun i => isOpen_iUnion fun j => nonzeroPatch_open S T a i j)
    (nonzeroOpen_cover S T) (fun a => z₁ + hPullback F₂ (projection B) 1 (x a))
    (fun a => factor_restricts_zero S T A hA a (D a) (hD a))
  have he := product_relation (projection B) μ z₁ x hprod
  have hrel := (unique B U hU).1 T A hA μ
  have hf := (Geo0702.Spin.ProjectiveFormula.projectiveBundleFormula
    B T A hA U hU μ (m+1)).1
  have hc : coefficients B = elementaryCoefficients (μ.ring y) x :=
    hf (add_left_cancel (hrel.trans he.symm))
  let j : Fin (m+1) := ⟨m+1-2, by omega⟩
  have hdeg : m+1-j.val = 2 := by dsimp [j]; omega
  unfold w
  dsimp only
  rw [hc]
  unfold elementaryCoefficients
  rw [cast_cast]
  have hcast : ∀ (d : ℕ) (hd : d = 2)
      (e : H F₂ y d = H F₂ y 2),
      cast e (elementary (μ.ring y) x Finset.univ d) =
        elementary (μ.ring y) x Finset.univ 2 := by
    intro d hd e
    subst d
    rfl
  refine (hcast _ hdeg _).trans ?_
  exact elementary_two (μ.ring y) x

end Geo0702.Spin.SplitClasses

universe v8_closure_41b7c318c80c8adc_u0 v8_closure_41b7c318c80c8adc_u1 v8_closure_41b7c318c80c8adc_u2 v8_closure_41b7c318c80c8adc_u3
theorem _root_.«Geo0702».«Spin».«SplitClasses».«splitSecondClass» : _root_.«Specs».«Geo0702».«Spin».«SplitClasses».«SplitSecondClass».{v8_closure_41b7c318c80c8adc_u0, v8_closure_41b7c318c80c8adc_u1, v8_closure_41b7c318c80c8adc_u2, v8_closure_41b7c318c80c8adc_u3} :=
  @_root_.«Geo0702».«Spin».«SplitClasses».«splitSecondClass_conditional».{v8_closure_41b7c318c80c8adc_u0, v8_closure_41b7c318c80c8adc_u1, v8_closure_41b7c318c80c8adc_u2, v8_closure_41b7c318c80c8adc_u3} (@_root_.«Geo0702».«Spin».«StiefelWhitney».«uniqueRelation».{v8_closure_41b7c318c80c8adc_u0, v8_closure_41b7c318c80c8adc_u1, v8_closure_41b7c318c80c8adc_u3})
