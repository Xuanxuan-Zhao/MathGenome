import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.LineBundles
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.AssociatedBundle
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Lines
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Group.MinimalAxioms

set_option autoImplicit false
noncomputable section

namespace Geo0702.Spin.LineBundles

open Set Filter
open scoped Topology
open Specs.Geo0702.Spin.Lines Specs.Geo0702.Spin.LineBundles
open Specs.Geo0702.Core.Principal Specs.Geo0702.Core.PrincipalGluing
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.BundleData
open _root_.SmoothManifolds.MapData _root_.SmoothManifolds.LieBracketData

universe u v w
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {K : Type} [NontriviallyNormedField K]

private abbrev unitCover {I : Type u} (T : UnitTransitions (UnitScalars K) X I) :
    Cover I X := ⟨T.baseSet, T.isOpen_baseSet, T.covers⟩

private def unitCocycle {I : Type u} (T : UnitTransitions (UnitScalars K) X I) :
    Cocycle (unitCover T) (ULift.{u} (UnitScalars K)) where
  g i j x := ULift.up (T.g i j x.val)
  one i x hx := congrArg ULift.up (T.self i x hx)
  mul i j k x hi hj hk := congrArg ULift.up (T.comp i j k x hi hj hk)
  continuous_g i j := Homeomorph.ulift.symm.continuous.comp
    (continuousOn_iff_continuous_domRestrict.mp (T.continuousOn_g i j))

private theorem presents_iff {P : Type u} [TopologicalSpace P]
    (T : UnitTransitions (UnitScalars K) X X)
    (B : PrincipalBundle (ULift.{u} (UnitScalars K)) X P) :
    Presents T B ↔ ∃ A : Charts (unitCover T) B, A.Realizes (unitCocycle T) := Iff.rfl

private def chosenChart {G P : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace P]
    (B : PrincipalBundle G X P) (x : X) : PrincipalChart B.proj B.action :=
  (B.covers x).choose

private def chosenCover {G P : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace P]
    (B : PrincipalBundle G X P) : Cover X X where
  U x := (chosenChart B x).baseSet
  isOpen_U x := (chosenChart B x).isOpen_baseSet
  covers x := ⟨x, (B.covers x).choose_spec.2⟩

private def chosenCharts {G P : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace P]
    (B : PrincipalBundle G X P) : Charts (chosenCover B) B :=
  ⟨chosenChart B, fun x => (B.covers x).choose_spec.1, fun _ => rfl⟩

open Classical in
private def totalize {I : Type u} {V : Cover I X}
    (C : Cocycle V (ULift.{u} (UnitScalars K))) (i j : I) (x : X) : UnitScalars K :=
  if h : x ∈ V.U i ∩ V.U j then (C.g i j ⟨x, h⟩).down else 1

private theorem totalize_apply {I : Type u} {V : Cover I X}
    (C : Cocycle V (ULift.{u} (UnitScalars K))) (i j : I) (x : X)
    (h : x ∈ V.U i ∩ V.U j) : totalize C i j x = (C.g i j ⟨x, h⟩).down := dite_eq_left h

private def lineOfCocycle {I : Type u} {V : Cover I X}
    (C : Cocycle V (ULift.{u} (UnitScalars K))) : UnitTransitions (UnitScalars K) X I where
  baseSet := V.U
  isOpen_baseSet := V.isOpen_U
  covers := V.covers
  g := totalize C
  continuousOn_g i j := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (Homeomorph.ulift.continuous.comp (C.continuous_g i j)).congr
      (fun x => (totalize_apply C i j x.val x.property).symm)
  self i x h := by
    rw [totalize_apply C i i x ⟨h, h⟩, C.one i x h]
    rfl
  comp i j k x hi hj hk := by
    rw [totalize_apply C i j x ⟨hi, hj⟩, totalize_apply C j k x ⟨hj, hk⟩,
      totalize_apply C i k x ⟨hi, hk⟩]
    exact congrArg ULift.down (C.mul i j k x hi hj hk)

private theorem realizes_totalized {P : Type u} [TopologicalSpace P]
    {B : PrincipalBundle (ULift.{u} (UnitScalars K)) X P}
    {V : Cover X X} {C : Cocycle V (ULift.{u} (UnitScalars K))}
    {A : Charts V B} (hA : A.Realizes C) : Presents (lineOfCocycle C) B := by
  apply (presents_iff _ _).mpr
  refine ⟨A, ?_⟩
  intro i j x hi hj v
  exact (hA i j x hi hj v).trans
    (congrArg (· * v) (congrArg ULift.up (totalize_apply C i j x ⟨hi, hj⟩)).symm)

theorem topologicalFrames {T : UnitTransitions (UnitScalars K) X X} :
    ∃ (P : Type u) (t : TopologicalSpace P),
      ∃ B : @PrincipalBundle (ULift.{u} (UnitScalars K)) X P _ _ _ t,
        @Presents X _ K _ P t T B := by
  obtain ⟨P, t, B, A, hA, _, _⟩ := Geo0702.PrincipalGluing.topologicalGluing (unitCocycle T)
  exact ⟨P, t, B, (presents_iff T B).mpr ⟨A, hA⟩⟩

theorem topologicalAssociation {P : Type u} [TopologicalSpace P]
    (B : PrincipalBundle (ULift.{u} (UnitScalars K)) X P) :
    ∃ T : Presentation ContinuousRegularity, Presents T.val B := by
  obtain ⟨C, hC⟩ := Geo0702.PrincipalGluing.arbitraryPresentation (chosenCharts B)
  exact ⟨⟨lineOfCocycle C, (lineOfCocycle C).continuousOn_g⟩, realizes_totalized hC⟩

private lemma scalar_congr {n : ℕ} {a : ModelKind} [NormedAlgebra ℝ K]
    {S : SmoothManifold n a X} {f g : X → K} {V : Set X} (hV : IsOpen V)
    (hf : SmoothOnBase S f V) (hfg : EqOn f g V) : SmoothOnBase S g V := by
  intro x hx
  have he : f =ᶠ[𝓝 x] g := Filter.mem_of_superset (hV.mem_nhds hx) hfg
  refine ⟨(hf x hx).1.congr he, ?_⟩
  intro c hc hcx
  obtain ⟨W, hW, hxW, F, hF, eF⟩ := (hf x hx).2 c hc hcx
  exact ⟨W, hW, hxW, F, hF, eF.trans he⟩

section Smooth

variable {n d : ℕ} {a : ModelKind} [NormedAlgebra ℝ K]
  {S : SmoothManifold n a X} {L : SmoothManifold d .euclidean (ULift.{u} (UnitScalars K))}

private abbrev ScalarTest (S : SmoothManifold n a X)
    (L : SmoothManifold d .euclidean (ULift.{u} (UnitScalars K))) :=
  ∀ (V : Set X) (hV : IsOpen V) (f : V → ULift.{u} (UnitScalars K)),
    OverlapScalarSmooth S f ↔ IsSmoothMap (openManifold S V hV) L f

private theorem unitCocycle_smooth {I : Type u} (h : ScalarTest S L)
    (T : UnitTransitions (UnitScalars K) X I)
    (hT : ∀ i j, SmoothRegularity S (T.g i j) (T.baseSet i ∩ T.baseSet j)) :
    (unitCocycle T).IsSmooth S L :=
  fun i j => (h _ ((T.isOpen_baseSet i).inter (T.isOpen_baseSet j)) _).mp
    ⟨_, hT i j, fun _ => rfl⟩

private theorem totalized_smooth {I : Type u} (h : ScalarTest S L)
    {V : Cover I X} {C : Cocycle V (ULift.{u} (UnitScalars K))} (hC : C.IsSmooth S L)
    (i j : I) : SmoothRegularity S ((lineOfCocycle C).g i j) (V.U i ∩ V.U j) := by
  have hV := (V.isOpen_U i).inter (V.isOpen_U j)
  obtain ⟨g, hg, he⟩ := (h _ hV _).mpr (hC i j)
  exact scalar_congr hV hg (fun x hx => (he ⟨x, hx⟩).trans
    (congrArg Subtype.val (totalize_apply C i j x hx)).symm)

theorem smoothFrames (H : LieGroupStructure L) (h : ScalarTest S L)
    (T : Presentation (SmoothRegularity (K := K) S)) :
    ∃ (P : Type u) (t : TopologicalSpace P),
      ∃ B : @SmoothPrincipalBundle X (ULift.{u} (UnitScalars K)) _ _ _ n d a S L H P t,
        @Presents X _ K _ P t T.val B.toPrincipalBundle := by
  obtain ⟨P, t, B, A, hA⟩ := Geo0702.PrincipalGluing.smoothGluing H _
    (unitCocycle_smooth h T.val T.property)
  exact ⟨P, t, B, (presents_iff _ _).mpr ⟨A, hA⟩⟩

theorem smoothAssociation (h : ScalarTest S L) {H : LieGroupStructure L}
    {P : Type u} [TopologicalSpace P] (B : SmoothPrincipalBundle S L H P) :
    ∃ T : Presentation (SmoothRegularity (K := K) S), Presents T.val B.toPrincipalBundle := by
  obtain ⟨C, hA, hC⟩ := Geo0702.PrincipalGluing.smoothPresentation (chosenCharts B.toPrincipalBundle)
  exact ⟨⟨lineOfCocycle C, totalized_smooth h hC⟩, realizes_totalized hA⟩

end Smooth

private def reindexCharts {I P : Type u} [TopologicalSpace P]
    {B : PrincipalBundle (ULift.{u} (UnitScalars K)) X P}
    {T : UnitTransitions (UnitScalars K) X I} (A : Charts (unitCover T) B) :
    Charts (unitCover (reindex T)) B where
  chart i := A.chart (anchor T i)
  mem_charts i := A.mem_charts (anchor T i)
  baseSet_eq i := A.baseSet_eq (anchor T i)

private theorem reindexRealizes {I P : Type u} [TopologicalSpace P]
    {B : PrincipalBundle (ULift.{u} (UnitScalars K)) X P}
    {T : UnitTransitions (UnitScalars K) X I} {A : Charts (unitCover T) B}
    (hA : A.Realizes (unitCocycle T)) :
    (reindexCharts A).Realizes (unitCocycle (reindex T)) :=
  fun i j x hi hj v => hA (anchor T i) (anchor T j) x hi hj v

theorem topologicalPullback : topologicalPullbackType.{u} := by
  intro X Y P _ _ _ K _ T B h f hf
  obtain ⟨A, hA⟩ := (presents_iff T B).mp h
  have hPull : (A.pull f hf).Realizes (unitCocycle (pull T f hf)) :=
    Geo0702.PrincipalGluing.pullbackPresentation A (unitCocycle T) hA f hf
  exact (presents_iff _ _).mpr ⟨reindexCharts (A.pull f hf), reindexRealizes hPull⟩

theorem smoothPullback : smoothPullbackType.{u} := by
  intro X Y P _ _ _ K _ _ n m a b d S R L H hX hY T B h f hf hs
  obtain ⟨A, hA⟩ := (presents_iff _ _).mp h
  obtain ⟨hC, ⟨D⟩⟩ := Geo0702.PrincipalGluing.smoothPullbackPresentation B A
    (unitCocycle T.val) (unitCocycle_smooth hX T.val T.property) hA f hf hs
  let F := reindex (pull T.val f hf)
  have hF : ∀ i j, SmoothRegularity R (F.g i j) (F.baseSet i ∩ F.baseSet j) := by
    intro i j
    have hh := hC (anchor (pull T.val f hf) i) (anchor (pull T.val f hf) j)
    obtain ⟨g, hg, he⟩ := (hY _ ((F.isOpen_baseSet i).inter (F.isOpen_baseSet j)) _).mpr hh
    exact scalar_congr ((F.isOpen_baseSet i).inter (F.isOpen_baseSet j)) hg (fun x hx => he ⟨x, hx⟩)
  refine ⟨⟨F, hF⟩, rfl, D, ?_⟩
  change Presents F D.bundle.toPrincipalBundle
  rw [D.underlying]
  exact topologicalPullback T.val B.toPrincipalBundle h f hf

private lemma cont_of_scalar {n : ℕ} {a : ModelKind} [NormedAlgebra ℝ K]
    {S : SmoothManifold n a X} {f : X → UnitScalars K} {V : Set X}
    (hf : SmoothRegularity S f V) : ContinuousOn f V :=
  fun x hx => (Topology.IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr
    (hf x hx).1).continuousWithinAt

theorem forget : forgetType.{u} := by
  intro X _ n a K _ _ S
  let castLine : Presentation (SmoothRegularity (K := K) S) →
      Presentation ContinuousRegularity :=
    fun T => ⟨T.val, fun i j => cont_of_scalar (T.property i j)⟩
  refine ⟨Quot.lift (fun T => Quot.mk _ (castLine T)) ?_, fun T => ⟨(castLine T).property, rfl⟩⟩
  intro T U h
  obtain ⟨f, hf⟩ := h
  exact Quot.sound ⟨f, fun i j => cont_of_scalar (hf i j)⟩


section Algebra

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  {r : Regularity G X}

/-- Local regularity of coordinate changes, for continuous or smooth charts. -/
private structure RegularityLaws (r : Regularity G X) : Prop where
  congr : ∀ {f g V}, IsOpen V → r f V → EqOn f g V → r g V
  mono : ∀ {f V W}, r f W → V ⊆ W → r f V
  one : ∀ V, r (fun _ => 1) V
  mul : ∀ {f g V}, r f V → r g V → r (fun x => f x * g x) V
  inv : ∀ {f V}, r f V → r (fun x => (f x)⁻¹) V
  localize : ∀ {f V}, (∀ x ∈ V, ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ V ∧ r f W) → r f V

private lemma continuousLaws : RegularityLaws (ContinuousRegularity (G := G) (X := X)) where
  congr _ hf he := hf.congr he.symm
  mono hf h := hf.mono h
  one _ := continuousOn_const
  mul hf hg := hf.mul hg
  inv hf := hf.inv
  localize h := by
    intro x hx
    obtain ⟨W, hW, hxW, _, hf⟩ := h x hx
    exact ((hf x hxW).continuousAt (hW.mem_nhds hxW)).continuousWithinAt

private lemma scalar_mul {n : ℕ} {a : ModelKind} [NormedAlgebra ℝ K]
    {S : SmoothManifold n a X} {f g : X → K} {V : Set X}
    (hf : SmoothOnBase S f V) (hg : SmoothOnBase S g V) :
    SmoothOnBase S (fun x => f x * g x) V := by
  intro x hx
  refine ⟨(hf x hx).1.mul (hg x hx).1, ?_⟩
  intro c hc hcx
  obtain ⟨W, hW, hxW, F, hF, eF⟩ := (hf x hx).2 c hc hcx
  obtain ⟨Z, hZ, hxZ, H, hH, eH⟩ := (hg x hx).2 c hc hcx
  exact ⟨W ∩ Z, hW.inter hZ, ⟨hxW, hxZ⟩, fun y => F y * H y,
    (hF.mono inter_subset_left).mul (hH.mono inter_subset_right), eF.mul eH⟩

private lemma smoothLaws {n : ℕ} {a : ModelKind} [NormedAlgebra ℝ K]
    (S : SmoothManifold n a X) : RegularityLaws (SmoothRegularity (K := K) S) where
  congr hV hf he := scalar_congr hV hf (fun x hx => congrArg Subtype.val (he hx))
  mono hf h := fun x hx => hf x (h hx)
  one _ := by
    intro x _
    exact ⟨continuousAt_const, fun _ _ _ =>
      ⟨univ, isOpen_univ, mem_univ _, fun _ => 1, contDiffOn_const, EventuallyEq.rfl⟩⟩
  mul hf hg := scalar_mul hf hg
  inv := by
    intro f V hf x hx
    have hn : (f x : K) ≠ 0 := ne_zero_of_mem_unit_sphere (f x)
    refine ⟨(hf x hx).1.inv₀ hn, ?_⟩
    intro c hc hcx
    obtain ⟨W, hW, hxW, F, hF, eF⟩ := (hf x hx).2 c hc hcx
    have hnF : F (c x).val ≠ 0 := eF.eq_of_nhds.symm ▸ hn
    have hN : {y | F y ≠ 0} ∈ 𝓝 (c x).val :=
      (hF.continuousOn.continuousAt (hW.mem_nhds hxW)).eventually_ne hnF
    obtain ⟨Z, hZW, hZ, hxZ⟩ := mem_nhds_iff.mp (inter_mem (hW.mem_nhds hxW) hN)
    exact ⟨Z, hZ, hxZ, fun y => (F y)⁻¹,
      (hF.mono (fun y hy => (hZW hy).1)).inv (fun y hy => (hZW hy).2), eF.inv⟩
  localize h x hx := by
    obtain ⟨W, _, hxW, _, hf⟩ := h x hx
    exact hf x hxW

private lemma matrix_change {I : Type v} {J : Type w}
    (T : UnitTransitions G X I) (U : UnitTransitions G X J) (f : X → G)
    (i k : J) (j l : I) (x : X)
    (hi : x ∈ U.baseSet i) (hk : x ∈ U.baseSet k)
    (hj : x ∈ T.baseSet j) (hl : x ∈ T.baseSet l) :
    U.g i k x * Specs.Geo0702.Spin.LineBundles.matrix T U f k l x * T.g l j x = Specs.Geo0702.Spin.LineBundles.matrix T U f i j x := by
  simp only [Specs.Geo0702.Spin.LineBundles.matrix, ← mul_assoc, U.comp i k (anchor U x) x hi hk (mem_anchor U x)]
  rw [mul_assoc (_ * f x), T.comp (anchor T x) l j x (mem_anchor T x) hl hj]

private lemma fromMatrix (laws : RegularityLaws r) {I : Type v} {J : Type w}
    {T : UnitTransitions G X I} {U : UnitTransitions G X J}
    (A : J → I → X → G)
    (hr : ∀ i j, r (A i j) (U.baseSet i ∩ T.baseSet j))
    (he : ∀ i k j l x, x ∈ U.baseSet i → x ∈ U.baseSet k →
      x ∈ T.baseSet j → x ∈ T.baseSet l → U.g i k x * A k l x * T.g l j x = A i j x) :
    Isomorphic r T U := by
  refine ⟨fun x => A (anchor U x) (anchor T x) x, fun i j => ?_⟩
  apply laws.congr ((U.isOpen_baseSet i).inter (T.isOpen_baseSet j)) (hr i j)
  intro x hx
  exact (he i (anchor U x) j (anchor T x) x hx.1 (mem_anchor U x) hx.2
    (mem_anchor T x)).symm

private lemma sameCharts (laws : RegularityLaws r)
    {I : Type v} {J : Type w} {T : UnitTransitions G X I} {U : UnitTransitions G X J}
    (e : J → I) (hb : ∀ i, U.baseSet i ⊆ T.baseSet (e i))
    (hg : ∀ i k x, x ∈ U.baseSet i → x ∈ U.baseSet k → U.g i k x = T.g (e i) (e k) x)
    (hT : ∀ i j, r (T.g i j) (T.baseSet i ∩ T.baseSet j)) :
    Isomorphic r T U :=
  fromMatrix laws (fun i j => T.g (e i) j)
    (fun i j => laws.mono (hT (e i) j) (fun _ hx => ⟨hb i hx.1, hx.2⟩))
    (by
      intro i k j l x hi hk hj hl
      rw [hg i k x hi hk, T.comp (e i) (e k) l x (hb i hi) (hb k hk) hl,
        T.comp (e i) l j x (hb i hi) hl hj])

private lemma symmIso (laws : RegularityLaws r) {I J : Type u}
    {T : UnitTransitions G X I} {U : UnitTransitions G X J} (h : Isomorphic r T U) :
    Isomorphic r U T := by
  obtain ⟨f, hf⟩ := h
  refine ⟨fun x => (f x)⁻¹, fun i j => ?_⟩
  apply laws.congr ((T.isOpen_baseSet i).inter (U.isOpen_baseSet j))
    (laws.mono (laws.inv (hf j i)) (fun _ hx => ⟨hx.2, hx.1⟩))
  intro x hx
  have invg {J' : Type u} (V : UnitTransitions G X J') (i j : J')
      (hi : x ∈ V.baseSet i) (hj : x ∈ V.baseSet j) :
      (V.g i j x)⁻¹ = V.g j i x := by
    rw [← mul_right_inj (a := V.g i j x), mul_inv_cancel, V.comp i j i x hi hj hi, V.self i x hi]
  simp only [Specs.Geo0702.Spin.LineBundles.matrix, mul_inv_rev, invg T _ _ (mem_anchor T x) hx.1,
    invg U _ _ hx.2 (mem_anchor U x), mul_assoc]

private lemma transIso (laws : RegularityLaws r) {I J C : Type u}
    {T : UnitTransitions G X I} {U : UnitTransitions G X J} {V : UnitTransitions G X C}
    (h : Isomorphic r T U) (h' : Isomorphic r U V) : Isomorphic r T V := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  refine ⟨fun x => g x * f x, fun i j => laws.localize ?_⟩
  intro x hx
  obtain ⟨k, hk⟩ := U.covers x
  refine ⟨(V.baseSet i ∩ T.baseSet j) ∩ U.baseSet k,
    ((V.isOpen_baseSet i).inter (T.isOpen_baseSet j)).inter (U.isOpen_baseSet k),
    ⟨hx, hk⟩, inter_subset_left, ?_⟩
  apply laws.congr (((V.isOpen_baseSet i).inter (T.isOpen_baseSet j)).inter (U.isOpen_baseSet k))
    (laws.mul (laws.mono (hg i k) (fun _ hy => ⟨hy.1.1, hy.2⟩))
      (laws.mono (hf k j) (fun _ hy => ⟨hy.2, hy.1.2⟩)))
  intro y hy
  simp only [Specs.Geo0702.Spin.LineBundles.matrix]
  calc
    _ = V.g i (anchor V y) y * g y *
        (U.g (anchor U y) k y * U.g k (anchor U y) y) * f y * T.g (anchor T y) j y := by ac_rfl
    _ = _ := by
      rw [U.comp _ _ _ y (mem_anchor U y) hy.2 (mem_anchor U y), U.self _ y (mem_anchor U y)]
      simp only [mul_one]
      ac_rfl

end Algebra


section ClassGroup

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  {r : Regularity G X} (laws : RegularityLaws r)

private abbrev HasRegularTransitions {I : Type v} (r : Regularity G X)
    (T : UnitTransitions G X I) : Prop :=
  ∀ i j, r (T.g i j) (T.baseSet i ∩ T.baseSet j)

include laws
private lemma tensor_regular {I J : Type u}
    {T : UnitTransitions G X I} {U : UnitTransitions G X J}
    (hT : HasRegularTransitions r T) (hU : HasRegularTransitions r U) :
    HasRegularTransitions r (tensor T U) :=
  fun i j => laws.mul
    (laws.mono (hT i.1 j.1) (fun _ hx => ⟨hx.1.1, hx.2.1⟩))
    (laws.mono (hU i.2 j.2) (fun _ hx => ⟨hx.1.2, hx.2.2⟩))

private lemma reindex_iso {I : Type v} {T : UnitTransitions G X I}
    (hT : HasRegularTransitions r T) : Isomorphic r T (reindex T) :=
  sameCharts laws (anchor T) (fun _ => Subset.rfl) (fun _ _ _ _ _ => rfl) hT

private lemma tensorIso {I J I' J' : Type u}
    {T : UnitTransitions G X I} {U : UnitTransitions G X J}
    {T' : UnitTransitions G X I'} {U' : UnitTransitions G X J'}
    (h : Isomorphic r T T') (h' : Isomorphic r U U') :
    Isomorphic r (tensor T U) (tensor T' U') := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  let A := Specs.Geo0702.Spin.LineBundles.matrix T T' f
  let B := Specs.Geo0702.Spin.LineBundles.matrix U U' g
  refine fromMatrix laws (fun i j x => A i.1 j.1 x * B i.2 j.2 x)
    (fun i j => laws.mul (laws.mono (hf i.1 j.1) (fun _ hx => ⟨hx.1.1, hx.2.1⟩))
      (laws.mono (hg i.2 j.2) (fun _ hx => ⟨hx.1.2, hx.2.2⟩))) ?_
  intro i k j l x hi hk hj hl
  change (T'.g i.1 k.1 x * U'.g i.2 k.2 x) * (A k.1 l.1 x * B k.2 l.2 x) *
    (T.g l.1 j.1 x * U.g l.2 j.2 x) = _
  calc
    _ = (T'.g i.1 k.1 x * A k.1 l.1 x * T.g l.1 j.1 x) *
        (U'.g i.2 k.2 x * B k.2 l.2 x * U.g l.2 j.2 x) := by ac_rfl
    _ = _ := congrArg₂ (· * ·)
      (matrix_change T T' f _ _ _ _ x hi.1 hk.1 hj.1 hl.1)
      (matrix_change U U' g _ _ _ _ x hi.2 hk.2 hj.2 hl.2)

private lemma dualIso {I : Type v} {J : Type w} {T : UnitTransitions G X I} {U : UnitTransitions G X J}
    (h : Isomorphic r T U) : Isomorphic r (dual T) (dual U) := by
  obtain ⟨f, hf⟩ := h
  refine fromMatrix laws (fun i j x => (Specs.Geo0702.Spin.LineBundles.matrix T U f i j x)⁻¹)
    (fun i j => laws.inv (hf i j)) ?_
  intro i k j l x hi hk hj hl
  simp only [dual, ← mul_inv]
  rw [matrix_change T U f i k j l x hi hk hj hl]

private def oneRep : Presentation r := ⟨trivial, fun _ _ => laws.one _⟩

private def mulRep (T U : Presentation r) : Presentation r :=
  ⟨reindex (tensor T.val U.val), fun i j =>
    tensor_regular laws T.property U.property (anchor (tensor T.val U.val) i)
      (anchor (tensor T.val U.val) j)⟩

private def invRep (T : Presentation r) : Presentation r :=
  ⟨dual T.val, fun i j => laws.inv (T.property i j)⟩

private def classMul : Classes r → Classes r → Classes r :=
  fun x y => Quot.liftOn₂ x y (fun T U => Quot.mk _ (mulRep laws T U))
    (fun T U U' h => Quot.sound (transIso laws
      (symmIso laws (reindex_iso laws (tensor_regular laws T.property U.property)))
      (transIso laws (tensorIso laws (sameCharts laws id (fun _ => Subset.rfl)
        (fun _ _ _ _ _ => rfl) T.property) h)
        (reindex_iso laws (tensor_regular laws T.property U'.property)))))
    (fun T T' U h => Quot.sound (transIso laws
      (symmIso laws (reindex_iso laws (tensor_regular laws T.property U.property)))
      (transIso laws (tensorIso laws h (sameCharts laws id (fun _ => Subset.rfl)
        (fun _ _ _ _ _ => rfl) U.property))
        (reindex_iso laws (tensor_regular laws T'.property U.property)))))

private def classInv : Classes r → Classes r :=
  Quot.lift (fun T => Quot.mk _ (invRep laws T)) (fun _ _ h => Quot.sound (dualIso laws h))

private theorem classMul_comm (T U : Presentation r) :
    Isomorphic r (mulRep laws T U).val (mulRep laws U T).val := by
  let W := tensor T.val U.val
  have hW : HasRegularTransitions r W := tensor_regular laws T.property U.property
  refine transIso laws (symmIso laws (reindex_iso laws hW)) ?_
  apply sameCharts laws (fun i => (anchor (tensor U.val T.val) i).swap) _ _ hW
  · intro i x hx
    exact ⟨hx.2, hx.1⟩
  · intro i k x _ _
    exact mul_comm _ _

private theorem classMul_assoc (T U V : Presentation r) :
    Isomorphic r (mulRep laws (mulRep laws T U) V).val
      (mulRep laws T (mulRep laws U V)).val := by
  let W := tensor (tensor T.val U.val) V.val
  have hW : HasRegularTransitions r W :=
    tensor_regular laws (tensor_regular laws T.property U.property) V.property
  let left := anchor (tensor (mulRep laws T U).val V.val)
  let right := anchor (tensor T.val (mulRep laws U V).val)
  have hleft : Isomorphic r W (mulRep laws (mulRep laws T U) V).val :=
    sameCharts laws (fun i => (anchor (tensor T.val U.val) (left i).1, (left i).2))
      (fun _ => Subset.rfl) (fun _ _ _ _ _ => rfl) hW
  have hright : Isomorphic r W (mulRep laws T (mulRep laws U V)).val := by
    apply sameCharts laws
      (fun i => (((right i).1, (anchor (tensor U.val V.val) (right i).2).1),
        (anchor (tensor U.val V.val) (right i).2).2)) _ _ hW
    · intro i x hx
      exact ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩
    · intro i k x _ _
      exact (mul_assoc _ _ _).symm
  exact transIso laws (symmIso laws hleft) hright

private theorem classMul_one (T : Presentation r) :
    Isomorphic r (mulRep laws (oneRep laws) T).val T.val := by
  apply symmIso laws
  apply sameCharts laws (fun i => (anchor (tensor (oneRep laws).val T.val) i).2) _ _ T.property
  · exact fun _ _ hx => hx.2
  · intros
    exact one_mul _

private theorem classMul_inv (T : Presentation r) :
    Isomorphic r (mulRep laws (invRep laws T) T).val (oneRep laws).val := by
  let W := tensor (invRep laws T).val T.val
  have hW : HasRegularTransitions r W := tensor_regular laws (invRep laws T).property T.property
  refine transIso laws (symmIso laws (reindex_iso laws hW)) ?_
  let D : UnitTransitions G X X :=
    { baseSet := T.val.baseSet
      isOpen_baseSet := T.val.isOpen_baseSet
      covers := T.val.covers
      g := fun _ _ _ => 1
      continuousOn_g := fun _ _ => continuousOn_const
      self := fun _ _ _ => rfl
      comp := fun _ _ _ _ _ _ _ => one_mul _ }
  have hD : Isomorphic r W D := by
    apply sameCharts laws (fun i => (i, i)) _ _ hW
    · exact fun _ _ h => ⟨h, h⟩
    · intro i j x hi hj
      exact (inv_mul_cancel (T.val.g i j x)).symm
  have he : Isomorphic r (oneRep laws).val D :=
    sameCharts laws id (fun _ => subset_univ _) (fun _ _ _ _ _ => rfl) (oneRep laws).property
  exact transIso laws hD (symmIso laws he)

private theorem buildGroup : classGroupLaw r := by
  letI : Mul (Classes r) := ⟨classMul laws⟩
  letI : Inv (Classes r) := ⟨classInv laws⟩
  letI : One (Classes r) := ⟨Quot.mk _ (oneRep laws)⟩
  let C : Group (Classes r) := Group.ofLeftAxioms
    (by intro a b c; induction a using Quot.ind; induction b using Quot.ind
        induction c using Quot.ind; exact Quot.sound (classMul_assoc laws _ _ _))
    (by intro a; induction a using Quot.ind; exact Quot.sound (classMul_one laws _))
    (by intro a; induction a using Quot.ind; exact Quot.sound (classMul_inv laws _))
  let A : CommGroup (Classes r) :=
    { C with
      mul_comm := by intro a b; induction a using Quot.ind; induction b using Quot.ind
                     exact Quot.sound (classMul_comm laws _ _) }
  exact ⟨A, ⟨(oneRep laws).property, rfl⟩,
    fun T U => ⟨(mulRep laws T U).property, rfl⟩, fun T => ⟨(invRep laws T).property, rfl⟩⟩

end ClassGroup

theorem topologicalGroup : topologicalGroupType.{u} := by
  intro X _ K _
  exact buildGroup continuousLaws

theorem smoothGroup : smoothGroupType.{u} := by
  intro X _ n a K _ _ S
  exact buildGroup (smoothLaws S)



section PrincipalComparison

open private point_coord coord_point coord_act point_act continuous_point continuous_coord
  coord_congr point_transition from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing

variable {P Q : Type u} [TopologicalSpace P] [TopologicalSpace Q]
  {B : PrincipalBundle (ULift.{u} (UnitScalars K)) X P}
  {D : PrincipalBundle (ULift.{u} (UnitScalars K)) X Q}
  {T U : UnitTransitions (UnitScalars K) X X}
  (A : Charts (unitCover T) B) (F : Charts (unitCover U) D)
  (hA : A.Realizes (unitCocycle T)) (hF : F.Realizes (unitCocycle U))

local notation "α" => Specs.Geo0702.Spin.LineBundles.matrix

private def toPrincipal (f : X → UnitScalars K) (p : P) : Q :=
  let x := B.proj p
  let j := anchor T x
  let i := anchor U x
  F.point i ⟨x, mem_anchor U x⟩ (ULift.up (f x) * A.coord j p (mem_anchor T x))

private lemma toPrincipal_over (f : X → UnitScalars K) (p : P) :
    D.proj (toPrincipal A F f p) = B.proj p := F.proj_point _ _ _

include hA hF in
private lemma toPrincipal_coord (f : X → UnitScalars K) (p : P) (i j : X)
    (hi : B.proj p ∈ U.baseSet i) (hj : B.proj p ∈ T.baseSet j) :
    toPrincipal A F f p =
      F.point i ⟨B.proj p, hi⟩ (ULift.up (α T U f i j (B.proj p)) * A.coord j p hj) := by
  let x := B.proj p
  let k := anchor T x
  let l := anchor U x
  have hc : A.coord k p (mem_anchor T x) =
      ULift.up (T.g k j x) * A.coord j p hj :=
    (coord_congr A k (point_coord A j p hj).symm _ _).trans
      (hA k j x (mem_anchor T x) hj (A.coord j p hj))
  change F.point l ⟨x, mem_anchor U x⟩
      (ULift.up (f x) * A.coord k p (mem_anchor T x)) = _
  rw [hc, point_transition F (unitCocycle U) hF i l x hi (mem_anchor U x)]
  simp only [unitCocycle, Specs.Geo0702.Spin.LineBundles.matrix, ← mul_assoc]
  rfl

include hA hF in
private lemma toPrincipal_point (f : X → UnitScalars K) (i j x : X)
    (hi : x ∈ U.baseSet i) (hj : x ∈ T.baseSet j) (v : ULift.{u} (UnitScalars K)) :
    toPrincipal A F f (A.point j ⟨x, hj⟩ v) =
      F.point i ⟨x, hi⟩ (ULift.up (α T U f i j x) * v) := by
  have hx := A.proj_point j ⟨x, hj⟩ v
  have hi' : B.proj (A.point j ⟨x, hj⟩ v) ∈ U.baseSet i := hx.symm ▸ hi
  have hj' : B.proj (A.point j ⟨x, hj⟩ v) ∈ T.baseSet j := hx.symm ▸ hj
  have he : (⟨B.proj (A.point j ⟨x, hj⟩ v), hi'⟩ : U.baseSet i) = ⟨x, hi⟩ :=
    Subtype.ext hx
  rw [toPrincipal_coord A F hA hF f _ i j hi' hj', coord_point, he, hx]

include hA hF in
private lemma toPrincipal_continuous (f : X → UnitScalars K)
    (hf : ∀ i j, ContinuousOn (α T U f i j) (U.baseSet i ∩ T.baseSet j)) :
    Continuous (toPrincipal A F f) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨i, hi⟩ := U.covers (B.proj p)
  obtain ⟨j, hj⟩ := T.covers (B.proj p)
  let V := B.proj ⁻¹' (U.baseSet i ∩ T.baseSet j)
  have hV : IsOpen V := ((U.isOpen_baseSet i).inter (T.isOpen_baseSet j)).preimage B.continuous_proj
  have hp : p ∈ V := ⟨hi, hj⟩
  apply (continuousWithinAt_iff_continuousAt (hV.mem_nhds hp)).mp
  apply (continuousWithinAt_iff_continuousAt_domRestrict (toPrincipal A F f) (s := V) hp).mpr
  have hx : Continuous (fun z : V => (⟨B.proj z.val, z.property⟩ :
      ↥(U.baseSet i ∩ T.baseSet j))) := (B.continuous_proj.comp continuous_subtype_val).subtype_mk _
  have hU : Continuous (fun z : V => (⟨B.proj z.val, z.property.1⟩ : U.baseSet i)) :=
    (B.continuous_proj.comp continuous_subtype_val).subtype_mk _
  have hT : Continuous (fun z : V => (⟨z.val, z.property.2⟩ : B.proj ⁻¹' T.baseSet j)) :=
    continuous_subtype_val.subtype_mk _
  have hc := Homeomorph.ulift.symm.continuous.comp
    ((continuousOn_iff_continuous_domRestrict.mp (hf i j)).comp hx)
  exact ((continuous_point F i).comp (hU.prodMk
    (hc.mul ((continuous_coord A j).comp hT)))).continuousAt.congr
      (Eventually.of_forall fun z : V =>
        (toPrincipal_coord A F hA hF f z.val i j z.property.1 z.property.2).symm)

private lemma inverse_matrix (f : X → UnitScalars K) (i j x : X)
    (hi : x ∈ T.baseSet i) (hj : x ∈ U.baseSet j) :
    α U T (fun y => (f y)⁻¹) i j x = (α T U f j i x)⁻¹ := by
  have invg (V : UnitTransitions (UnitScalars K) X X) (i j : X)
      (hi : x ∈ V.baseSet i) (hj : x ∈ V.baseSet j) :
      (V.g i j x)⁻¹ = V.g j i x := by
    rw [← mul_right_inj (a := V.g i j x), mul_inv_cancel, V.comp i j i x hi hj hi, V.self i x hi]
  simp only [Specs.Geo0702.Spin.LineBundles.matrix, mul_inv_rev, invg T _ _ (mem_anchor T x) hi,
    invg U _ _ hj (mem_anchor U x), mul_assoc]

include hA hF in
private lemma equiv_toPrincipal (f : X → UnitScalars K) (p : P)
    (g : ULift.{u} (UnitScalars K)) :
    toPrincipal A F f (B.action.act p g) = D.action.act (toPrincipal A F f p) g := by
  obtain ⟨j, hj⟩ := T.covers (B.proj p)
  let x := B.proj p
  obtain ⟨i, hi⟩ := U.covers x
  let v := A.coord j p hj
  have hp : A.point j ⟨x, hj⟩ v = p := point_coord A j p hj
  rw [← hp, point_act A, toPrincipal_point A F hA hF f i j x hi hj,
    toPrincipal_point A F hA hF f i j x hi hj, point_act F, mul_assoc]

include hA hF in
private lemma leftInv_toPrincipal (f : X → UnitScalars K) :
    Function.LeftInverse (toPrincipal F A (fun x => (f x)⁻¹)) (toPrincipal A F f) := by
  intro p
  let x := B.proj p
  let i := anchor U x
  let j := anchor T x
  have hi := mem_anchor U x
  have hj := mem_anchor T x
  rw [toPrincipal_coord A F hA hF f p i j hi hj, toPrincipal_point F A hF hA _ j i x hj hi,
    inverse_matrix f j i x hj hi]
  change A.point j ⟨x, hj⟩ (((ULift.up (α T U f i j x))⁻¹) *
    (ULift.up (α T U f i j x) * A.coord j p hj)) = p
  rw [inv_mul_cancel_left, point_coord]

include hA hF in
private def principalIsoOf (f : X → UnitScalars K)
    (hf : ∀ i j, ContinuousOn (α T U f i j) (U.baseSet i ∩ T.baseSet j)) :
    PrincipalIso B D where
  toHomeomorph :=
    { toFun := toPrincipal A F f
      invFun := toPrincipal F A (fun x => (f x)⁻¹)
      left_inv := leftInv_toPrincipal A F hA hF f
      right_inv := by
        intro q
        exact (by simpa only [inv_inv] using
          (leftInv_toPrincipal F A hF hA (fun x => (f x)⁻¹) q))
      continuous_toFun := toPrincipal_continuous A F hA hF f hf
      continuous_invFun := by
        apply toPrincipal_continuous F A hF hA
        intro i j
        exact ((hf j i).inv.mono (fun _ hx => ⟨hx.2, hx.1⟩)).congr
          (fun x hx => inverse_matrix f i j x hx.1 hx.2) }
  over_base := toPrincipal_over A F f
  equivariant := equiv_toPrincipal A F hA hF f

private def fromPrincipal (φ : PrincipalIso B D) (x : X) : UnitScalars K :=
  (F.coord (anchor U x) (φ.toHomeomorph (A.point (anchor T x) ⟨x, mem_anchor T x⟩ 1))
    (by rw [φ.over_base, A.proj_point]; exact mem_anchor U x)).down

include hA hF in
private lemma fromPrincipal_formula (φ : PrincipalIso B D) (i j x : X)
    (hi : x ∈ U.baseSet i) (hj : x ∈ T.baseSet j) (v : ULift.{u} (UnitScalars K)) :
    φ.toHomeomorph (A.point j ⟨x, hj⟩ v) =
      F.point i ⟨x, hi⟩ (ULift.up (α T U (fromPrincipal A F φ) i j x) * v) := by
  have hAnchor :
      φ.toHomeomorph (A.point (anchor T x) ⟨x, mem_anchor T x⟩ 1) =
        F.point (anchor U x) ⟨x, mem_anchor U x⟩ (ULift.up (fromPrincipal A F φ x)) := by
    let y := φ.toHomeomorph (A.point (anchor T x) ⟨x, mem_anchor T x⟩ 1)
    have he : D.proj y = x := (φ.over_base _).trans (A.proj_point _ _ _)
    have hy : D.proj y ∈ U.baseSet (anchor U x) := he.symm ▸ mem_anchor U x
    have hh := point_coord F (anchor U x) y hy
    have hz : (⟨D.proj y, hy⟩ : U.baseSet (anchor U x)) = ⟨x, mem_anchor U x⟩ :=
      Subtype.ext he
    rw [hz] at hh
    exact hh.symm
  rw [point_transition A (unitCocycle T) hA (anchor T x) j x (mem_anchor T x) hj,
    ← one_mul ((unitCocycle T).g (anchor T x) j ⟨x, mem_anchor T x, hj⟩ * v),
    ← point_act, φ.equivariant, hAnchor, point_act,
    point_transition F (unitCocycle U) hF i (anchor U x) x hi (mem_anchor U x)]
  simp only [unitCocycle, Specs.Geo0702.Spin.LineBundles.matrix, ← mul_assoc]
  rfl

include hA hF in
private lemma fromPrincipal_continuous (φ : PrincipalIso B D) (i j : X) :
    ContinuousOn (α T U (fromPrincipal A F φ) i j) (U.baseSet i ∩ T.baseSet j) := by
  let V := U.baseSet i ∩ T.baseSet j
  let ψ (x : V) := φ.toHomeomorph (A.point j ⟨x.val, x.property.2⟩ 1)
  have hψ : Continuous ψ := φ.toHomeomorph.continuous.comp
    ((continuous_point A j).comp ((continuous_subtype_val.subtype_mk _).prodMk continuous_const))
  have hψi (x : V) : D.proj (ψ x) ∈ U.baseSet i := by
    dsimp [ψ]
    rw [φ.over_base, A.proj_point]
    exact x.property.1
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply (Homeomorph.ulift.continuous.comp ((continuous_coord F i).comp
    (hψ.subtype_mk hψi))).congr
  intro x
  change (F.coord i (ψ x) (hψi x)).down = α T U (fromPrincipal A F φ) i j x.val
  have hh := fromPrincipal_formula A F hA hF φ i j x.val x.property.1 x.property.2 1
  simp only [mul_one] at hh
  exact congrArg ULift.down ((coord_congr F i hh _ _).trans (coord_point F i _ _))

end PrincipalComparison

theorem topologicalCorrespondence : topologicalCorrespondenceType.{u} := by
  intro X _ K _
  refine ⟨fun _ => topologicalFrames, topologicalAssociation, ?_⟩
  intro P Q _ _ B D T U hT hU
  obtain ⟨A, hA⟩ := (presents_iff T.val B).mp hT
  obtain ⟨F, hF⟩ := (presents_iff U.val D).mp hU
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨principalIsoOf A F hA hF f hf⟩
  · rintro ⟨φ⟩
    exact ⟨fromPrincipal A F φ, fromPrincipal_continuous A F hA hF φ⟩


section SmoothComparison

open _root_.SmoothManifolds.ProductData
open _root_.SmoothManifolds (exists_openSubset_smoothManifold differential_product exists_productCoordinates)
open private smooth_comp smooth_pair smooth_restrict smooth_to_open smooth_of_restrictions
  smooth_coords coords coords_apply coords_symm_apply point_coord coord_point coord_congr
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing

variable {n d : ℕ} {a : ModelKind} [NormedAlgebra ℝ K]
  {S : SmoothManifold n a X} {L : SmoothManifold d .euclidean (ULift.{u} (UnitScalars K))}
  {H : LieGroupStructure L} {P Q : Type u} [TopologicalSpace P] [TopologicalSpace Q]
  {B : SmoothPrincipalBundle S L H P} {D : SmoothPrincipalBundle S L H Q}
  {T U : UnitTransitions (UnitScalars K) X X}
  (A : Charts (unitCover T) B.toPrincipalBundle) (F : Charts (unitCover U) D.toPrincipalBundle)
  (hA : A.Realizes (unitCocycle T)) (hF : F.Realizes (unitCocycle U))

local notation "α" => Specs.Geo0702.Spin.LineBundles.matrix

private lemma smooth_inclusion {E : Type u} [TopologicalSpace E]
    {q : ℕ} {k : ModelKind} (M : SmoothManifold q k E)
    {V W : Set E} (hV : IsOpen V) (hW : IsOpen W) (h : V ⊆ W) :
    IsSmoothMap (openManifold M V hV) (openManifold M W hW)
      (fun x : V => ⟨x.val, h x.property⟩) :=
  smooth_to_open hW Subtype.val (exists_openSubset_smoothManifold M V hV).choose_spec.2.2
    (fun x : V => h x.property)

include hA hF in
private lemma toPrincipal_smooth (test : ScalarTest S L) (f : X → UnitScalars K)
    (hf : ∀ i j, SmoothRegularity S (α T U f i j) (U.baseSet i ∩ T.baseSet j)) :
    IsSmoothMap B.totalManifold D.totalManifold (toPrincipal A F f) := by
  let V (ij : X × X) := U.baseSet ij.1 ∩ T.baseSet ij.2
  have hV (ij : X × X) : IsOpen (V ij) := (U.isOpen_baseSet ij.1).inter (T.isOpen_baseSet ij.2)
  let W (ij : X × X) := B.proj ⁻¹' V ij
  have hW (ij : X × X) : IsOpen (W ij) := (hV ij).preimage B.continuous_proj
  apply smooth_of_restrictions W hW (fun p => ⟨(anchor U (B.proj p), anchor T (B.proj p)),
    mem_anchor U _, mem_anchor T _⟩)
  rintro ⟨i, j⟩
  let ij := (i, j)
  let XP := openManifold B.totalManifold (W ij) (hW ij)
  let XQ := openManifold D.totalManifold (D.proj ⁻¹' U.baseSet i)
    ((U.isOpen_baseSet i).preimage D.continuous_proj)
  let YV := openManifold S (V ij) (hV ij)
  let YU := openManifold S (U.baseSet i) (U.isOpen_baseSet i)
  obtain ⟨Z, hZ, _⟩ := smooth_coords B A j
  obtain ⟨R, _, hR⟩ := smooth_coords D F i
  have hBase : IsSmoothMap XP YV (fun p : W ij => ⟨B.proj p.val, p.property⟩) :=
    smooth_restrict (hW ij) (hV ij) B.proj B.smooth_proj (fun _ hx => hx)
  have hTarget : IsSmoothMap XP YU (fun p : W ij => ⟨B.proj p.val, p.property.1⟩) :=
    smooth_comp hBase (smooth_inclusion S (hV ij) (U.isOpen_baseSet i) inter_subset_left)
  have hSrc := smooth_inclusion B.totalManifold (hW ij)
    ((T.isOpen_baseSet j).preimage B.continuous_proj)
    (fun (p : P) (hp : p ∈ W ij) => hp.2)
  have hCoord : IsSmoothMap XP L (fun p : W ij => A.coord j p.val p.property.2) := by
    have hproj := (differential_product _ _ Z.coordinates Z.manifold Z.atlas_eq).2.1
    convert smooth_comp (smooth_comp hSrc hZ) hproj using 1
    funext p
    exact (congrArg Prod.snd (coords_apply A j ⟨p.val, p.property.2⟩)).symm
  have hGauge : IsSmoothMap YV L (fun p : V ij => ULift.up (α T U f i j p.val)) :=
    (test _ (hV ij) _).mp ⟨_, hf i j, fun _ => rfl⟩
  let GG : PrincipalProduct (c := .euclidean) L L :=
    ⟨H.productCoordinates, H.productManifold, H.productAtlas⟩
  have hPair := smooth_pair GG _ _ (smooth_comp hBase hGauge) hCoord
  have hMul : IsSmoothMap XP L (fun p : W ij =>
      ULift.up (α T U f i j (B.proj p.val)) * A.coord j p.val p.property.2) :=
    smooth_comp hPair H.multiplication_smooth
  have hPair' := smooth_pair R _ _ hTarget hMul
  have hIncl : IsSmoothMap XQ D.totalManifold Subtype.val :=
    (exists_openSubset_smoothManifold _ _ _).choose_spec.2.2
  convert smooth_comp hPair' (smooth_comp hR hIncl) using 1
  funext p
  exact toPrincipal_coord A F hA hF f p.val i j p.property.1 p.property.2

include hA hF in
private lemma fromPrincipal_smooth (test : ScalarTest S L) (φ : SmoothPrincipalIso B D)
    (i j : X) :
    SmoothRegularity S (α T U (fromPrincipal A F φ.toPrincipalIso) i j)
      (U.baseSet i ∩ T.baseSet j) := by
  let V := U.baseSet i ∩ T.baseSet j
  have hV : IsOpen V := (U.isOpen_baseSet i).inter (T.isOpen_baseSet j)
  let YV := openManifold S V hV
  let W := D.proj ⁻¹' U.baseSet i
  have hW : IsOpen W := (U.isOpen_baseSet i).preimage D.continuous_proj
  obtain ⟨Z, _, hZ⟩ := smooth_coords B A j
  obtain ⟨R, hR, _⟩ := smooth_coords D F i
  have hIncl : IsSmoothMap YV (openManifold S (T.baseSet j) (T.isOpen_baseSet j))
      (fun x : V => ⟨x.val, x.property.2⟩) :=
    smooth_inclusion S hV (T.isOpen_baseSet j) inter_subset_right
  have hOne : IsSmoothMap YV L (fun _ => 1) := by
    intro p
    refine ⟨continuousAt_const, fun _ _ e _ _ _ =>
      ⟨univ, isOpen_univ, mem_univ _, fun _ => (e 1).val, contDiffOn_const, EventuallyEq.rfl⟩⟩
  have hInclP : IsSmoothMap (openManifold B.totalManifold (B.proj ⁻¹' T.baseSet j)
      ((T.isOpen_baseSet j).preimage B.continuous_proj)) B.totalManifold Subtype.val :=
    (exists_openSubset_smoothManifold _ _ _).choose_spec.2.2
  let ψ (x : V) := φ.toHomeomorph (A.point j ⟨x.val, x.property.2⟩ 1)
  have hPoint : IsSmoothMap YV B.totalManifold
      (fun x : V => A.point j ⟨x.val, x.property.2⟩ 1) := by
    have hp := smooth_pair Z _ _ hIncl hOne
    let WJ : Set P := B.proj ⁻¹' T.baseSet j
    let XPJ := openManifold B.totalManifold WJ ((T.isOpen_baseSet j).preimage B.continuous_proj)
    have hp' : IsSmoothMap YV XPJ (fun x : V => (coords A j).symm (⟨x.val, x.property.2⟩, 1)) :=
      smooth_comp hp hZ
    exact smooth_comp (g := (Subtype.val : WJ → P)) hp' hInclP
  have hψ : IsSmoothMap YV D.totalManifold ψ :=
    smooth_comp hPoint φ.smooth_toFun
  have hψi (x : V) : ψ x ∈ W := by
    change D.proj (φ.toHomeomorph (A.point j ⟨x.val, x.property.2⟩ 1)) ∈ U.baseSet i
    rw [φ.over_base, A.proj_point]
    exact x.property.1
  have hφ := smooth_to_open hW ψ hψ hψi
  let f (x : V) := (α T U (fromPrincipal A F φ.toPrincipalIso) i j x.val :
    UnitScalars K)
  have hh : IsSmoothMap YV L (fun x => ULift.up (f x)) := by
    have hsnd := (differential_product _ _ R.coordinates R.manifold R.atlas_eq).2.1
    convert smooth_comp (smooth_comp hφ hR) hsnd using 1
    funext x
    change ULift.up (f x) = (coords F i ⟨ψ x, hψi x⟩).2
    rw [coords_apply]
    have he := fromPrincipal_formula A F hA hF φ.toPrincipalIso i j x.val x.property.1 x.property.2 1
    simp only [mul_one] at he
    exact ((coord_congr F i he (hψi x) _).trans (coord_point F i _ _)).symm
  obtain ⟨g, hg, he⟩ := (test V hV _).mpr hh
  exact scalar_congr hV hg (fun x hx => he ⟨x, hx⟩)

end SmoothComparison

theorem smoothCorrespondence : smoothCorrespondenceType.{u} := by
  intro X _ n a K _ _ S d L H test
  refine ⟨smoothFrames H test, smoothAssociation test, ?_⟩
  intro P Q _ _ B D T U hT hU
  obtain ⟨A, hA⟩ := (presents_iff T.val B.toPrincipalBundle).mp hT
  obtain ⟨F, hF⟩ := (presents_iff U.val D.toPrincipalBundle).mp hU
  constructor
  · rintro ⟨f, hf⟩
    let φ := principalIsoOf A F hA hF f (fun i j => cont_of_scalar (hf i j))
    refine ⟨⟨φ, toPrincipal_smooth A F hA hF test f hf, ?_⟩⟩
    change IsSmoothMap D.totalManifold B.totalManifold (toPrincipal F A (fun x => (f x)⁻¹))
    apply toPrincipal_smooth F A hF hA test
    intro i j
    exact (smoothLaws S).congr ((T.val.isOpen_baseSet i).inter (U.val.isOpen_baseSet j))
      ((smoothLaws S).mono ((smoothLaws S).inv (hf j i)) (fun _ hx => ⟨hx.2, hx.1⟩))
      (fun x hx => (inverse_matrix f i j x hx.1 hx.2).symm)
  · rintro ⟨φ⟩
    exact ⟨fromPrincipal A F φ.toPrincipalIso, fromPrincipal_smooth A F hA hF test φ⟩


theorem continuousReindex : continuousReindexType.{u, v} := by
  intro X _ K _ I T
  exact reindex_iso continuousLaws T.continuousOn_g

theorem smoothReindex : smoothReindexType.{u, v} := by
  intro X _ K _ _ n a S I T
  exact reindex_iso (smoothLaws S) T.smooth_g

section PullbackClasses

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  {r : Regularity G X} {s : Regularity G Y}

private theorem pullbackOnClasses (laws : RegularityLaws s) (f : Y → X) (hf : Continuous f)
    (preserves : ∀ {g V}, IsOpen V → r g V → s (fun x => g (f x)) (f ⁻¹' V)) :
    pullbackClassesLaw r s f hf := by
  have hp (T : Presentation r) : HasRegularTransitions s (pull T.val f hf) :=
    fun i j => preserves ((T.val.isOpen_baseSet i).inter (T.val.isOpen_baseSet j))
      (T.property i j)
  let pullRep (T : Presentation r) : Presentation s :=
    ⟨reindex (pull T.val f hf), fun i j =>
      hp T (anchor (pull T.val f hf) i) (anchor (pull T.val f hf) j)⟩
  refine ⟨Quot.lift (fun T => Quot.mk _ (pullRep T)) ?_, fun T => ⟨(pullRep T).property, rfl⟩⟩
  intro T U h
  obtain ⟨g, hg⟩ := h
  let E := Specs.Geo0702.Spin.LineBundles.matrix T.val U.val g
  apply Quot.sound
  refine transIso laws (symmIso laws (reindex_iso laws (hp T)))
    (transIso laws ?_ (reindex_iso laws (hp U)))
  refine fromMatrix laws (fun i j y => E i j (f y))
    (fun i j => preserves ((U.val.isOpen_baseSet i).inter (T.val.isOpen_baseSet j)) (hg i j)) ?_
  intro i k j l y hi hk hj hl
  exact matrix_change T.val U.val g i k j l (f y) hi hk hj hl

end PullbackClasses

theorem topologicalPullbackClasses : topologicalPullbackClassesType.{u} := by
  intro X Y _ _ K _ f hf
  exact pullbackOnClasses continuousLaws f hf (fun _ h => h.comp hf.continuousOn (fun _ hx => hx))

open private smooth_comp smooth_restrict smooth_of_restrictions from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
open _root_.SmoothManifolds (exists_openSubset_smoothManifold differential_product exists_productCoordinates)

private theorem pullbackRegularity [NormedAlgebra ℝ K] {n m a b d}
    {S : SmoothManifold n a X} {R : SmoothManifold m b Y}
    {L : SmoothManifold d .euclidean (ULift.{u} (UnitScalars K))}
    (hX : ScalarTest S L) (hY : ScalarTest R L)
    {f : Y → X} (hf : Continuous f) (hs : IsSmoothMap R S f)
    {g : X → UnitScalars K} {V : Set X} (hV : IsOpen V)
    (hg : SmoothRegularity S g V) :
    SmoothRegularity R (fun x => g (f x)) (f ⁻¹' V) := by
  have hW := hV.preimage hf
  have hF := smooth_restrict hW hV f hs (fun _ hx => hx)
  have hG : IsSmoothMap (openManifold S V hV) L (fun x : V => ULift.up (g x.val)) :=
    (hX V hV _).mp ⟨_, hg, fun _ => rfl⟩
  obtain ⟨q, hq, he⟩ := (hY _ hW _).mpr (smooth_comp hF hG)
  exact scalar_congr hW hq (fun x hx => he ⟨x, hx⟩)

theorem smoothPullbackClasses : smoothPullbackClassesType.{u} := by
  intro X Y _ _ K _ _ n m a b d S R L hX hY f hf hs
  exact pullbackOnClasses (smoothLaws R) f hf (pullbackRegularity hX hY hf hs)

section FrameLieGroups

variable [NormedAlgebra ℝ K] {d : ℕ}
  (L : SmoothManifold d .euclidean (ULift.{u} (UnitScalars K)))

private abbrev AllScalarTests :=
  ∀ {Y : Type u} [TopologicalSpace Y] {n : ℕ} {a : ModelKind} (S : SmoothManifold n a Y),
    ScalarTest S L

private theorem regular_iff_smooth (test : AllScalarTests L)
    {Y : Type u} [TopologicalSpace Y] {n a} (S : SmoothManifold n a Y)
    (g : Y → UnitScalars K) :
    SmoothRegularity S g univ ↔ IsSmoothMap S L (fun x => ULift.up (g x)) := by
  constructor
  · intro h
    apply smooth_of_restrictions (fun _ : Y => univ) (fun _ => isOpen_univ)
      (fun y => ⟨y, mem_univ y⟩)
    intro _
    exact (test S univ isOpen_univ _).mp ⟨_, h, fun _ => rfl⟩
  · intro h
    have hin : IsSmoothMap (openManifold S univ isOpen_univ) S Subtype.val :=
      (exists_openSubset_smoothManifold S univ isOpen_univ).choose_spec.2.2
    obtain ⟨q, hq, hEq⟩ := (test S univ isOpen_univ _).mpr (smooth_comp hin h)
    exact scalar_congr isOpen_univ hq (fun x hx => hEq ⟨x, hx⟩)

private theorem lieGroupOfScalarTest (test : AllScalarTests L) : Nonempty (LieGroupStructure L) := by
  let Z := principalProduct L L
    (c := .euclidean) (exists_productCoordinates (Or.inl rfl)).some
  have hproj := differential_product L L Z.coordinates Z.manifold Z.atlas_eq
  have hfst : SmoothRegularity Z.manifold (fun z => z.1.down) univ :=
    (regular_iff_smooth L test Z.manifold _).mpr hproj.1
  have hsnd : SmoothRegularity Z.manifold (fun z => z.2.down) univ :=
    (regular_iff_smooth L test Z.manifold _).mpr hproj.2.1
  have hid : SmoothRegularity L ULift.down univ :=
    (regular_iff_smooth L test L _).mpr (_root_.SmoothManifolds.manifoldContDiff_id _ _
      L.smoothStructure.property.1)
  exact ⟨⟨Z.coordinates, Z.manifold, Z.atlas_eq,
    (regular_iff_smooth L test Z.manifold _).mp ((smoothLaws Z.manifold).mul hfst hsnd),
    (regular_iff_smooth L test L _).mp ((smoothLaws L).inv hid)⟩⟩

end FrameLieGroups

theorem standardFrameLieGroups : standardFrameLieGroupsType.{u} := by
  obtain ⟨S⟩ := Geo0702.Spin.Lines.signFrameManifold.{u}
  obtain ⟨L, _, hL⟩ := Geo0702.Spin.Lines.circleFrameManifold.{u}
  exact ⟨⟨S, lieGroupOfScalarTest S (fun R V hV f =>
    Geo0702.Spin.Lines.signOverlapSmooth R S V hV f)⟩,
    ⟨L, hL, lieGroupOfScalarTest L (fun R V hV f =>
      Geo0702.Spin.Lines.circleOverlapSmooth R L hL V hV f)⟩⟩

private theorem quotientEquivOfRelation {I : Type v} {J : Type w}
    (s : I → I → Prop) (t : J → J → Prop) (R : I → J → Prop)
    (hI : ∀ i, ∃ j, R i j) (hJ : ∀ j, ∃ i, R i j)
    (hReflI : ∀ i, s i i) (hReflJ : ∀ j, t j j)
    (compat : ∀ {i i' j j'}, R i j → R i' j' → (s i i' ↔ t j j')) :
    ∃ e : Quot s ≃ Quot t, ∀ i j, R i j → e (Quot.mk s i) = Quot.mk t j := by
  let f (i : I) := (hI i).choose
  let g (j : J) := (hJ j).choose
  have hf (i : I) : R i (f i) := (hI i).choose_spec
  have hg (j : J) : R (g j) j := (hJ j).choose_spec
  refine ⟨
    { toFun := Quot.lift (fun i => Quot.mk t (f i))
        (fun i i' h => Quot.sound ((compat (hf i) (hf i')).mp h))
      invFun := Quot.lift (fun j => Quot.mk s (g j))
        (fun j j' h => Quot.sound ((compat (hg j) (hg j')).mpr h))
      left_inv := ?_
      right_inv := ?_ }, ?_⟩
  · intro i
    induction i using Quot.ind with
    | _ i => exact Quot.sound ((compat (hg (f i)) (hf i)).mpr (hReflJ _))
  · intro j
    induction j using Quot.ind with
    | _ j => exact Quot.sound ((compat (hf (g j)) (hg j)).mp (hReflI _))
  · intro i j hij
    exact Quot.sound ((compat (hf i) hij).mp (hReflI _))

theorem topologicalEquivalence : topologicalEquivalenceType.{u} := by
  intro X _ K _
  obtain ⟨frames, associated, compat⟩ := topologicalCorrespondence (X := X) (K := K)
  apply quotientEquivOfRelation _ _
    (fun (T : Presentation ContinuousRegularity) (B : PrincipalObject (ULift.{u} (UnitScalars K)) X) =>
      @Presents X _ K _ B.total B.topology T.val B.bundle)
  · intro T
    obtain ⟨P, t, B, hB⟩ := frames T
    exact ⟨⟨P, t, B⟩, hB⟩
  · intro B
    letI := B.topology
    exact associated B.bundle
  · intro T
    exact sameCharts continuousLaws id (fun _ => Subset.rfl) (fun _ _ _ _ _ => rfl) T.property
  · intro B
    letI := B.topology
    exact ⟨⟨Homeomorph.refl _, fun _ => rfl, fun _ _ => rfl⟩⟩
  · intro T U B D hT hU
    letI := B.topology
    letI := D.topology
    exact compat hT hU

theorem smoothEquivalence : smoothEquivalenceType.{u} := by
  intro X _ K _ _ n a d S L H test
  obtain ⟨frames, associated, compat⟩ := smoothCorrespondence S L H test
  apply quotientEquivOfRelation _ _
    (fun (T : Presentation (SmoothRegularity (K := K) S)) (B : SmoothPrincipalObject S L H) =>
      letI := B.topology
      Presents T.val B.bundle.toPrincipalBundle)
  · intro T
    obtain ⟨P, t, B, hB⟩ := frames T
    exact ⟨⟨P, t, B⟩, hB⟩
  · intro B
    letI := B.topology
    exact associated B.bundle
  · intro T
    exact sameCharts (smoothLaws S) id (fun _ => Subset.rfl) (fun _ _ _ _ _ => rfl) T.property
  · intro B
    letI := B.topology
    have hid : IsSmoothMap B.bundle.totalManifold B.bundle.totalManifold id :=
      _root_.SmoothManifolds.manifoldContDiff_id _ _ B.bundle.totalManifold.smoothStructure.property.1
    exact ⟨⟨⟨Homeomorph.refl _, fun _ => rfl, fun _ _ => rfl⟩, hid, hid⟩⟩
  · intro T U B D hT hU
    letI := B.topology
    letI := D.topology
    exact compat hT hU


theorem forgetSquare : forgetSquareType.{u} := by
  intro X _ K _ _ n a d S L H test
  obtain ⟨eT, eT_rep⟩ := topologicalEquivalence (X := X) (K := K)
  obtain ⟨eS, eS_rep⟩ := smoothEquivalence S L H test
  obtain ⟨F, F_rep⟩ := forget (K := K) S
  refine ⟨eT, eS, F, eT_rep, eS_rep, F_rep, ?_⟩
  intro q
  induction q using Quot.ind with
  | _ T =>
    obtain ⟨P, t, B, hB⟩ := smoothFrames H test T
    let D : SmoothPrincipalObject S L H := ⟨P, t, B⟩
    obtain ⟨hT, he⟩ := F_rep T
    rw [eS_rep T D hB, he, eT_rep ⟨T.val, hT⟩ D.forget hB]
    rfl


section UpstreamComparison

open Bundle
open private inducedG induced_transition from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
open private LocalCoordinates LocalCoordinates.mk LocalCoordinates.point LocalCoordinates.point_proj
  LocalCoordinates.coord LocalCoordinates.coord_point LocalCoordinates.compare
  LocalCoordinates.compareFun LocalCoordinates.compareFun_eq bundleCoordinates bundleCoord_eq
  bundlePoint_eq from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.AssociatedBundle

private theorem realizes_of_transitions {I P : Type u} [TopologicalSpace P]
    {B : PrincipalBundle (ULift.{u} (UnitScalars K)) X P}
    {T : UnitTransitions (UnitScalars K) X I} (A : Charts (unitCover T) B)
    (h : ∀ i j x (hi : x ∈ (A.chart i).baseSet) (hj : x ∈ (A.chart j).baseSet),
      (A.chart i).transition (A.chart j) ⟨x, hi, hj⟩ = ULift.up (T.g i j x)) :
    A.Realizes (unitCocycle T) := by
  intro i j x hi hj v
  exact (induced_transition A i j x hi hj v).trans (congrArg (· * v) (h i j x
    ((A.baseSet_eq i).symm ▸ hi) ((A.baseSet_eq j).symm ▸ hj)))

theorem unitFrameComparison : unitFrameComparisonType.{u} := by
  intro X _ I K _ T B h
  obtain ⟨_, _, c, hc, hb, _, ht⟩ := h
  let A : Charts (unitCover T) B :=
    ⟨c, fun i => hc ▸ mem_range_self i, hb⟩
  exact (presents_iff _ _).mpr ⟨reindexCharts A, reindexRealizes (realizes_of_transitions A ht)⟩

private def scalarQuotientCoordinates {P : Type u} [TopologicalSpace P]
    (B : PrincipalBundle (ULift.{u} (UnitScalars K)) X P) :
    LocalCoordinates (V := ULift.{u} K)
      (fun i : ↥B.charts => i.val.baseSet) (associatedProj B (scalarRepresentation K).rep) := by
  refine LocalCoordinates.mk (continuous_associatedProj B _) (fun i =>
    associatedChart B (scalarRepresentation K) i.val) ?_
  intro i x
  let e := associatedChart B (scalarRepresentation K) i.val
  have h := congrArg Subtype.val (e.symm_apply_apply x)
  change associatedMk B (scalarRepresentation K).rep (i.val.section (e x).1) (e x).2 = x.val at h
  rw [← h]
  exact (i.val.section_proj _).symm

private theorem scalarQuotientTransition {P : Type u} [TopologicalSpace P]
    (B : PrincipalBundle (ULift.{u} (UnitScalars K)) X P)
    (i j : ↥B.charts) (x : X) (hi : x ∈ i.val.baseSet) (hj : x ∈ j.val.baseSet)
    (v : ULift.{u} K) (hm : associatedProj B (scalarRepresentation K).rep
      (LocalCoordinates.point (scalarQuotientCoordinates B) i ⟨x, hi⟩ v) ∈ j.val.baseSet) :
    LocalCoordinates.coord (scalarQuotientCoordinates B) j (LocalCoordinates.point (scalarQuotientCoordinates B) i ⟨x, hi⟩ v) hm =
      (scalarRepresentation K).rep (j.val.transition i.val ⟨x, hj, hi⟩) v := by
  let A := scalarQuotientCoordinates B
  let w := (scalarRepresentation K).rep (j.val.transition i.val ⟨x, hj, hi⟩) v
  have h : LocalCoordinates.point A i ⟨x, hi⟩ v = LocalCoordinates.point A j ⟨x, hj⟩ w := by
    change associatedMk B _ (i.val.section ⟨x, hi⟩) v =
      associatedMk B _ (j.val.section ⟨x, hj⟩) w
    have he := Geo0702.sectionTransition B j.val i.val ⟨x, hj, hi⟩
    rw [he]
    exact Geo0702.associatedRelation B (scalarRepresentation K).rep (j.val.section ⟨x, hj⟩) _ v
  have hw : associatedProj B (scalarRepresentation K).rep (LocalCoordinates.point A j ⟨x, hj⟩ w) ∈ j.val.baseSet :=
    (LocalCoordinates.point_proj A j ⟨x, hj⟩ w).symm ▸ hj
  have heq :
      (⟨LocalCoordinates.point A i ⟨x, hi⟩ v, hm⟩ : associatedProj B (scalarRepresentation K).rep ⁻¹' j.val.baseSet) =
        ⟨LocalCoordinates.point A j ⟨x, hj⟩ w, hw⟩ := Subtype.ext h
  exact (congrArg (fun z => LocalCoordinates.coord A j z.val z.property) heq).trans (LocalCoordinates.coord_point A j _ _ _)

theorem associatedLineComparison : associatedLineComparisonType.{u} := by
  intro X P _ _ K _ B T h
  let A : Charts (unitCover T) B := ⟨fun i => i.val, fun i => i.property,
    fun i => (congrFun h.1 i).symm⟩
  have hp : (reindexCharts A).Realizes (unitCocycle (reindex T)) :=
    reindexRealizes (realizes_of_transitions A (fun i j x hi hj => (h.2 i j x hi hj).symm))
  refine ⟨(presents_iff _ _).mpr ⟨reindexCharts A, hp⟩, ?_⟩
  letI : ∀ x, Zero ((lineCore T).Fiber x) := fun _ => inferInstanceAs (Zero K)
  let e := (lineCore T).localTriv
  have hdom (i : ↥B.charts) : i.val.baseSet ⊆ (e i).baseSet :=
    fun x hx => by
      change x ∈ T.baseSet i
      have hb : T.baseSet i = i.val.baseSet := congrFun h.1 i
      exact hb.symm ▸ hx
  let E := bundleCoordinates e hdom (lineCore T).continuous_proj
    (Homeomorph.ulift : ULift.{u} K ≃ₜ K)
  let F := scalarQuotientCoordinates B
  have cover (x : X) : ∃ i : ↥B.charts, x ∈ i.val.baseSet := by
    obtain ⟨c, hc, hx⟩ := B.covers x
    exact ⟨⟨c, hc⟩, hx⟩
  have hEF : ∀ (i j : ↥B.charts) x (hi : x ∈ i.val.baseSet) (hj : x ∈ j.val.baseSet) v,
      LocalCoordinates.coord E j (LocalCoordinates.point E i ⟨x, hi⟩ v) ((LocalCoordinates.point_proj E i ⟨x, hi⟩ v).symm ▸ hj) =
        LocalCoordinates.coord F j (LocalCoordinates.point F i ⟨x, hi⟩ v) ((LocalCoordinates.point_proj F i ⟨x, hi⟩ v).symm ▸ hj) := by
    intro i j x hi hj v
    rw [bundleCoord_eq, scalarQuotientTransition B i j x hi hj v]
    change ULift.up ((e j) (LocalCoordinates.point E i ⟨x, hi⟩ v)).2 = _
    rw [bundlePoint_eq e hdom (lineCore T).continuous_proj Homeomorph.ulift i ⟨x, hi⟩ v]
    let Z := lineVectorCore T
    have hx : x ∈ Z.baseSet i ∩ Z.baseSet (Z.indexAt x) ∩ Z.baseSet j :=
      ⟨⟨hdom i hi, Z.mem_baseSet_at x⟩, hdom j hj⟩
    change ULift.up ((Z.localTriv j) ⟨x, (Z.localTriv i).symm x v.down⟩).2 =
      (scalarRepresentation K).rep (j.val.transition i.val ⟨x, hj, hi⟩) v
    rw [Z.localTriv_apply]
    change ULift.up (Z.coordChange (Z.indexAt x) j x ((Z.localTriv i).symm x v.down)) = _
    rw [Z.localTriv_symm_apply i (hdom i hi), Z.coordChange_comp i (Z.indexAt x) j x hx,
      ← h.2 j i x hj hi]
    rfl
  let L := LocalCoordinates.compare E F (fun i => i.val.isOpen_baseSet) cover hEF
  have hL := LocalCoordinates.compareFun_eq E F hEF cover
  refine ⟨L, ?_, ?_⟩
  · intro p
    obtain ⟨i, hi⟩ := cover p.proj
    change associatedProj B (scalarRepresentation K).rep (LocalCoordinates.compareFun E F cover p) = p.proj
    rw [hL i p hi]
    exact LocalCoordinates.point_proj F i _ _
  · intro i x hi v
    change LocalCoordinates.compareFun E F cover ⟨x, (e i).symm x v⟩ = _
    have he : LocalCoordinates.point E i ⟨x, hi⟩ (ULift.up v) = ⟨x, (e i).symm x v⟩ :=
      bundlePoint_eq e hdom (lineCore T).continuous_proj Homeomorph.ulift i ⟨x, hi⟩ (ULift.up v)
    rw [← he]
    have hm : (LocalCoordinates.point E i ⟨x, hi⟩ (ULift.up v)).proj ∈ i.val.baseSet :=
      (LocalCoordinates.point_proj E i ⟨x, hi⟩ (ULift.up v)).symm ▸ hi
    rw [hL i _ hm, LocalCoordinates.coord_point E]
    have hx : (⟨(LocalCoordinates.point E i ⟨x, hi⟩ (ULift.up v)).proj, hm⟩ : i.val.baseSet) = ⟨x, hi⟩ :=
      Subtype.ext (LocalCoordinates.point_proj E i ⟨x, hi⟩ (ULift.up v))
    rw [hx]
    rfl

end UpstreamComparison

end Geo0702.Spin.LineBundles
