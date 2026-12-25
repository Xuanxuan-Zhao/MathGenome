import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D01_05
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D01_A05
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_TransverseSlice
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RemoveComponents
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ChartSmooth
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_DoubleHeight
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_LabeledUnion
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.TransversePreimage
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D01_A05
namespace JointGeometry.AlgebraicModel

open Set Filter MvPolynomial
open scoped Topology ContDiff
open _root_.Specs.JointGeometry.RealAffine
open _root_.Specs.JointGeometry.TransverseSlice
open _root_.Specs.JointGeometry.NormalData (heightSlice IsProductAlong)
open _root_.Specs.JointGeometry.AlgebraicBranch (Ambient pairPoint)
open _root_.Specs.JointGeometry.GEO13_Tube (UniformTube)
open _root_.Specs.JointGeometry
open JointGeometry.Smooth
open JointGeometry.RealAffine (mem_vanishingIdeal localRingChange)
open _root_.SmoothManifolds.EmbeddedData (euclideanChart)

private theorem exists_bordant_algebraic_end
    (hrep : JointGeometry.Bordism.Specs.Expected.algebraicRepresentative)
    {d : ℕ} {k : _root_.SmoothManifolds.ModelKind} {M : Type} [TopologicalSpace M]
    (S : Manifold d k M) (hS : IsClosedManifold S) :
    ∃ (n : ℕ) (X : Set (Point n)),
      IsCompact X ∧ isAlgebraic X ∧ isNonsingular X ∧
      JointGeometry.Nash.IsEmbeddedAnalyticManifoldOfDim (LabeledUnion.euclidean X) d ∧
      ∃ T : Manifold d .euclidean (LabeledUnion.euclidean X),
        ChartSmooth.IsGraphSmooth T ∧
        Bordism.HasBordism d (Bordism.onePiece S) (Bordism.onePiece T) := by
  obtain ⟨n, X, hXc, hXa, hXn, hXd, T, hT, hgraph, hclass⟩ :=
    hrep d (Bordism.closedClass S hS)
  exact ⟨n, X, hXc, hXa, hXn, hXd, T, hgraph, (Bordism.closedClass_eq_iff hS hT).mp hclass.symm⟩

open private localPolynomial exists_localRestrictionEquiv exists_singleEquation exists_multiplier
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RemoveComponents

/-- A relatively clopen algebraic part can be removed while retaining the
local dimensions of all remaining points. -/
private theorem remove_preserves_local_dimension {n : ℕ} {Y P : Set (Point n)}
    (hYa : isAlgebraic Y) (hYn : isNonsingular Y)
    (hPY : P ⊆ Y) (hPa : isAlgebraic P)
    (hPc : IsClopen (Subtype.val ⁻¹' P : Set Y)) :
    isAlgebraic (Y \ P) ∧ isNonsingular (Y \ P) ∧
    ∀ x : ↥(Y \ P), localDimension (evalPoint x) =
      localDimension (evalPoint (⟨x.val, x.property.1⟩ : Y)) := by
  let R := Y \ P
  have hRo : IsOpen (Subtype.val ⁻¹' R : Set Y) := by
    have heq : (Subtype.val ⁻¹' R : Set Y) = (Subtype.val ⁻¹' P)ᶜ := by
      ext x
      simp [R]
    rw [heq]
    exact hPc.1.isOpen_compl
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨p, hp⟩ := exists_singleEquation hPa
    obtain ⟨E, hE⟩ := hYa
    let Q : Set (Poly n) := {q | q * p ∈ vanishingIdeal Y}
    refine ⟨E ∪ Q, ?_⟩
    ext z
    change (z ∈ Y ∧ z ∉ P) ↔ ∀ q ∈ E ∪ Q, eval z q = 0
    constructor
    · rintro ⟨hz, hzP⟩ q (hq | hq)
      · exact (hE ▸ hz : z ∈ zeroLocus E) q hq
      · have hqp := mem_vanishingIdeal.mp hq z hz
        rw [map_mul] at hqp
        exact (mul_eq_zero.mp hqp).resolve_right (fun h => hzP ((hp z).mpr h))
    · intro hz
      have hzY : z ∈ Y := hE.symm ▸ (show z ∈ zeroLocus E from fun q hq =>
        hz q (Or.inl hq))
      refine ⟨hzY, fun hzP => ?_⟩
      let x : Y := ⟨z, hzY⟩
      let y : P := ⟨z, hzP⟩
      obtain ⟨f, hf⟩ := exists_localRestrictionEquiv ⟨E, hE⟩ hPY hPc.2 y (hYn ⟨z, hPY hzP⟩)
      have hpP : p ∈ vanishingIdeal P := mem_vanishingIdeal.mpr fun z hz => (hp z).mp hz
      have hpy : localPolynomial y p = 0 := by
        simp [localPolynomial, Ideal.Quotient.eq_zero_iff_mem.mpr hpP]
      have hpx : localPolynomial x p = 0 := f.injective (by rw [hf, hpy, map_zero])
      obtain ⟨q, hq, hqp⟩ := exists_multiplier x hpx
      exact hq (hz q (Or.inr hqp))
  all_goals
    intro x
    let y : Y := ⟨x.val, x.property.1⟩
    obtain ⟨f, _⟩ := exists_localRestrictionEquiv hYa sdiff_subset hRo x (hYn y)
  · exact (localRingChange y x f).2.mp (hYn y)
  · exact (localRingChange y x f).1.symm

/-- Ambient smooth extensions along a set, as germs in the subspace topology. -/
private def HasSmoothExtensions {n m : ℕ} {X : Set (Point n)} {Y : Set (Point m)}
    (f : X → Y) : Prop :=
  ∀ x, ∃ F : Point n → Point m, ContDiffAt ℝ ∞ F x.val ∧
    ∀ᶠ x' in 𝓝 x, F x'.val = (f x').val

private def diffSubtypeHomeomorph {X : Type*} [TopologicalSpace X] (A B : Set X) :
    ↥(A \ B) ≃ₜ {x : A // x.val ∉ B} where
  toFun x := ⟨⟨x.val, x.property.1⟩, x.property.2⟩
  invFun x := ⟨x.val.val, ⟨x.val.property, x.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

private theorem restrict_slice {n m : ℕ} {A L : Set (Point n)} {Y P : Set (Point m)}
    (e : A ≃ₜ Y) (hP : ∀ x : A, (e x).val ∈ P ↔ x.val ∈ L)
    (hf : HasSmoothExtensions e) (hg : HasSmoothExtensions e.symm) :
    ∃ E : ↥(A \ L) ≃ₜ ↥(Y \ P), HasSmoothExtensions E ∧ HasSmoothExtensions E.symm := by
  let i := diffSubtypeHomeomorph A L
  let j := diffSubtypeHomeomorph Y P
  let E := i.trans ((e.subtype fun x => not_congr (hP x).symm).trans j.symm)
  refine ⟨E, ?_, ?_⟩
  · intro x
    obtain ⟨F, hF, heq⟩ := hf (i x).val
    refine ⟨F, hF, ?_⟩
    exact (continuous_subtype_val.comp i.continuous).continuousAt.eventually heq
  · intro y
    obtain ⟨F, hF, heq⟩ := hg (j y).val
    refine ⟨F, hF, ?_⟩
    exact (continuous_subtype_val.comp j.continuous).continuousAt.eventually heq

private theorem model_of_embedded_double {d n : ℕ} {S : Set (Point (n + 1))}
    (M : Manifold (d + 1) .euclidean S)
    (T : Manifold (n + 1) .euclidean (Point (n + 1)))
    (L : Set (Point n)) (hS : IsCompact S)
    (hT : euclideanChart (n + 1) ∈ T.smoothStructure.val)
    (hEmb : IsSmoothEmbedding M T Subtype.val) (hdn : d < n)
    (hLc : IsCompact L) (hLa : isAlgebraic L) (hLn : isNonsingular L)
    (hLS : heightSlice L ⊆ S) (hprod : IsProductAlong S L)
    {a : ℝ} (ha : 0 < a) (hcoll : collarBlock S a ⊆ S)
    (ho : IsOpen {x : S | Fin.init x.val ∈ boundaryBase S ∧ |height x.val| < a}) :
    ∃ (R : Set (Ambient (n + 1))), IsCompact R ∧ isAlgebraic R ∧ isNonsingular R ∧
      (∀ x : R, localDimension (evalPoint x) = (d : WithBot ℕ∞)) ∧
      ∃ E : ↥(boundaryBase S \ L) ≃ₜ R, HasSmoothExtensions E ∧ HasSmoothExtensions E.symm := by
  classical
  obtain ⟨U⟩ := JointGeometry.Tube.uniformTube M hS T hT hEmb
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (vanishingIdeal L)
  let e := s.equivFin.symm
  let p := fun i => (e i).val
  have hp : Ideal.span (range p) = vanishingIdeal L := by
    rw [← hs]
    congr 1
    exact (e.surjective.range_comp Subtype.val).trans Subtype.range_coe_subtype
  have hr : 0 < U.radius / 2 := half_pos U.positive
  have hrU : U.radius / 2 < U.radius := half_lt_self U.positive
  obtain ⟨η, δ, F, hη, hδ, hF, w, A, hw, hwn, hg, hbranch, hSc, hSZ, hcl, hfix,
    hPS, hPc, hPa, hPn, q, b, Y, hq, hb, hpos, hclose, hpull, hY, hPY, hPcl,
    hYc, hYa, hYn, hYd, hgeometry⟩ :=
    JointGeometry.TransverseSlice.transverseSlice M T U L p hS hT hEmb hdn
      hLc hLa hLn hp hLS hprod a ha hcoll ho (U.radius / 2) hr hrU 1 zero_lt_one
  let P := (fun x => pairPoint x (F.Q x)) '' heightSlice L
  obtain ⟨hRa, hRn, hRd⟩ := remove_preserves_local_dimension hYa hYn hPY hPa hPcl
  obtain ⟨ρ, hρ, hzero, hderiv, hρP, hzeros, e, he, heP, hρsmooth, hf, hg⟩ := hgeometry
  refine ⟨Y \ P, ?_, hRa, hRn, fun x => (hRd x).trans (hYd ⟨x.val, x.property.1⟩),
    restrict_slice e heP hf hg⟩
  let : CompactSpace Y := isCompact_iff_compactSpace.mp hYc
  have hcompact : IsCompact ((Subtype.val ⁻¹' P : Set Y)ᶜ) :=
    hPcl.2.isClosed_compl.isCompact
  have heq : Subtype.val '' ((Subtype.val ⁻¹' P : Set Y)ᶜ) = Y \ P := by
    ext y
    simp only [mem_image, mem_compl_iff, mem_preimage, Subtype.exists, Set.mem_sdiff]
    exact ⟨fun ⟨_, hy, hn, he⟩ => he ▸ ⟨hy, hn⟩, fun ⟨hy, hn⟩ => ⟨y, hy, hn, rfl⟩⟩
  rw [← heq]
  exact hcompact.image continuous_subtype_val

open SmoothManifolds (manifoldContDiffAt_iff_oneChart)
open SmoothManifolds.ModelData (ModelChart ModelSpace)
open SmoothManifolds.AtlasData SmoothManifolds.MapData
open Specs.JointGeometry.RealAffine

private def modelPoint {d : ℕ} (u : Point d) : ModelSpace d .euclidean :=
  ⟨u, Set.mem_univ _⟩

private theorem continuous_modelPoint {d : ℕ} : Continuous (@modelPoint d) :=
  continuous_id.subtype_mk _

/-- Pointwise smooth extensions in Euclidean source charts give an actual
smooth coordinate representative on the open overlap of the charts. -/
private theorem chartSmooth_of_pointwise_coordinate_extensions
    {d e : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (c : ModelChart d .euclidean M) (b : ModelChart e .euclidean N)
    (f : M → N) (hf : Continuous f)
    (h : ∀ x : M, x ∈ c.source → f x ∈ b.source →
      ∃ F : Point d → Point e, ContDiffAt ℝ ∞ F (c x).val ∧
        (fun y => F (c y).val) =ᶠ[𝓝 x] (fun y => (b (f y)).val)) :
    ∀ x ∈ c.source, f x ∈ b.source → ChartContDiffAt ⊤ c b f x := by
  intro x hx hbx
  let V : Set M := c.source ∩ f ⁻¹' b.source
  have hV : IsOpen V := c.open_source.inter (b.open_source.preimage hf)
  let U : Set (Point d) := modelPoint ⁻¹' (c.target ∩ c.symm ⁻¹' V)
  have hU : IsOpen U := (c.symm.continuousOn.isOpen_inter_preimage c.open_target hV).preimage
    continuous_modelPoint
  let G : Point d → Point e := fun u => (b (f (c.symm (modelPoint u)))).val
  refine ⟨U, hU, ⟨c.map_source hx, by simpa [V, modelPoint, c.left_inv hx] using And.intro hx hbx⟩,
    G, ?_, ?_⟩
  · intro u hu
    have hut : modelPoint u ∈ c.target := hu.1
    let y := c.symm (modelPoint u)
    have hy : y ∈ V := hu.2
    obtain ⟨F, hF, heq⟩ := h y hy.1 hy.2
    have he : c y = modelPoint u := c.right_inv hut
    rw [he] at hF
    have hback : ContinuousAt (fun w : Point d => c.symm (modelPoint w)) u :=
      (c.symm.continuousOn.continuousAt (c.open_target.mem_nhds hut)).comp
        continuous_modelPoint.continuousAt
    apply ContDiffAt.contDiffWithinAt
      (f := G) (ContDiffAt.congr_of_eventuallyEq (show ContDiffAt ℝ ∞ F u from hF) ?_)
    filter_upwards [hback.eventually heq,
      continuous_modelPoint.continuousAt.preimage_mem_nhds (c.open_target.mem_nhds hut)]
      with w hw hwt
    change F (c (c.symm (modelPoint w))).val = G w at hw
    rw [c.right_inv hwt] at hw
    exact hw.symm
  · filter_upwards [c.open_source.mem_nhds hx] with y hy
    exact congrArg (fun z => (b (f z)).val) (c.left_inv hy)

open JointGeometry.Nash (Euclidean coordinates AnalyticGraphChart IsEmbeddedAnalyticManifoldOfDim)
open Specs.JointGeometry.ChartSmooth
open private paramExtension paramExtension_at paramExtension_analytic paramExtension_eventually
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ChartSmooth
open private project from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D01_01

private theorem graphs_of_pure_regular {n d : ℕ} {X : Set (Point n)}
    (hXa : isAlgebraic X) (hXn : isNonsingular X)
    (hd : ∀ x : X, localDimension (evalPoint x) = (d : WithBot ℕ∞)) :
    IsEmbeddedAnalyticManifoldOfDim (Specs.JointGeometry.LabeledUnion.euclidean X) d := by
  intro z
  let x : X := ⟨coordinates n z.val, z.property⟩
  obtain ⟨e, k, he, c, hc⟩ := JointGeometry.RealAffine.regularGraphChart x hXa (hXn x)
  have hed : e = d := by exact_mod_cast he.symm.trans (hd x)
  subst e
  exact ⟨k, c, by simpa [x] using hc⟩

private def initMap {n : ℕ} : Point (n + 1) →L[ℝ] Point n :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.castSucc

/-- A product presentation on an open neighborhood of the seam gives the
closed collar and relatively open strip needed for slicing. -/
private theorem slice_collar_of_product {n : ℕ} {S V : Set (Point (n + 1))} {ε : ℝ}
    (he : 0 < ε) (hV : IsOpen (Subtype.val ⁻¹' V : Set S))
    (h : ∀ z : Point (n + 1), |height z| < ε →
      (z ∈ S ∩ V ↔ Fin.init z ∈ boundaryBase S)) :
    collarBlock S (ε / 2) ⊆ S ∧
      IsOpen {x : S | Fin.init x.val ∈ boundaryBase S ∧ |height x.val| < ε / 2} := by
  have hh : ε / 2 < ε := half_lt_self he
  constructor
  · rintro z ⟨hb, ht⟩
    have hlt : |height z| < ε := (abs_le.mpr ht).trans_lt hh
    exact ((h z hlt).mpr hb).1
  · have heq : {x : S | Fin.init x.val ∈ boundaryBase S ∧ |height x.val| < ε / 2} =
        (Subtype.val ⁻¹' V : Set S) ∩ {x : S | |height x.val| < ε / 2} := by
      ext x
      change (_ ∧ _) ↔ (_ ∧ _)
      exact and_congr_left fun hx => by
        rw [← h x.val (hx.trans hh)]
        exact and_iff_right x.property
    rw [heq]
    exact hV.inter (isOpen_lt (height.continuous.comp continuous_subtype_val).abs continuous_const)

/-- A relatively open part of the seam has a full ambient cylindrical germ
whenever the seam has a signed product neighborhood. -/
private theorem product_along_open_end {n : ℕ} {S V : Set (Point (n + 1))}
    {L : Set (Point n)} {ε : ℝ}
    (he : 0 < ε) (hL : L ⊆ boundaryBase S)
    (hV : IsOpen (Subtype.val ⁻¹' V : Set S))
    (hOpen : IsOpen (Subtype.val ⁻¹' L : Set (boundaryBase S)))
    (h : ∀ z : Point (n + 1), |height z| < ε →
      (z ∈ S ∩ V ↔ Fin.init z ∈ boundaryBase S)) :
    IsProductAlong S L := by
  obtain ⟨W, hW, hWV⟩ := isOpen_induced_iff.mp hV
  obtain ⟨O, hO, hOL⟩ := isOpen_induced_iff.mp hOpen
  intro x
  let x₀ : Point (n + 1) := Fin.snoc x.val 0
  have hx₀ : x₀ ∈ S ∩ V := (h x₀ (by simpa [x₀, height] using he)).mpr
    (by simpa [x₀] using hL x.property)
  have hxW : x₀ ∈ W := by
    have hx : (⟨x₀, hx₀.1⟩ : S) ∈ Subtype.val ⁻¹' V := hx₀.2
    rw [← hWV] at hx
    exact hx
  have hxO : initMap x₀ ∈ O := by
    have hx : (⟨x.val, hL x.property⟩ : boundaryBase S) ∈ Subtype.val ⁻¹' L := x.property
    rw [← hOL] at hx
    change Fin.init x₀ ∈ O
    simpa [x₀] using hx
  have hstrip : ∀ᶠ z : Point (n + 1) in 𝓝 x₀, |height z| < ε :=
    (isOpen_lt height.continuous.abs continuous_const).mem_nhds (by simpa [x₀, height] using he)
  filter_upwards [hW.mem_nhds hxW, (hO.preimage initMap.continuous).mem_nhds hxO, hstrip]
    with z hzW hzO hzt
  constructor
  · intro hz
    have hzV : (⟨z, hz⟩ : S) ∈ Subtype.val ⁻¹' V := hWV ▸ hzW
    have hzB : Fin.init z ∈ boundaryBase S := (h z hzt).mp ⟨hz, hzV⟩
    have hzL : (⟨Fin.init z, hzB⟩ : boundaryBase S) ∈ Subtype.val ⁻¹' L := hOL ▸ hzO
    exact hzL
  · intro hz
    exact ((h z hzt).mpr (hL hz)).1

private theorem boundary_of_product {n : ℕ} {X B : Type*} [TopologicalSpace X]
    [TopologicalSpace B] {S : Set (Point (n + 1))} {C : Set X}
    (H : X ≃ₜ S) (J : B × Ioo (-1 : ℝ) 1 ≃ₜ C)
    (g : B → Point n) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hprod : ∀ b t, |t.val| < ε → (H (J (b, t)).val).val = Fin.snoc (g b) t.val)
    (hzero : ∀ x, height (H x).val = 0 → ∃ b t, x = (J (b, t)).val ∧ t.val = 0) :
    boundaryBase S = range g ∧
      ∀ z : Point (n + 1), |height z| < ε →
        (z ∈ S ∩ ((fun p : B × Ioo (-1 : ℝ) 1 => (H (J p).val).val) '' {p | |p.2.val| < ε}) ↔ Fin.init z ∈ boundaryBase S) := by
  let t₀ : Ioo (-1 : ℝ) 1 := ⟨0, by simp⟩
  have ht₀ : |t₀.val| < ε := by simpa [t₀] using hε
  have hbase : boundaryBase S = range g := by
    ext b
    constructor
    · intro hb
      let z : S := ⟨Fin.snoc b 0, hb⟩
      have hz : height (H (H.symm z)).val = 0 := by simp [z, height]
      obtain ⟨q, t, hqt, ht⟩ := hzero _ hz
      have htt : t = t₀ := Subtype.ext ht
      subst t
      have he := congrArg (fun x => (H x).val) hqt
      rw [H.apply_symm_apply, hprod _ _ ht₀] at he
      exact ⟨q, by simpa [z, t₀] using (congrArg Fin.init he).symm⟩
    · rintro ⟨q, rfl⟩
      change Fin.snoc (g q) 0 ∈ S
      rw [← hprod q t₀ ht₀]
      exact (H (J (q, t₀)).val).property
  refine ⟨hbase, fun z hz => ?_⟩
  rw [hbase]
  constructor
  · rintro ⟨_, ⟨q, t⟩, ht, rfl⟩
    refine ⟨q, ?_⟩
    change g q = Fin.init (H (J (q, t)).val).val
    rw [hprod q t ht, Fin.init_snoc]
  · rintro ⟨q, hq⟩
    let t : Ioo (-1 : ℝ) 1 := ⟨height z, abs_lt.mp (hz.trans_le hε₁)⟩
    have heq : (H (J (q, t)).val).val = z := by
      rw [hprod q t hz, hq]
      exact Fin.snoc_init_self z
    exact ⟨heq ▸ (H (J (q, t)).val).property, (q, t), hz, heq⟩

open JointGeometry.Smooth
open SmoothManifolds.CollarData (SmoothCollar timeZero)
open Specs.Geo06.CollarDouble

private abbrev signedCollarZero : Ioo (-1 : ℝ) 1 := ⟨0, by simp⟩

private theorem signedCollar_at_zero {d : ℕ} {W : Type} [TopologicalSpace W]
    {A : Manifold (d + 1) .halfSpace W} {c : SmoothCollar A} (j : SignedCollar c)
    (b : JointGeometry.Smooth.boundary A) :
    (j.toHomeomorph (b, signedCollarZero)).val = copy A true b.val := by
  have ht : signedTime true timeZero = signedCollarZero := Subtype.ext rfl
  rw [← ht, j.on_copy, c.zero_section]

/-- Convert the signed product embedding of a double into the embedded set
and horizontal seam required by the transverse slice construction. -/
private theorem embedded_double_collar {d n : ℕ} {W : Type} [TopologicalSpace W]
    {A : Manifold (d + 1) .halfSpace W} {c : SmoothCollar A} (j : SignedCollar c)
    (D : Manifold (d + 1) .euclidean (Double A)) (hD : IsClosedManifold D)
    (T : Manifold (n + 1) .euclidean (Point (n + 1)))
    (F : Double A → Point (n + 1)) (hF : IsSmoothEmbedding D T F)
    (g : JointGeometry.Smooth.boundary A → Point n)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1)
    (hprod : ∀ b t, |t.val| < ε → F (j.toHomeomorph (b,t)).val = Fin.snoc (g b) t.val)
    (hz : ∀ x, height (F x) = 0 ↔ x ∈ seam A) :
    let S := range F
    ∃ (M : Manifold (d + 1) .euclidean S)
      (B : JointGeometry.Smooth.boundary A ≃ₜ boundaryBase S),
      IsCompact S ∧ IsSmoothEmbedding M T Subtype.val ∧
      (∀ b, (B b).val = g b) ∧
      collarBlock S (ε / 2) ⊆ S ∧
      IsOpen {x : S | Fin.init x.val ∈ boundaryBase S ∧ |height x.val| < ε / 2} ∧
      ∀ L : Set (Point n), L ⊆ boundaryBase S →
        IsOpen (Subtype.val ⁻¹' L : Set (boundaryBase S)) →
        heightSlice L ⊆ S ∧ IsProductAlong S L := by
  dsimp only
  let S := range F
  obtain ⟨H, hH⟩ := hF.2.2.2
  let J := j.toHomeomorph
  have hprod' : ∀ b t, |t.val| < ε →
      (H (J (b,t)).val).val = Fin.snoc (g b) t.val := by
    intro b t ht
    rw [hH, hprod _ _ ht]
  have hz' : ∀ x, height (H x).val = 0 →
      ∃ b t, x = (J (b,t)).val ∧ t.val = 0 := by
    intro x hx
    rw [hH, hz] at hx
    obtain ⟨b, hb, rfl⟩ := hx
    exact ⟨⟨b, hb⟩, signedCollarZero, (signedCollar_at_zero j ⟨b,hb⟩).symm, rfl⟩
  obtain ⟨hbase, hprodV⟩ := boundary_of_product H J g hε hε₁.le hprod' hz'
  let V := (fun p => (H (J p).val).val) '' {p | |p.2.val| < ε}
  have hV : IsOpen (Subtype.val ⁻¹' V : Set S) := by
    let f := fun p => H (J p).val
    have hf : IsOpenMap f := H.isOpenMap.comp
      (j.isOpen_image.isOpenEmbedding_subtypeVal.isOpenMap.comp J.isOpenMap)
    have heq : (Subtype.val ⁻¹' V : Set S) = f '' {p | |p.2.val| < ε} := by
      ext x
      constructor
      · rintro ⟨p, hp, he⟩
        exact ⟨p, hp, Subtype.ext he⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p, hp, rfl⟩
    rw [heq]
    exact hf _ (isOpen_lt (continuous_subtype_val.comp continuous_snd).abs continuous_const)
  let bg : JointGeometry.Smooth.boundary A → boundaryBase S := fun b => ⟨g b, hbase ▸ mem_range_self b⟩
  have hbg : ∀ b, g b = Fin.init (F (J (b,signedCollarZero)).val) := by
    intro b
    rw [hprod b signedCollarZero (by simpa [signedCollarZero] using hε), Fin.init_snoc]
  have hcont : Continuous bg := by
    apply Continuous.subtype_mk
    have heq : g = fun b => initMap (F (J (b,signedCollarZero)).val) := funext hbg
    rw [heq]
    exact initMap.continuous.comp ((continuous_iff_continuousAt.mpr
      (fun x => (hF.1 x).1)).comp (continuous_subtype_val.comp
        (J.continuous.comp (continuous_id.prodMk continuous_const))))
  have hinj : Function.Injective bg := by
    intro b b' hb
    have hh : F (J (b,signedCollarZero)).val = F (J (b',signedCollarZero)).val := by
      rw [hprod _ _ (by simpa [signedCollarZero] using hε),
        hprod _ _ (by simpa [signedCollarZero] using hε), show g b = g b' from congrArg Subtype.val hb]
    exact congrArg Prod.fst (J.injective (Subtype.ext (hF.2.1 hh)))
  have hsurj : Function.Surjective bg := by
    intro b
    have hb : b.val ∈ range g := hbase ▸ b.property
    obtain ⟨q, hq⟩ := hb
    exact ⟨q, Subtype.ext hq⟩
  let : CompactSpace (JointGeometry.Smooth.boundary A) := by
    -- Restrict compactness of the double to its zero-height seam.
    let : CompactSpace (Double A) := hD.1
    have hc : IsCompact (seam A) := by
      have heq : seam A = (height ∘ F) ⁻¹' {0} := by ext x; exact (hz x).symm
      rw [heq]
      exact (isClosed_singleton.preimage (height.continuous.comp
        (continuous_iff_continuousAt.mpr fun x => (hF.1 x).1))).isCompact
    have hEmb := (Geo06.CollarDouble.double_topology A).2.2.1 true
    exact isCompact_iff_compactSpace.mp (hEmb.isEmbedding.isCompact_iff.mpr hc)
  let e := Equiv.ofBijective bg ⟨hinj, hsurj⟩
  let B := e.toHomeomorphOfContinuousClosed hcont (hcont.isClosedMap)
  obtain ⟨M, hemb, _⟩ := SmoothManifolds.TransversePreimage.transport_embedded D T F hF H
  have hf : F ∘ H.symm = Subtype.val := by
    funext x
    exact (hH _).symm.trans (congrArg Subtype.val (H.apply_symm_apply x))
  rw [hf] at hemb
  have hSc : IsCompact S := by
    let : CompactSpace (Double A) := hD.1
    exact isCompact_range (continuous_iff_continuousAt.mpr fun x => (hF.1 x).1)
  obtain ⟨hcol, ho⟩ := slice_collar_of_product hε hV hprodV
  refine ⟨M, B, hSc, hemb, fun _ => rfl, hcol, ho, fun L hL hLo => ⟨?_, ?_⟩⟩
  · intro z hzL
    have hb : Fin.init z ∈ boundaryBase S := hL hzL.1
    change Fin.snoc (Fin.init z) 0 ∈ S at hb
    rwa [← hzL.2, Fin.snoc_init_self] at hb
  · exact product_along_open_end hε hL hV hLo hprodV



open SmoothManifolds.InteriorHomotopies (extension_of_contDiff)
open private embed_of_local_inverse from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeEmbedding

private def zeroHeightMap {n : ℕ} : Point n →L[ℝ] Point (n + 1) :=
  ContinuousLinearMap.pi (Fin.lastCases (0 : Point n →L[ℝ] ℝ)
    (fun i => ContinuousLinearMap.proj i))

private theorem zeroHeightMap_apply {n : ℕ} (x : Point n) : zeroHeightMap x = Fin.snoc x 0 := by
  funext i
  exact Fin.lastCases (by simp [zeroHeightMap]) (fun j => by simp [zeroHeightMap]) i

private theorem horizontal_seam_embedding {d n : ℕ} {W : Type} [TopologicalSpace W]
    {A : Manifold (d + 1) .halfSpace W} [CompactSpace (JointGeometry.Smooth.boundary A)]
    {c : SmoothCollar A} {j : SignedCollar c}
    (B : Manifold d .euclidean (JointGeometry.Smooth.boundary A))
    (hB : HasInducedBoundaryCharts (d + 1) A B)
    (D : Manifold (d + 1) .euclidean (Double A)) (hD : IsDoubleAtlas j D)
    (T : Manifold (n + 1) .euclidean (Point (n + 1)))
    (hT : euclideanChart (n + 1) ∈ T.smoothStructure.val)
    (U : Manifold n .euclidean (Point n)) (hU : euclideanChart n ∈ U.smoothStructure.val)
    (F : Double A → Point (n + 1)) (hF : IsSmoothEmbedding D T F)
    (g : JointGeometry.Smooth.boundary A → Point n)
    (hg : ∀ b, F (copy A true b.val) = Fin.snoc (g b) 0) :
    IsSmoothEmbedding B U g := by
  let i : JointGeometry.Smooth.boundary A → Double A := fun b => copy A true b.val
  have hi : Continuous i :=
    ((Geo06.CollarDouble.double_topology A).2.2.1 true).continuous.comp continuous_subtype_val
  have hfi : Function.Injective i :=
    ((Geo06.CollarDouble.double_topology A).2.2.1 true).injective.comp Subtype.val_injective
  have hiG : ∀ b, F (i b) = zeroHeightMap (g b) := fun b => (hg b).trans (zeroHeightMap_apply _).symm
  apply embed_of_local_inverse B U hU g
  · intro b b' heq
    exact hfi (hF.2.1 (by rw [hiG, hiG, heq]))
  · intro b
    obtain ⟨w, hw, hwb⟩ := A.smoothStructure.property.1.1 b.val
    obtain ⟨a, ha, hsrc, hcoord⟩ := hD.signed_charts w hw
    obtain ⟨v, hv, hface⟩ := hB w hw ⟨⟨b, hwb⟩⟩
    have hbv : b ∈ v.source := hface.1.symm ▸ hwb
    have hia : i b ∈ a.source := hsrc ▸
      ⟨(b, signedCollarZero), hwb, signedCollar_at_zero j b⟩
    have heq : (fun y => (a (i y)).val) =ᶠ[𝓝 b] (fun y => zeroHeightMap (v y).val) := by
      filter_upwards [v.open_source.mem_nhds hbv] with y hy
      change (a (copy A true y.val)).val = _
      have hyw : y.val ∈ w.source := by
        rw [hface.1] at hy
        exact hy
      rw [← signedCollar_at_zero j y, hcoord (y, signedCollarZero) hyw, zeroHeightMap_apply]
      funext l
      refine Fin.lastCases ?_ (fun t => ?_) l
      · simp [signedCoordinates]
      · have hlt : t.val ≠ d := Nat.ne_of_lt t.isLt
        simp [signedCoordinates, hlt, hface.2.2 y hy t]
    have hfwd := (hF.1 (i b)).2 a ha (euclideanChart (n+1)) hT hia (mem_univ _)
    have hback := SmoothManifolds.SubmanifoldRestrictions.immersion_coordinate_recovery D T F
      hF.1 hF.2.2.1 (i b) a (euclideanChart (n+1)) ha hT hia (mem_univ _)
    change SmoothManifolds.LocalCoordinateExtension ⊤ (fun x => (a x).val) F (i b) at hfwd
    change SmoothManifolds.LocalCoordinateExtension ⊤ F (fun x => (a x).val) (i b) at hback
    have hi₀ : (fun y => F (i y)) =ᶠ[𝓝 b] (fun y => zeroHeightMap (g y)) :=
      Eventually.of_forall hiG
    have hf₁ : SmoothManifolds.LocalCoordinateExtension ⊤ (fun y => zeroHeightMap (v y).val)
        (fun y => F (i y)) b := by
      obtain ⟨V, hV, hbV, f, hfc, hfe⟩ := SmoothManifolds.LocalCoordinateExtension.precomp hfwd hi.continuousAt rfl
      exact ⟨V, hV, (show zeroHeightMap (v b).val ∈ V by rw [← heq.eq_of_nhds]; exact hbV), f, hfc, (heq.symm.fun_comp f).trans hfe⟩
    have hg₁ : SmoothManifolds.LocalCoordinateExtension ⊤ (fun y => zeroHeightMap (g y))
        (fun y => (a (i y)).val) b := by
      obtain ⟨V, hV, hbV, f, hfc, hfe⟩ := SmoothManifolds.LocalCoordinateExtension.precomp hback hi.continuousAt rfl
      exact ⟨V, hV, (show zeroHeightMap (g b) ∈ V by rw [← hi₀.eq_of_nhds]; exact hbV), f, hfc, (hi₀.symm.fun_comp f).trans hfe⟩
    have project_zero {q : ℕ} (z : Point q) : initMap (zeroHeightMap z) = z := by
      rw [zeroHeightMap_apply]
      simp [initMap]
    refine ⟨v, hv, hbv, ?_, ?_⟩
    · have hex := SmoothManifolds.LocalCoordinateExtension.comp hf₁ (extension_of_contDiff (fun y => (v y).val)
        zeroHeightMap zeroHeightMap.contDiff b)
      have hproj := (extension_of_contDiff (fun y => F (i y)) initMap initMap.contDiff b).comp hex
      exact hproj.congr ((hi₀.fun_comp initMap).trans (Eventually.of_forall fun y => project_zero (g y)))
    · have hex := SmoothManifolds.LocalCoordinateExtension.comp hg₁ (extension_of_contDiff g zeroHeightMap zeroHeightMap.contDiff b)
      have hproj :=
        (extension_of_contDiff (fun y => (a (i y)).val) initMap initMap.contDiff b).comp hex
      exact hproj.congr ((heq.fun_comp initMap).trans
        (Eventually.of_forall fun y => project_zero (v y).val))

private theorem padding_eq_image {n : ℕ} (X : Set (Point n)) (k : ℕ) :
    LabeledUnion.padding X k = (fun x => Fin.append x (0 : Point k)) '' X := by
  ext z
  constructor
  · intro hz
    refine ⟨LabeledUnion.left z, hz.1, ?_⟩
    have hzero : LabeledUnion.right z = (0 : Point k) := by
      funext i
      simpa using hz.2 i
    rw [← hzero]
    exact Fin.append_castAdd_natAdd
  · rintro ⟨x, hx, rfl⟩
    exact ⟨by simpa [LabeledUnion.left, Function.comp_def], fun i => by
      simp [LabeledUnion.right, Function.comp_def]⟩

open SmoothManifolds.MapClassData (IsImmersionAt)

/-- Slice a compact bordism with a specified clopen algebraic boundary end.
The map to the remainder is expressed in the horizontal collar coordinates. -/
private theorem model_of_collared_bordism {d q : ℕ} {W : Type} [TopologicalSpace W]
    [CompactSpace W] (S : Manifold (d + 1) .halfSpace W)
    (B : Manifold d .euclidean (JointGeometry.Smooth.boundary S))
    (hB : HasInducedBoundaryCharts (d + 1) S B)
    (P : Set (Point q)) (hPc : IsCompact P) (hPa : isAlgebraic P) (hPn : isNonsingular P)
    (T : Manifold q .euclidean (Point q)) (hT : euclideanChart q ∈ T.smoothStructure.val)
    (onP : JointGeometry.Smooth.boundary S → Bool) (hOn : Continuous onP)
    (p : JointGeometry.Smooth.boundary S → Point q)
    (hpP : p '' {b | onP b = true} = P) (hpI : InjOn p {b | onP b = true})
    (hp : ∀ b, onP b = true →
      ManifoldSmoothAt B.smoothStructure.val T.smoothStructure.val p b ∧ IsImmersionAt B T p b) :
    ∃ (n m : ℕ) (Q L : Set (Point n)) (R : Set (Point m))
      (g : JointGeometry.Smooth.boundary S ≃ₜ Q),
      (∀ b, (g b).val ∈ L ↔ onP b = true) ∧
      (∃ V : Manifold n .euclidean (Point n),
        euclideanChart n ∈ V.smoothStructure.val ∧ IsSmoothEmbedding B V (Subtype.val ∘ g)) ∧
      IsCompact R ∧ isAlgebraic R ∧ isNonsingular R ∧
      (∀ x : R, localDimension (evalPoint x) = (d : WithBot ℕ∞)) ∧
      ∃ E : ↥(Q \ L) ≃ₜ R, HasSmoothExtensions E ∧ HasSmoothExtensions E.symm := by
  obtain ⟨r, k, c, j, D, U, _, F, e, ε, hdn, hD, hDA, hU, _, hF, hε, hε₁, hz,
    _, _, _, he, hprod⟩ :=
    JointGeometry.DoubleHeight.doubleHeight S B hB P hPc hPa hPn T hT onP hOn p hpP hpI hp
  let G := fun b => Fin.append (e b) (0 : Point k)
  let L := LabeledUnion.padding (LabeledUnion.padding P r) k
  obtain ⟨hSa, hSn, _⟩ := JointGeometry.LabeledUnion.zeroPadding P r hPa hPn
  obtain ⟨hLa, hLn, _⟩ :=
    JointGeometry.LabeledUnion.zeroPadding (LabeledUnion.padding P r) k hSa hSn
  have hApp {a b : ℕ} : Continuous (fun x : Point a => Fin.append x (0 : Point b)) := by
    apply continuous_pi
    exact Fin.addCases (fun i => by simpa using continuous_apply i)
      (fun i => by simpa using continuous_const)
  have hLc : IsCompact L := by
    dsimp [L]
    rw [padding_eq_image, padding_eq_image]
    exact (hPc.image hApp).image hApp
  obtain ⟨M, g, hMc, hM, hg, hcoll, ho, hprodL⟩ :=
    embedded_double_collar j D hD U F hF G hε hε₁ hprod hz
  have hGL : G '' {b | onP b = true} = L := by
    dsimp [L]
    rw [padding_eq_image, padding_eq_image, ← hpP, image_image, image_image]
    apply image_congr
    intro b hb
    dsimp [G]
    rw [he b hb]
  have hgL (b) : (g b).val ∈ L ↔ onP b = true := by
    rw [hg, ← hGL]
    constructor
    · rintro ⟨b', hb', h⟩
      have hb : b' = b := g.injective (Subtype.ext (by simpa only [hg] using h))
      exact hb ▸ hb'
    · exact fun h => ⟨b, h, rfl⟩
  have hLQ : L ⊆ boundaryBase (range F) := by
    rw [← hGL]
    rintro y ⟨b, _, rfl⟩
    rw [← hg]
    exact (g b).property
  have hLo : IsOpen (Subtype.val ⁻¹' L : Set (boundaryBase (range F))) := by
    let f := onP ∘ g.symm
    have heq : (Subtype.val ⁻¹' L : Set (boundaryBase (range F))) = f ⁻¹' {true} := by
      ext x
      simpa [f] using (hgL (g.symm x))
    rw [heq]
    exact (isOpen_discrete {true}).preimage (hOn.comp g.symm.continuous)
  obtain ⟨hLS, hprod'⟩ := hprodL L hLQ hLo
  obtain ⟨R, hRc, hRa, hRn, hRd, E, hE, hEi⟩ :=
    model_of_embedded_double M U L hMc hU hM (by omega)
      hLc hLa hLn hLS hprod' (half_pos hε) hcoll ho
  let : CompactSpace (JointGeometry.Smooth.boundary S) := JointGeometry.Smooth.boundaryCompact S
  obtain ⟨V, hV⟩ := JointGeometry.Smooth.euclideanAtlasExists (q + r + k)
  have hG : IsSmoothEmbedding B V (Subtype.val ∘ g) := by
    have heq : Subtype.val ∘ g = G := funext hg
    rw [heq]
    apply horizontal_seam_embedding B hB D hDA U hU V hV F hF G
    intro b
    rw [← signedCollar_at_zero j b]
    exact hprod b signedCollarZero (by simpa [signedCollarZero] using hε)
  exact ⟨_, _, boundaryBase (range F), L, R, g, hgL, ⟨V, hV, hG⟩,
    hRc, hRa, hRn, hRd, E, hE, hEi⟩


private noncomputable def affineCoordinatesHomeomorph {n : ℕ} (X : Set (Point n)) :
    LabeledUnion.euclidean X ≃ₜ X :=
  (coordinates n).toHomeomorph.subtype (fun _ => Iff.rfl)

/-- A two-sided ambient extension of a slice identification yields a
diffeomorphism between the original embedded smooth end and the graph atlas. -/
private theorem smooth_model_of_slice {n m d : ℕ} {X : Type*} [TopologicalSpace X]
    {A : Set (Point n)} {Y : Set (Point m)}
    (S : Manifold d .euclidean X) (T : Manifold n .euclidean (Point n))
    (hT : euclideanChart n ∈ T.smoothStructure.val)
    (f : X ≃ₜ A) (hf : IsSmoothEmbedding S T (Subtype.val ∘ f))
    (E : A ≃ₜ Y) (hE : HasSmoothExtensions E) (hEi : HasSmoothExtensions E.symm)
    (hYa : isAlgebraic Y) (hYn : isNonsingular Y)
    (hYd : ∀ y : Y, localDimension (evalPoint y) = (d : WithBot ℕ∞)) :
    ∃ U : Manifold d .euclidean (LabeledUnion.euclidean Y),
      IsGraphSmooth U ∧ Nonempty (JointGeometry.Smooth.Diffeomorph S U) := by
  have hY := graphs_of_pure_regular hYa hYn hYd
  obtain ⟨U, hU, _⟩ := JointGeometry.ChartSmooth.embeddedSmooth hY
  let H := (f.trans E).trans (affineCoordinatesHomeomorph Y).symm
  let j : X → Point n := Subtype.val ∘ f
  have hHval (x : X) : (H x).val = (coordinates m).symm (E (f x)).val := rfl
  have hHinv (y : LabeledUnion.euclidean Y) :
      f (H.symm y) = E.symm (affineCoordinatesHomeomorph Y y) := by
    change f (f.symm (E.symm (affineCoordinatesHomeomorph Y y))) = _
    rw [f.apply_symm_apply]
  refine ⟨U, hU, ⟨⟨H.toEquiv, ?_, ?_⟩⟩⟩
  · intro x
    obtain ⟨c, hc, hxc⟩ := S.smoothStructure.property.1.1 x
    obtain ⟨k, b, hb⟩ := hY (H x)
    obtain ⟨v, hv, hbv⟩ := hU b ⟨_, b.fst_mem_base hb⟩
    have hxv : H x ∈ v.source := hbv.1.symm ▸ hb
    apply (manifoldContDiffAt_iff_oneChart ⊤ _ _ S.smoothStructure.property.1
      U.smoothStructure.property.1 H x).mpr
    refine ⟨H.continuous.continuousAt, c, hc, v, hv, hxc, hxv, ?_⟩
    apply chartSmooth_of_pointwise_coordinate_extensions c v H H.continuous _ x hxc hxv
    intro y hy hyv
    obtain ⟨G, hG, hGeq⟩ := hE (f y)
    have hjs := (hf.1 y).2 c hc (euclideanChart n) hT hy (mem_univ _)
    change SmoothManifolds.LocalCoordinateExtension ⊤ (fun t => (c t).val) j y at hjs
    obtain ⟨V, hVo, hyV, F, hF, hFeq⟩ := hjs
    let L := (coordinates d).toContinuousLinearMap.comp
      ((project b).comp (coordinates m).symm.toContinuousLinearMap)
    have hG' : ContDiffAt ℝ ∞ G (F (c y).val) := hFeq.eq_of_nhds.symm ▸ hG
    refine ⟨fun z => L (G (F z)), L.contDiff.contDiffAt.comp _
      (hG'.comp _ (hF.contDiffAt (hVo.mem_nhds hyV))), ?_⟩
    filter_upwards [hFeq, f.continuous.continuousAt.eventually hGeq,
      H.continuous.continuousAt.preimage_mem_nhds (v.open_source.mem_nhds hyv)]
      with z hz hzG hzv
    change L (G (F (c z).val)) = (v (H z)).val
    rw [hz, show j z = (f z).val from rfl, hzG, hbv.2.2.1 _ hzv, hHval]
    rfl
  · intro x
    obtain ⟨c, hc, hxc⟩ := S.smoothStructure.property.1.1 (H.symm x)
    obtain ⟨k, b, hb⟩ := hY x
    obtain ⟨v, hv, hbv⟩ := hU b ⟨_, b.fst_mem_base hb⟩
    have hxv : x ∈ v.source := hbv.1.symm ▸ hb
    apply (manifoldContDiffAt_iff_oneChart ⊤ _ _ U.smoothStructure.property.1
      S.smoothStructure.property.1 H.symm x).mpr
    refine ⟨H.symm.continuous.continuousAt, v, hv, c, hc, hxv, hxc, ?_⟩
    apply chartSmooth_of_pointwise_coordinate_extensions v c H.symm H.symm.continuous _ x hxv hxc
    intro y hy hyc
    let y' := affineCoordinatesHomeomorph Y y
    obtain ⟨G, hG, hGeq₀⟩ := hEi y'
    have hGeq : (fun z => G z.val) =ᶠ[𝓝 y'] (fun z => (E.symm z).val) := hGeq₀
    have hrec := SmoothManifolds.SubmanifoldRestrictions.immersion_coordinate_recovery
      S T j hf.1 hf.2.2.1 (H.symm y) c (euclideanChart n) hc hT hyc (mem_univ _)
    change SmoothManifolds.LocalCoordinateExtension ⊤ j (fun t => (c t).val) (H.symm y) at hrec
    obtain ⟨V, hVo, hyV, F, hF, hFeq⟩ := hrec
    let P := fun z => coordinates m (paramExtension b z)
    have hPar := paramExtension_eventually b v hbv hy
    have hP : (fun z => P (v z).val) =ᶠ[𝓝 y] (fun z => (affineCoordinatesHomeomorph Y z).val) :=
      hPar.fun_comp (coordinates m)
    have hP' : ContDiffAt ℝ ∞ P (v y).val := (coordinates m).contDiff.contDiffAt.comp _
      (paramExtension_at b v hbv hy).contDiffAt
    have hG' : ContDiffAt ℝ ∞ G (P (v y).val) := hP.eq_of_nhds.symm ▸ hG
    have hyJ : G (P (v y).val) = j (H.symm y) :=
      (congrArg G hP.eq_of_nhds).trans (hGeq.eq_of_nhds.trans
        (congrArg Subtype.val (hHinv y)).symm)
    refine ⟨fun z => F (G (P z)), (hF.contDiffAt
      (hVo.mem_nhds (hyJ.symm ▸ hyV))).comp _ (hG'.comp _ hP'), ?_⟩
    filter_upwards [hP, (affineCoordinatesHomeomorph Y).continuous.continuousAt.eventually hGeq,
      H.symm.continuous.continuousAt.eventually hFeq] with z hz hzG hzF
    change F (G (P (v z).val)) = (c (H.symm z)).val
    rw [hz, hzG, ← hHinv z]
    exact hzF


open private cartesianChart coordinates_split_left coordinates_split_right
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D01_01
open private graphDimension_eq from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ChartSmooth

private theorem singleton_has_graphs {m : ℕ} (a : Euclidean m) :
    IsEmbeddedAnalyticManifoldOfDim ({a} : Set (Euclidean m)) 0 := by
  intro z
  let : Unique (Euclidean 0) := ⟨⟨0⟩, fun x =>
    (coordinates 0).injective (funext fun i => Fin.elim0 i)⟩
  let c : AnalyticGraphChart ({a} : Set (Euclidean m)) 0 m :=
    { split := (ContinuousLinearEquiv.prodUnique ℝ (Euclidean m) (Euclidean 0)).symm.trans
        (ContinuousLinearEquiv.prodComm ℝ _ _)
      ambient := univ
      isOpen_ambient := isOpen_univ
      base := univ
      isOpen_base := isOpen_univ
      height := fun _ => a
      analytic_height := fun _ _ => analyticAt_const
      eq_graph := by
        rw [inter_univ]
        ext x
        simp }
  exact ⟨m, c, mem_univ _⟩

private theorem constantGraph_has_graphs {n m d : ℕ} {X : Set (Point n)}
    (hX : IsEmbeddedAnalyticManifoldOfDim (LabeledUnion.euclidean X) d) (a : Point m) :
    IsEmbeddedAnalyticManifoldOfDim
      (LabeledUnion.euclidean (LabeledUnion.graph X (fun i => C (a i)) (fun _ => 1))) d := by
  let J := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := m)
  have heq : LabeledUnion.euclidean (LabeledUnion.graph X (fun i => C (a i)) (fun _ => 1)) =
      JointGeometry.Nash.cartesian (LabeledUnion.euclidean X) { (coordinates m).symm a } := by
    ext z
    change (_ ∧ _) ↔ (coordinates n (J z).1 ∈ X ∧ (J z).2 = (coordinates m).symm a)
    constructor
    · rintro ⟨hx, hy⟩
      constructor
      · convert hx using 1
        funext i
        exact coordinates_split_left z i
      · apply (coordinates m).injective
        ext i
        rw [ContinuousLinearEquiv.apply_symm_apply, coordinates_split_right]
        simpa using hy i
    · rintro ⟨hx, hy⟩
      constructor
      · convert hx using 1
        funext i
        exact (coordinates_split_left z i).symm
      · intro i
        have eq := congrFun (congrArg (coordinates m) hy) i
        rw [ContinuousLinearEquiv.apply_symm_apply, coordinates_split_right] at eq
        simpa using eq
  rw [heq]
  intro z
  obtain ⟨k, c, hc⟩ := hX ⟨(J z.val).1, z.property.1⟩
  obtain ⟨l, b, hb⟩ := singleton_has_graphs ((coordinates m).symm a) ⟨(J z.val).2, z.property.2⟩
  exact ⟨k + l, cartesianChart c b, ⟨hc, hb⟩⟩

private theorem localDim_of_graphs {n d : ℕ} {X : Set (Point n)}
    (hXa : isAlgebraic X) (hXn : isNonsingular X)
    (hX : IsEmbeddedAnalyticManifoldOfDim (LabeledUnion.euclidean X) d) (x : X) :
    localDimension (evalPoint x) = (d : WithBot ℕ∞) := by
  let z : LabeledUnion.euclidean X := (affineCoordinatesHomeomorph X).symm x
  obtain ⟨e, k, he, c, hc⟩ := JointGeometry.RealAffine.regularGraphChart x hXa (hXn x)
  obtain ⟨l, b, hb⟩ := hX z
  have h : e = d := graphDimension_eq c b z hc hb
  exact h ▸ he


universe u

private def PureAlgebraicModel {d : ℕ} {k : _root_.SmoothManifolds.ModelKind}
    {X : Type u} [TopologicalSpace X] (A : Manifold d k X) : Prop :=
  ∃ (n : ℕ) (Y : Set (Point n)), IsCompact Y ∧ isAlgebraic Y ∧ isNonsingular Y ∧
    (∀ x : Y, localDimension (evalPoint x) = (d : WithBot ℕ∞)) ∧
    ∃ T : Manifold d .euclidean (LabeledUnion.euclidean Y), IsGraphSmooth T ∧
      Nonempty (JointGeometry.Smooth.Diffeomorph A T)

open private paddedPieceNash slice_label from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_LabeledUnion

private theorem smooth_model_of_pieces (M : FiniteManifold.{u})
    (hM : ∀ i, PureAlgebraicModel (M.atlas i)) : Specs.HasNonsingularAlgebraicModel M := by
  classical
  choose n X hc ha hn hd T hgraph hf using hM
  let N := Finset.univ.sup n
  let k := fun i => N - n i
  have hpad (i : Fin M.count) : n i + k i = N :=
    Nat.add_sub_of_le (Finset.le_sup (f := n) (Finset.mem_univ i))
  let P := fun i => LabeledUnion.paddedPiece (X i) (hpad i)
  let a := fun i : Fin M.count => (i.val : ℝ)
  have hai : Function.Injective a := by
    intro i j h
    apply Fin.ext
    change (i.val : ℝ) = (j.val : ℝ) at h
    exact_mod_cast h
  let Z := fun i => LabeledUnion.slice (P i) (a i)
  let Y := LabeledUnion.labeledUnion P a
  have hP i := paddedPieceNash (hpad i) (ha i) (hn i)
  obtain ⟨hYa, hYn, hZ⟩ := JointGeometry.LabeledUnion.labeledSlices P a hai
    (fun i => (hP i).1) (fun i => (hP i).2.1)
  have hZa (i) : isAlgebraic (Z i) ∧ isNonsingular (Z i) := by
    obtain ⟨ha, hn, _⟩ := JointGeometry.LabeledUnion.quotientGraph (P i)
      (fun _ : Fin 1 => C (a i)) (fun _ => 1) (hP i).1 (hP i).2.1 (by simp)
    exact ⟨ha, hn⟩
  have hXg (i) := graphs_of_pure_regular (ha i) (hn i) (hd i)
  have hPg (i) : IsEmbeddedAnalyticManifoldOfDim (LabeledUnion.euclidean (P i)) (M.dim i) := by
    have aux {a b N d : ℕ} {X : Set (Point a)} (h : a + b = N)
        (hX : IsEmbeddedAnalyticManifoldOfDim (LabeledUnion.euclidean X) d) :
        IsEmbeddedAnalyticManifoldOfDim (LabeledUnion.euclidean (LabeledUnion.paddedPiece X h)) d := by
      cases h
      simpa [LabeledUnion.paddedPiece, LabeledUnion.padding] using
        (constantGraph_has_graphs hX (0 : Point b))
    exact aux (hpad i) (hXg i)
  have hZg (i) : IsEmbeddedAnalyticManifoldOfDim (LabeledUnion.euclidean (Z i)) (M.dim i) :=
    constantGraph_has_graphs (hPg i) (fun _ : Fin 1 => a i)
  have hDisj : Pairwise (fun i j => Disjoint (Z i) (Z j)) := by
    intro i j hij
    exact disjoint_left.mpr fun x hi hj => hij (hai ((slice_label hi).symm.trans (slice_label hj)))
  let CY := affineCoordinatesHomeomorph Y
  have hClopen (i) : IsClopen (Subtype.val ⁻¹' Z i : Set Y) := by
    have heq : (Subtype.val ⁻¹' Z i : Set Y) = CY.symm ⁻¹'
        (Subtype.val ⁻¹' LabeledUnion.euclidean (Z i) : Set (LabeledUnion.euclidean Y)) := by
      ext x
      change x.val ∈ Z i ↔ coordinates (N + 1) (CY.symm x).val ∈ Z i
      rw [show coordinates (N + 1) (CY.symm x).val = x.val from congrArg Subtype.val (CY.apply_symm_apply x)]
    rw [heq]
    exact (hZ i).2.preimage CY.symm.continuous
  have hsub (i) : Z i ⊆ Y := fun _ hx => mem_iUnion_of_mem i hx
  have hYd (i) (x : Y) (hx : x.val ∈ Z i) :
      localDimension (evalPoint x) = (M.dim i : WithBot ℕ∞) := by
    let z : Z i := ⟨x.val, hx⟩
    obtain ⟨E, _⟩ := exists_localRestrictionEquiv hYa (hsub i) (hClopen i).2 z (hYn x)
    exact (localRingChange x z E).1.trans (localDim_of_graphs (hZa i).1 (hZa i).2 (hZg i) z)
  have hmodel (i) : ∃ U : Manifold (M.dim i) .euclidean (LabeledUnion.euclidean (Z i)),
      IsCompact (Z i) ∧ IsGraphSmooth U ∧
        Nonempty (JointGeometry.Smooth.Diffeomorph (M.atlas i) U) := by
    obtain ⟨e, he⟩ := (hP i).2.2
    let f := LabeledUnion.graphEquiv (P i) (fun _ : Fin 1 => C (a i)) (fun _ => 1)
    obtain ⟨V, hV, _⟩ := JointGeometry.ChartSmooth.embeddedSmooth (hPg i)
    obtain ⟨U, hU, _⟩ := JointGeometry.ChartSmooth.embeddedSmooth (hZg i)
    obtain ⟨g, _⟩ := JointGeometry.ChartSmooth.nashDiffeomorph (T i) V (hgraph i) hV
      (hXg i) (hPg i) e he
    obtain ⟨l, _⟩ := JointGeometry.ChartSmooth.nashDiffeomorph V U hV hU
      (hPg i) (hZg i) f (hZ i).1
    let H := ((affineCoordinatesHomeomorph (X i)).symm.trans g.toHomeomorph).trans
      (l.toHomeomorph.trans (affineCoordinatesHomeomorph (Z i)))
    let : CompactSpace (X i) := isCompact_iff_compactSpace.mp (hc i)
    have hZc : IsCompact (Z i) := isCompact_iff_compactSpace.mpr H.compactSpace
    obtain ⟨f₀⟩ := hf i
    refine ⟨U, hZc, hU, ⟨⟨(f₀.toEquiv.trans g.toEquiv).trans l.toEquiv, ?_, ?_⟩⟩⟩
    · intro x
      exact SmoothManifolds.manifoldContDiffAt_comp V.smoothStructure.property.1.1
        (SmoothManifolds.manifoldContDiffAt_comp (T i).smoothStructure.property.1.1
          (f₀.contDiff_toFun x) (g.contDiff_toFun (f₀.toEquiv x)))
        (l.contDiff_toFun (g.toEquiv (f₀.toEquiv x)))
    · intro x
      exact SmoothManifolds.manifoldContDiffAt_comp (T i).smoothStructure.property.1.1
        (SmoothManifolds.manifoldContDiffAt_comp V.smoothStructure.property.1.1
          (l.contDiff_invFun x) (g.contDiff_invFun (l.toEquiv.symm x)))
        (f₀.contDiff_invFun (g.toEquiv.symm (l.toEquiv.symm x)))
  choose U hZc hU hD using hmodel
  have hYc : IsCompact Y := isCompact_iUnion hZc
  let f (i : Fin M.count) := Classical.choice (hD i)
  refine ⟨N + 1, Y, Z, hYc, hYa, hYn, rfl, hDisj, hClopen, hYd, U, hU, ⟨?_⟩⟩
  refine ⟨Equiv.sigmaCongrRight (fun i => (f i).toEquiv), ?_, ?_⟩
  · intro i x
    exact ⟨i, (f i).toEquiv, (f i).contDiff_toFun x, EventuallyEq.rfl⟩
  · intro i x
    exact ⟨i, (f i).toEquiv.symm, (f i).contDiff_invFun x, EventuallyEq.rfl⟩


open SmoothManifolds.FiniteRegularityData (chartDerivative)
open SmoothManifolds.FiniteRegularity (coordinateDerivative_eq chartDerivative_exists chartDerivative_id)

private theorem immersion_of_coordinate_recovery {d n : ℕ} {B : Type} [TopologicalSpace B]
    (S : Manifold d .euclidean B) (T : Manifold n .euclidean (Point n))
    (hT : euclideanChart n ∈ T.smoothStructure.val) (p : B → Point n) (x : B)
    (hp : JointGeometry.Smooth.IsSmoothMap S T p)
    (b : ModelChart d .euclidean B) (hb : b ∈ S.smoothStructure.val) (hx : x ∈ b.source)
    (hrec : SmoothManifolds.LocalCoordinateExtension ⊤ p (fun y => (b y).val) x) :
    IsImmersionAt S T p x := by
  have hp₁ := SmoothManifolds.manifoldContDiff_of_le ⊤ 1 _ _ p le_top hp
  apply (SmoothManifolds.MapClasses.chart_invariants S T p hp₁ x b _
    hb hT hx (mem_univ _)).2.1.mpr
  obtain ⟨F, hF, hFeq⟩ := chartDerivative_exists ⊤ le_top b (euclideanChart n) p x
    ((hp x).2 b hb (euclideanChart n) hT hx (mem_univ _))
  change (fun y => F (b y).val) =ᶠ[𝓝 x] p at hFeq
  obtain ⟨V, hV, hxV, G, hG, hGeq⟩ := hrec
  have hGD := ((hG.contDiffAt (hV.mem_nhds hxV)).differentiableAt (by simp)).hasFDerivAt
  have hGF : HasFDerivAt G (fderiv ℝ G (p x)) (F (b x).val) := hFeq.eq_of_nhds.symm ▸ hGD
  have hId : chartDerivative b b id x =
      (fderiv ℝ G (p x)).comp (chartDerivative b (euclideanChart n) p x) := by
    exact coordinateDerivative_eq b _ x hx _
      ⟨G ∘ F, hGF.comp _ hF, (hFeq.fun_comp G).trans hGeq⟩
  rw [chartDerivative_id b x hx] at hId
  intro v w hvw
  exact (congrArg (fun L : Point d →L[ℝ] Point d => L v = L w) hId).mpr
    (congrArg (fderiv ℝ G (p x)) hvw)

private theorem graph_inclusion_embedding {n d : ℕ} {P : Set (Point n)}
    (S : Manifold d .euclidean (LabeledUnion.euclidean P)) (hS : IsGraphSmooth S)
    (hP : IsEmbeddedAnalyticManifoldOfDim (LabeledUnion.euclidean P) d)
    [CompactSpace (LabeledUnion.euclidean P)]
    (T : Manifold n .euclidean (Point n)) (hT : euclideanChart n ∈ T.smoothStructure.val) :
    IsSmoothEmbedding S T (fun x => coordinates n x.val) := by
  apply embed_of_local_inverse S T hT _
    ((coordinates n).injective.comp Subtype.val_injective)
  intro x
  obtain ⟨k, c, hc⟩ := hP x
  obtain ⟨b, hb, hcb⟩ := hS c ⟨_, c.fst_mem_base hc⟩
  have hxb : x ∈ b.source := hcb.1.symm ▸ hc
  refine ⟨b, hb, hxb, ?_, ?_⟩
  · let V := (coordinates d).symm ⁻¹' c.base
    have hV : IsOpen V := c.isOpen_base.preimage (coordinates d).symm.continuous
    have hxV : (b x).val ∈ V := by
      have ht := b.map_source hxb
      rw [hcb.2.1] at ht
      exact ht
    refine ⟨V, hV, hxV, fun z => coordinates n (paramExtension c z), ?_, ?_⟩
    · exact (coordinates n).contDiff.comp_contDiffOn
        (fun z hz => (paramExtension_analytic c z hz).contDiffAt.contDiffWithinAt)
    · exact (paramExtension_eventually c b hcb hxb).fun_comp (coordinates n)
  · let L := (coordinates d).toContinuousLinearMap.comp
      ((project c).comp (coordinates n).symm.toContinuousLinearMap)
    apply SmoothManifolds.LocalCoordinateExtension.congr
      (extension_of_contDiff (fun y => coordinates n y.val) L L.contDiff x)
    filter_upwards [b.open_source.mem_nhds hxb] with y hy
    rw [hcb.2.2.1 y hy]
    change coordinates d ((c.split ((coordinates n).symm (coordinates n y.val))).1) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]

private theorem embedded_open_param {d n : ℕ} {X B : Type} [TopologicalSpace X]
    [TopologicalSpace B] [CompactSpace X] [Nonempty X] (S : Manifold d .euclidean X)
    (B₀ : Manifold d .euclidean B) (T : Manifold n .euclidean (Point n))
    (hT : euclideanChart n ∈ T.smoothStructure.val)
    (e : X → B) (he : Topology.IsOpenEmbedding e) (hs : JointGeometry.Smooth.IsSmoothMap S B₀ e)
    (hi : ∀ x, ManifoldSmoothAt B₀.smoothStructure.val S.smoothStructure.val
      (he.toOpenPartialHomeomorph e).symm (e x))
    (g : B → Point n) (hg : IsSmoothEmbedding B₀ T g) :
    IsSmoothEmbedding S T (g ∘ e) := by
  apply embed_of_local_inverse S T hT _ (hg.2.1.comp he.injective)
  intro x
  obtain ⟨c, hc, hxc⟩ := S.smoothStructure.property.1.1 x
  obtain ⟨b, hb, hxb⟩ := B₀.smoothStructure.property.1.1 (e x)
  let ei := he.toOpenPartialHomeomorph e
  have hix : ei.symm (e x) = x := he.toOpenPartialHomeomorph_left_inv
  have hci : ei.symm (e x) ∈ c.source := hix.symm ▸ hxc
  have hF := SmoothManifolds.manifoldContDiffAt_comp B₀.smoothStructure.property.1.1 (hs x) (hg.1 (e x))
  have hgR := SmoothManifolds.SubmanifoldRestrictions.immersion_coordinate_recovery B₀ T g
    hg.1 hg.2.2.1 (e x) b (euclideanChart n) hb hT hxb (mem_univ _)
  have heR := (hi x).2 b hb c hc hxb hci
  have hrec := SmoothManifolds.LocalCoordinateExtension.comp heR hgR
  have hrec' := SmoothManifolds.LocalCoordinateExtension.precomp hrec he.continuous.continuousAt rfl
  exact ⟨c, hc, hxc, hF.2 c hc (euclideanChart n) hT hxc (mem_univ _),
    SmoothManifolds.LocalCoordinateExtension.congr hrec'
      (Eventually.of_forall fun y => congrArg (fun z => (c z).val)
        (he.toOpenPartialHomeomorph_left_inv (x := y)))⟩


open Topology
open private leftEndParam leftEndParam_embedding leftEnd_parametrization_smooth
  leftEndParam_inverse_smooth swapEnds leftEndMap_swap boundaryEndsHomeomorph
  onePieceHomeomorph empty_of_euclidean_bordism from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_BordismGroup

/-- Extend the prescribed algebraic inclusion along the clopen boundary end.
The complementary end is sent to a constant. -/
private theorem boundary_algebraic_coordinates {d n : ℕ} {B : Type}
    [TopologicalSpace B] {P : Set (Point n)}
    (S : Manifold d .euclidean B)
    (T : Manifold n .euclidean (Point n)) (hT : euclideanChart n ∈ T.smoothStructure.val)
    (U : Manifold d .euclidean (LabeledUnion.euclidean P))
    (e : LabeledUnion.euclidean P → B) (he : IsOpenEmbedding e)
    (hclosed : IsClosed (range e))
    (hfwd : JointGeometry.Smooth.IsSmoothMap U S e)
    (hback : ∀ [Nonempty (LabeledUnion.euclidean P)] x,
      ManifoldSmoothAt S.smoothStructure.val U.smoothStructure.val (he.toOpenPartialHomeomorph e).symm (e x))
    (hJ : IsSmoothEmbedding U T (fun x => coordinates n x.val)) :
    ∃ p : B → Point n, p '' range e = P ∧ InjOn p (range e) ∧
      ∀ x ∈ range e, ManifoldSmoothAt S.smoothStructure.val T.smoothStructure.val p x ∧
        IsImmersionAt S T p x := by
  classical
  let j := fun y : LabeledUnion.euclidean P => coordinates n y.val
  let p := fun x : B => if hx : x ∈ range e then j (Classical.choose hx) else 0
  have hpe (y : LabeledUnion.euclidean P) : p (e y) = j y := by
    have hy : e y ∈ range e := mem_range_self y
    dsimp [p]
    rw [dite_eq_left hy]
    exact congrArg j (he.injective (Classical.choose_spec hy))
  have hloc (y : LabeledUnion.euclidean P) :
      let : Nonempty (LabeledUnion.euclidean P) := ⟨y⟩
      let r := (he.toOpenPartialHomeomorph e).symm
      (j ∘ r) =ᶠ[𝓝 (e y)] p := by
    dsimp only
    let : Nonempty (LabeledUnion.euclidean P) := ⟨y⟩
    filter_upwards [he.isOpen_range.mem_nhds (mem_range_self y)] with z hz
    have hz' := he.toOpenPartialHomeomorph_right_inv e hz
    exact (hpe _).symm.trans (congrArg p hz')
  have hps : JointGeometry.Smooth.IsSmoothMap S T p := by
    intro x
    by_cases hx : x ∈ range e
    · obtain ⟨y, rfl⟩ := hx
      let : Nonempty (LabeledUnion.euclidean P) := ⟨y⟩
      have h := hback y
      have hy : (he.toOpenPartialHomeomorph e).symm (e y) = y :=
        he.toOpenPartialHomeomorph_left_inv
      exact SmoothManifolds.manifoldContDiffAt_congr
        (SmoothManifolds.manifoldContDiffAt_comp U.smoothStructure.property.1.1 h
          (hJ.1 ((he.toOpenPartialHomeomorph e).symm (e y)))) (hloc y)
    · have hc : ManifoldSmoothAt S.smoothStructure.val T.smoothStructure.val
          (fun _ : B => (0 : Point n)) x := by
        refine ⟨continuousAt_const, ?_⟩
        intro c _ b _ hx _
        exact ⟨univ, isOpen_univ, mem_univ _, fun _ => (b 0).val,
          contDiffOn_const, EventuallyEq.rfl⟩
      apply SmoothManifolds.manifoldContDiffAt_congr hc
      filter_upwards [hclosed.isOpen_compl.mem_nhds hx] with y hy
      change 0 = (if h : y ∈ range e then j (Classical.choose h) else 0)
      rw [dite_eq_right hy]
  refine ⟨p, ?_, ?_, ?_⟩
  · rw [← range_comp]
    have heq : p ∘ e = j := funext hpe
    rw [heq]
    exact (affineCoordinatesHomeomorph P).surjective.range_comp Subtype.val |>.trans Subtype.range_coe
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
    rw [hpe, hpe] at h
    exact congrArg e (hJ.2.1 h)
  · rintro _ ⟨y, rfl⟩
    refine ⟨hps _, ?_⟩
    let : Nonempty (LabeledUnion.euclidean P) := ⟨y⟩
    let r := (he.toOpenPartialHomeomorph e).symm
    have hr : r (e y) = y := he.toOpenPartialHomeomorph_left_inv
    obtain ⟨c, hc, hyc⟩ := U.smoothStructure.property.1.1 y
    obtain ⟨b, hb, hyb⟩ := S.smoothStructure.property.1.1 (e y)
    have hrec := SmoothManifolds.SubmanifoldRestrictions.immersion_coordinate_recovery
      U T j hJ.1 hJ.2.2.1 y c (euclideanChart n) hc hT hyc (mem_univ _)
    have hf := (hfwd y).2 c hc b hb hyc hyb
    have hx := SmoothManifolds.LocalCoordinateExtension.comp hf hrec
    have hri : ContinuousAt r (e y) := (hback y).1
    have hx' := SmoothManifolds.LocalCoordinateExtension.precomp hx hri hr
    have hagree : (fun z => (b (e (r z))).val) =ᶠ[𝓝 (e y)] (fun z => (b z).val) := by
      filter_upwards [he.isOpen_range.mem_nhds (mem_range_self y)] with z hz
      exact congrArg (fun w => (b w).val) (he.toOpenPartialHomeomorph_right_inv e hz)
    have hx'' := SmoothManifolds.LocalCoordinateExtension.congr hx' hagree
    obtain ⟨V, hV, hyV, F, hF, hFeq⟩ := hx''
    have hpr : (j ∘ r) =ᶠ[𝓝 (e y)] p := hloc y
    apply immersion_of_coordinate_recovery S T hT p (e y) hps b hb hyb
    exact ⟨V, hV, (show p (e y) ∈ V by rw [← hpr.eq_of_nhds]; exact hyV), F, hF,
      (hpr.symm.fun_comp F).trans hFeq⟩


private theorem empty_pure_model {d : ℕ} {X : Type u} [TopologicalSpace X] [IsEmpty X]
    (S : Manifold d .euclidean X) : PureAlgebraicModel S := by
  let P : Set (Point 0) := ∅
  have hPa : isAlgebraic P :=
    ⟨{1}, by ext x; simp [P, _root_.Specs.JointGeometry.RealAffine.zeroLocus]⟩
  have hPn : isNonsingular P := fun x => False.elim x.property
  have hPd (x : P) : localDimension (evalPoint x) = (d : WithBot ℕ∞) := False.elim x.property
  obtain ⟨T, hT, _⟩ := JointGeometry.ChartSmooth.embeddedSmooth (graphs_of_pure_regular hPa hPn hPd)
  let : IsEmpty (LabeledUnion.euclidean P) := ⟨fun x => x.property⟩
  exact ⟨0, P, isCompact_empty, hPa, hPn, hPd, T, hT,
    ⟨⟨Equiv.equivOfIsEmpty _ _, fun x => isEmptyElim x, fun x => isEmptyElim x⟩⟩⟩

private theorem pure_model_of_bordant_end {d n : ℕ} {X : Type} [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] (S : Manifold d .euclidean X)
    {P : Set (Point n)} (hPc : IsCompact P) (hPa : isAlgebraic P) (hPn : isNonsingular P)
    (hPg : IsEmbeddedAnalyticManifoldOfDim (LabeledUnion.euclidean P) d)
    (U : Manifold d .euclidean (LabeledUnion.euclidean P)) (hU : IsGraphSmooth U)
    (hb : Bordism.HasBordism d (Bordism.onePiece S) (Bordism.onePiece U)) : PureAlgebraicModel S := by
  classical
  obtain ⟨W, t, k, A, hW, B, _, hB, ⟨f⟩⟩ := hb
  let : TopologicalSpace W := t
  let : CompactSpace W := hW
  cases k with
  | euclidean =>
    exact ((empty_of_euclidean_bordism f).1.false ((onePieceHomeomorph S).symm (Classical.arbitrary X))).elim
  | halfSpace =>
    let e₀ := leftEndParam f
    let e₁ := leftEndParam (swapEnds f)
    have he₀ := leftEndParam_embedding f
    have he₁ := leftEndParam_embedding (swapEnds f)
    let H := boundaryEndsHomeomorph f
    have heq₀ (x : X) :
        e₀ x = H (.inl ((onePieceHomeomorph S).symm x)) := rfl
    have heq₁ (x : LabeledUnion.euclidean P) :
        e₁ x = H (.inr ((onePieceHomeomorph U).symm x)) :=
      leftEndMap_swap f _
    have hcover (b : JointGeometry.Smooth.boundary A) : b ∈ range e₀ ∨ b ∈ range e₁ := by
      have hr := H.apply_symm_apply b
      cases h : H.symm b with
      | inl x =>
        exact Or.inl ⟨onePieceHomeomorph S x, by
          rw [heq₀, Homeomorph.symm_apply_apply, ← h, hr]⟩
      | inr x =>
        exact Or.inr ⟨onePieceHomeomorph U x, by
          rw [heq₁, Homeomorph.symm_apply_apply, ← h, hr]⟩
    have hdisj : Disjoint (range e₀) (range e₁) := by
      apply disjoint_left.mpr
      rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      rw [heq₁, heq₀] at hy
      cases H.injective hy
    have hcompl : (range e₁)ᶜ = range e₀ := by
      ext x
      exact ⟨fun h => (hcover x).resolve_right h, fun h₀ h₁ => disjoint_left.mp hdisj h₀ h₁⟩
    have hcl : IsClosed (range e₁) := isOpen_compl_iff.mp (hcompl.symm ▸ he₀.isOpen_range)
    let onP := fun b => if b ∈ range e₁ then true else false
    have htag (b) : onP b = true ↔ b ∈ range e₁ := by simp [onP]
    have hfiber : {b | onP b = true} = range e₁ := Set.ext htag
    have hOn : Continuous onP := by
      apply (continuous_bool_rng true).mpr
      change IsClopen {b | onP b = true}
      rw [hfiber]
      exact ⟨hcl, he₁.isOpen_range⟩
    let : CompactSpace P := isCompact_iff_compactSpace.mp hPc
    let : CompactSpace (LabeledUnion.euclidean P) := (affineCoordinatesHomeomorph P).symm.compactSpace
    obtain ⟨T, hT⟩ := JointGeometry.Smooth.euclideanAtlasExists n
    have hJ := graph_inclusion_embedding U hU hPg T hT
    obtain ⟨p, hpP, hpI, hp⟩ := boundary_algebraic_coordinates B T hT U e₁ he₁ hcl
      (leftEnd_parametrization_smooth (swapEnds f))
      (fun [Nonempty (LabeledUnion.euclidean P)] x => leftEndParam_inverse_smooth (swapEnds f) x) hJ
    rw [← hfiber] at hpP hpI
    obtain ⟨n', m', Q, L, R, g, hgL, ⟨V, hV, hg⟩, hRc, hRa, hRn, hRd, E, hE, hEi⟩ :=
      model_of_collared_bordism A B hB P hPc hPa hPn T hT onP hOn p hpP hpI
        (fun b hb => hp b ((htag b).mp hb))
    have hg' (x : X) : (g (e₀ x)).val ∉ L :=
      fun hx => disjoint_left.mp hdisj (mem_range_self x) ((htag _).mp ((hgL _).mp hx))
    let z : X → ↥(Q \ L) := fun x => ⟨(g (e₀ x)).val, (g (e₀ x)).property, hg' x⟩
    have hzi : Function.Injective z := fun x y h =>
      he₀.injective (g.injective (Subtype.ext (congrArg (fun w : ↥(Q \ L) => w.val) h)))
    have hzs : Function.Surjective z := by
      intro y
      let y' : Q := ⟨y.val, y.property.1⟩
      let b := g.symm y'
      have hgb : g b = y' := g.apply_symm_apply y'
      have hbn : b ∉ range e₁ := by
        intro hb
        have hy := (hgL b).mpr ((htag b).mpr hb)
        rw [hgb] at hy
        exact y.property.2 hy
      obtain ⟨x, hx⟩ := (hcover b).resolve_right hbn
      exact ⟨x, Subtype.ext (congrArg (fun w : Q => w.val) ((congrArg g hx).trans hgb))⟩
    have hzc : Continuous z :=
      (continuous_subtype_val.comp (g.continuous.comp he₀.continuous)).subtype_mk _
    let F := (Equiv.ofBijective z ⟨hzi, hzs⟩).toHomeomorphOfContinuousClosed hzc hzc.isClosedMap
    have hF : IsSmoothEmbedding S V (Subtype.val ∘ F) :=
      embedded_open_param S B V hV e₀ he₀ (leftEnd_parametrization_smooth f)
        (leftEndParam_inverse_smooth f) (Subtype.val ∘ g) hg
    obtain ⟨U', hU', hD⟩ := smooth_model_of_slice S V hV F hF E hE hEi hRa hRn hRd
    exact ⟨m', R, hRc, hRa, hRn, hRd, U', hU', hD⟩

open private exists_pointCode from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Bordism

private theorem pure_model_of_closed
    (hrep : JointGeometry.Bordism.Specs.Expected.algebraicRepresentative)
    {d : ℕ} {k : _root_.SmoothManifolds.ModelKind} {X : Type u} [TopologicalSpace X]
    (S : Manifold d k X) (hS : IsClosedManifold S) : PureAlgebraicModel S := by
  let : CompactSpace X := hS.1
  let : T2Space X := S.topologicalManifold.hausdorff
  let : SecondCountableTopology X := S.topologicalManifold.secondCountable
  obtain ⟨S', e, _⟩ := JointGeometry.Smooth.closedEuclidean S hS
  obtain ⟨c, hc⟩ := exists_pointCode X
  let f := Equiv.ofInjective c hc
  let : TopologicalSpace (range c) := TopologicalSpace.induced f.symm inferInstance
  let H : X ≃ₜ range c :=
    ⟨f, continuous_induced_rng.mpr (by
      change Continuous (f.symm ∘ f)
      rw [f.symm_comp_self]
      exact continuous_id), continuous_induced_dom⟩
  obtain ⟨A, h, _⟩ := SmoothManifolds.TransversePreimage.exists_manifold_diffeomorph S' H
  let : CompactSpace (range c) := H.compactSpace
  have hA : IsClosedManifold A := ⟨inferInstance, SmoothManifolds.intrinsicBoundary_euclidean A⟩
  have hmodel : PureAlgebraicModel A := by
    cases isEmpty_or_nonempty (range c) with
    | inl he =>
        let := he
        exact empty_pure_model A
    | inr hn =>
        let := hn
        obtain ⟨n, P, hPc, hPa, hPn, hPg, U, hU, hb⟩ := exists_bordant_algebraic_end hrep A hA
        exact pure_model_of_bordant_end A hPc hPa hPn hPg U hU hb
  obtain ⟨n, P, hPc, hPa, hPn, hPd, T, hT, ⟨g⟩⟩ := hmodel
  refine ⟨n, P, hPc, hPa, hPn, hPd, T, hT,
    ⟨⟨(e.toEquiv.trans h.toEquiv).trans g.toEquiv, ?_, ?_⟩⟩⟩
  · intro x
    exact SmoothManifolds.manifoldContDiffAt_comp A.smoothStructure.property.1.1
      (SmoothManifolds.manifoldContDiffAt_comp (f := (e.toEquiv : X → X)) S'.smoothStructure.property.1.1
        (e.contDiff_toFun x) (h.contDiff_toFun (e.toEquiv x)))
      (g.contDiff_toFun (h.toEquiv (e.toEquiv x)))
  · intro x
    exact SmoothManifolds.manifoldContDiffAt_comp S'.smoothStructure.property.1.1
      (SmoothManifolds.manifoldContDiffAt_comp A.smoothStructure.property.1.1
        (g.contDiff_invFun x) (h.contDiff_invFun (g.toEquiv.symm x)))
      (e.contDiff_invFun (h.toEquiv.symm (g.toEquiv.symm x)))

/-- Conditional on algebraic representatives for unoriented bordism classes,
every compact closed smooth manifold has a nonsingular algebraic model. -/
theorem nonsingularAlgebraicModel_conditional
    (hrep : JointGeometry.Bordism.Specs.Expected.algebraicRepresentative) :
    Specs.nonsingularAlgebraicModel.{u} := by
  intro M hM
  apply smooth_model_of_pieces
  intro i
  exact pure_model_of_closed hrep (M.atlas i) ((JointGeometry.Smooth.finiteManifoldClosed M).mp hM i)

end JointGeometry.AlgebraicModel

universe v8_closure_2f65fb4d5f3d8342_u0
theorem _root_.«JointGeometry».«AlgebraicModel».«nonsingularAlgebraicModel» : _root_.«JointGeometry».«AlgebraicModel».«Specs».«nonsingularAlgebraicModel».{v8_closure_2f65fb4d5f3d8342_u0} :=
  @_root_.«JointGeometry».«AlgebraicModel».«nonsingularAlgebraicModel_conditional».{v8_closure_2f65fb4d5f3d8342_u0} (@_root_.«JointGeometry».«Bordism».«algebraicRepresentative»)
