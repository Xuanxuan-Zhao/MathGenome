import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.ChernNormalization
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.LogClass
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.TriangleThom
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.UnitCircle
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Thom
import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
import Batteries.Tactic.OpenPrivate

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open CategoryTheory HomologicalComplex ComplexShape
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.CohomologyPairs
open P202Specs.UniversalCoefficientsCohomology P202Specs.SmallChainHomology
open Geo0702.CoverComplex.Spec Geo0702.Cohomology.Spec
open Geo0702.Augmentation.Spec (GoodCover CoverGrid)
open Geo0702.CoverComparison.Spec (Tot Extend extendComponent emptyToAbsolute
  ordinaryToNerve singularIso)
open Geo0702.TriangleThom.Spec Geo0702.LogClass.Spec
open Specs.Geo0702.Spin.Lines

namespace Geo0702.ChernNormalization

universe u v

def firstChern : Spec.firstChernType := @Spec.firstChern

private theorem logClassUnique {X : TopCat.{u}} {ι : Type v} [LinearOrder ι]
    {U : OpenCover X ι} (hU : GoodCover U) (M : Comparison U) {L : Presentation U}
    (t : Logarithms L) {a : NerveCochain U 2} (ha : IsDefect t a) {c d : Class X}
    (hc : Represents M a c) (hd : Represents M a d) : c = d := by
  obtain ⟨b, hb, hdb⟩ := Geo0702.LogClass.cocycle hU t
  have hab : a = b := by
    apply Subtype.ext
    funext s
    by_cases hs : (intersection (P := AbsolutePair X) U s).Nonempty
    · obtain ⟨x, hx⟩ := hs
      exact Int.cast_injective (α := ℝ) ((ha s ⟨x, hx⟩).trans (hb s ⟨x, hx⟩).symm)
    · exact (a.property s hs).trans (b.property s hs).symm
  subst b
  obtain ⟨e, -, he⟩ := Geo0702.LogClass.classOfCocycle a hdb M
  exact (he c hc).trans (he d hd).symm

/-- Transfer naturality of the logarithm defect once the Chern normalization
has been established. -/
theorem naturality_of_normalization (hn : Spec.normalizationType.{u,v}) :
    Spec.naturalityType.{u,v} := by
  intro X Y _ _ ι κ _ _ U V hU hV f L N hLN hL hN
  obtain ⟨M⟩ := Geo0702.LogClass.comparison U hU
  obtain ⟨B⟩ := Geo0702.LogClass.comparison V hV
  obtain ⟨t⟩ := Geo0702.LogClass.logarithms hU L
  obtain ⟨s⟩ := Geo0702.LogClass.logarithms hV N
  obtain ⟨a, ha, -⟩ := Geo0702.LogClass.cocycle hU t
  obtain ⟨b, hb, -⟩ := Geo0702.LogClass.cocycle hV s
  exact logClassUnique hU M t ha (hn hU M t ha hL)
    (Geo0702.LogClass.naturalityOfFrameChange hU M B f t s hLN ha hb
      (hn hV B s hb hN))

theorem refinement_of_normalization (hn : Spec.normalizationType.{u,v}) :
    Spec.refinementType.{u,v} := by
  intro X _ ι κ _ _ U V hU hV f hf L N hLN hL hN
  obtain ⟨M⟩ := Geo0702.LogClass.comparison U hU
  obtain ⟨B⟩ := Geo0702.LogClass.comparison V hV
  obtain ⟨t⟩ := Geo0702.LogClass.logarithms hU L
  obtain ⟨s⟩ := Geo0702.LogClass.logarithms hV N
  obtain ⟨a, ha, -⟩ := Geo0702.LogClass.cocycle hU t
  obtain ⟨b, hb, -⟩ := Geo0702.LogClass.cocycle hV s
  exact Geo0702.LogClass.refinement hU M B f hf t s hLN ha hb
    (hn hU M t ha hL) (hn hV B s hb hN)

theorem tensor_of_normalization (hn : Spec.normalizationType.{u,v}) :
    Spec.tensorType.{u,v} := by
  intro X _ ι _ U hU L N P h hL hN hP
  obtain ⟨B⟩ := Geo0702.LogClass.comparison U hU
  obtain ⟨t⟩ := Geo0702.LogClass.logarithms hU L
  obtain ⟨s⟩ := Geo0702.LogClass.logarithms hU N
  obtain ⟨r⟩ := Geo0702.LogClass.logarithms hU P
  obtain ⟨a, ha, -⟩ := Geo0702.LogClass.cocycle hU t
  obtain ⟨b, hb, -⟩ := Geo0702.LogClass.cocycle hU s
  obtain ⟨d, hd, -⟩ := Geo0702.LogClass.cocycle hU r
  exact logClassUnique hU B r hd (hn hU B r hd hP)
    (Geo0702.LogClass.additivity B t s r h hU ha hb hd
      (hn hU B t ha hL) (hn hU B s hb hN))

open private put d_put from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CoverComparison

/-- The sign in the total coboundary of the overlap cochain minus the
edge-discrepancy cochain. Here c is the zero-section cochain and k is
the prism correction. -/
private theorem totalDifference {X : TopCat.{u}} {ι : Type v} [LinearOrder ι]
    {U : OpenCover X ι} (K : CoverGrid (P := AbsolutePair X) U ℤ)
    (a : NerveCochain U 2) (b : C ℤ (AbsolutePair X) U 1 0)
    (m : C ℤ (AbsolutePair X) U 0 1)
    (c : C ℤ (AbsolutePair X) U 0 2) (k : Small ℤ (AbsolutePair X) U 1)
    (hb : horizontal (P := AbsolutePair X) ℤ U 1 0 b = nerveAugmentation ℤ U 2 a)
    (hm : horizontal (P := AbsolutePair X) ℤ U 0 1 m = -vertical (P := AbsolutePair X) ℤ U 1 0 b)
    (hc : vertical (P := AbsolutePair X) ℤ U 0 1 m = c + vertical (P := AbsolutePair X) ℤ U 0 1 (smallAugmentation (P := AbsolutePair X) ℤ U 1 k))
    (hk : horizontal (P := AbsolutePair X) ℤ U 0 1 (smallAugmentation (P := AbsolutePair X) ℤ U 1 k) = 0) :
    (Tot K).d 1 2 (put K 1 0 1 rfl b - put K 0 1 1 rfl m +
      put K 0 1 1 rfl (smallAugmentation (P := AbsolutePair X) ℤ U 1 k)) =
      put K 2 0 2 rfl (nerveAugmentation ℤ U 2 a) - put K 0 2 2 rfl c := by
  simp only [map_add, map_sub, d_put, pow_one, pow_zero, one_smul, neg_one_smul,
    hb, hm, hk, hc, map_neg, map_zero]
  abel

open private compareCycles compareCycles_class compareCycles_value
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CoverComparison

private theorem represents_of_total_boundary {X : TopCat.{u}} {ι : Type v} [LinearOrder ι]
    {U : OpenCover X ι} (B : Comparison U) (a : NerveCochain U 2)
    (ha : nerveD (P := AbsolutePair X) ℤ U 2 a = 0)
    (z : (relativeCochains ℤ ℤ (AbsolutePair X)).cycles 2)
    (c : C ℤ (AbsolutePair X) U 0 2)
    (hc : ∀ t s, (c t).val s =
      relativeSimplexValue (AbsolutePair X) 2 ((relativeCochains ℤ ℤ (AbsolutePair X)).iCycles 2 z) s.val)
    (w : (Tot B.grid).X 1)
    (hw : (Tot B.grid).d 1 2 w =
      put B.grid 2 0 2 rfl (nerveAugmentation ℤ U 2 a) - put B.grid 0 2 2 rfl c) :
    Represents B a (homologyMap (emptyToAbsolute ℤ X) 2
      ((relativeCochains ℤ ℤ (AbsolutePair X)).homologyπ 2 z)) := by
  letI := B.emptyIso
  let K := Tot B.grid
  let N := B.nerve.complex
  let n : N ⟶ K := B.nerve.comparison
  let g : Extend.{0,v,u} N ⟶ Extend.{0,v,u} K := extendMap n embeddingUpNat
  obtain ⟨d, ⟨y, hy, -⟩, -⟩ := Geo0702.LogClass.classOfCocycle a ha B
  let y₀ : N.cycles 2 := (N.extendCyclesIso embeddingUpNat (j := 2) (j' := 2) rfl).hom y
  have hv : B.nerve.coords 2 (N.iCycles 2 y₀) = a := by
    unfold y₀
    rw [← ModuleCat.comp_apply, extendCyclesIso_hom_iCycles]
    exact hy
  let q : K.cycles 2 := compareCycles B.grid B.relative 2 (ULift.up z)
  have hq : K.iCycles 2 q = put B.grid 0 2 2 rfl c := by
    rw [compareCycles_value]
    obtain ⟨c', hc', h⟩ := B.relative.values 2 (ULift.up
      ((relativeCochains ℤ ℤ (AbsolutePair X)).iCycles 2 z))
    have he : c' = c := by
      funext t
      apply Subtype.ext
      funext s
      exact (hc' t s).trans (hc t s).symm
    rw [he] at h
    exact h
  have hny : K.iCycles 2 (cyclesMap n 2 y₀) =
      put B.grid 2 0 2 rfl (nerveAugmentation ℤ U 2 a) := by
    rw [← ModuleCat.comp_apply, cyclesMap_i, ModuleCat.comp_apply]
    exact (B.nerve.values 2 (N.iCycles 2 y₀)).trans (by rw [hv]; rfl)
  have heq : cyclesMap n 2 y₀ = K.toCycles 1 2 w + q := by
    apply (ModuleCat.mono_iff_injective (K.iCycles 2)).mp inferInstance
    rw [hny, map_add, hq,
      show K.iCycles 2 (K.toCycles 1 2 w) = K.d 1 2 w from
        congrArg (fun f => f w) (K.toCycles_i (i := 1) (j := 2)), hw, sub_add_cancel]
  have hh : K.homologyπ 2 (cyclesMap n 2 y₀) = K.homologyπ 2 q := by
    rw [heq, map_add,
      show K.homologyπ 2 (K.toCycles 1 2 w) = 0 from
        congrArg (fun f => f w) (K.toCycles_comp_homologyπ (i := 1) (j := 2)), zero_add]
  refine ⟨y, hy, ?_⟩
  letI := B.nerve.quasiIso
  letI : QuasiIso g := (quasiIso_extendMap_iff n embeddingUpNat).2 B.nerve.quasiIso
  apply (ModuleCat.mono_iff_injective ((asIso (homologyMap g 2)).hom)).mp inferInstance
  apply (ModuleCat.mono_iff_injective
    (K.extendHomologyIso embeddingUpNat (j := 2) (j' := 2) rfl).hom).mp inferInstance
  have hl : (K.extendHomologyIso embeddingUpNat (j := 2) (j' := 2) rfl).hom
        ((asIso (homologyMap g 2)).hom
          ((ordinaryToNerve B.relative B.nerve 2).hom (ULift.up
            (homologyMap (emptyToAbsolute ℤ X) 2
              ((relativeCochains ℤ ℤ (AbsolutePair X)).homologyπ 2 z))))) =
      K.homologyπ 2 q := by
    rw [compareCycles_class B.grid B.relative 2 z]
    unfold ordinaryToNerve
    simp only [Iso.trans_hom, Iso.symm_hom, ModuleCat.comp_apply, Functor.mapIso_inv]
    change (K.extendHomologyIso embeddingUpNat (j := 2) (j' := 2) rfl).hom
      ((asIso (homologyMap g 2)).hom ((asIso (homologyMap g 2)).inv
        ((singularIso B.relative 2).hom (ULift.up
          ((asIso (homologyMap (emptyToAbsolute ℤ X) 2)).inv
            ((asIso (homologyMap (emptyToAbsolute ℤ X) 2)).hom
              ((relativeCochains ℤ ℤ (AbsolutePair X)).homologyπ 2 z))))))) = _
    simp only [Iso.inv_hom_id_apply, Iso.hom_inv_id_apply]
    rfl
  rw [hl, ← hh]
  have hn := extendHomologyIso_hom_naturality n embeddingUpNat
      (j := 2) (j' := 2) rfl
  have hp := homologyπ_extendHomologyIso_hom N embeddingUpNat (j := 2) (j' := 2) rfl
  change K.homologyπ 2 (cyclesMap n 2 y₀) =
    ((homologyMap g 2 ≫ (K.extendHomologyIso embeddingUpNat (j := 2) (j' := 2) rfl).hom)
      ((Extend.{0,v,u} N).homologyπ 2 y))
  dsimp only [g]
  rw [hn]
  have hpy := congrArg (fun f => f y) hp
  change (N.extendHomologyIso embeddingUpNat (j := 2) (j' := 2) rfl).hom
    ((Extend.{0,v,u} N).homologyπ 2 y) = N.homologyπ 2 y₀ at hpy
  rw [ModuleCat.comp_apply, hpy]
  exact (congrArg (fun f => f y₀) (homologyπ_naturality n 2)).symm

section Angles

open P202Specs.Topology P202Specs.Topology.BasicFundamentalGroups
open Specs.Geo0702.Spin.UnitCircle (unitExpValue)
open Geo0702.Spin.UnitCircle (unitExp_add unitExp_kernel)
open Geo0702.WindingThom.Spec
open scoped unitInterval

open private exp_sub from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.LogClass

private theorem exp_int (k : ℤ) : unitExpValue (k : ℝ) = 1 :=
  (unitExp_kernel _).2 ⟨k, rfl⟩

/-- Traverse the three edges with signs +, −, + in face order. -/
private theorem winding_from_angles (e : Pi1 Circle 1 ≃* Multiplicative ℤ)
    (he : IsWindingIso e) (t : Triangle) (φ : Fin 3 → ℝ) (m : Fin 3 → ℤ)
    (A : ∀ i : Fin 3, Path (φ (i.succAbove 0)) (φ (i.succAbove 1) + (m i : ℝ)))
    (hA : ∀ i s, unitExpValue (A i s) = radial (edge t i s)) :
    (e (loopClass (normalizedLoop t))).toAdd = m 0 - m 1 + m 2 := by
  have h₂₀ : φ ((2 : Fin 3).succAbove 0) = φ 0 := congrArg φ (by decide)
  have h₂₁ : φ ((2 : Fin 3).succAbove 1) = φ 1 := congrArg φ (by decide)
  have h₀₀ : φ ((0 : Fin 3).succAbove 0) = φ 1 := congrArg φ (by decide)
  have h₀₁ : φ ((0 : Fin 3).succAbove 1) = φ 2 := congrArg φ (by decide)
  have h₁₀ : φ ((1 : Fin 3).succAbove 0) = φ 0 := congrArg φ (by decide)
  have h₁₁ : φ ((1 : Fin 3).succAbove 1) = φ 2 := congrArg φ (by decide)
  let a : Path (φ 0) (φ 1 + m 2) :=
    (A 2).cast h₂₀.symm (by rw [h₂₁])
  let b : Path (φ 1 + m 2) ((φ 2 + m 0) + m 2) :=
    ((A 0).add (Path.refl (m 2 : ℝ))).cast (by rw [h₀₀]) (by rw [h₀₁])
  let k : ℤ := m 0 + m 2 - m 1
  let c : Path ((φ 2 + m 0) + m 2) (φ 0 + k) :=
    ((A 1).symm.add (Path.refl (k : ℝ))).cast (by
      rw [h₁₁]
      dsimp [k]
      push_cast
      ring) (by rw [h₁₀])
  let p := (a.trans b).trans c
  have hp (s : unitInterval) : unitExpValue (p s) = radial (boundaryLoop t s) := by
    change unitExpValue (((a.trans b).trans c) s) = radial (((edge t 2).trans
      (edge t 0) |>.trans (edge t 1).symm) s)
    simp only [Path.trans_apply]
    split
    · split
      · exact hA 2 _
      · change unitExpValue (A 0 _ + (m 2 : ℝ)) = _
        rw [unitExp_add, exp_int, mul_one]
        exact hA 0 _
    · change unitExpValue (A 1 _ + (k : ℝ)) = _
      rw [unitExp_add, exp_int, mul_one]
      exact hA 1 _
  let L : C(unitInterval, ℝ) :=
    ⟨fun s => p s - φ 0, p.continuous.sub continuous_const⟩
  have hφ : unitExpValue (φ 0) = radial (corner t 0) := by
    simpa only [p.source, (boundaryLoop t).source] using hp 0
  have hL (s : unitInterval) : circleCover (L s) = normalizedLoop t s := by
    change unitExpValue (p s - φ 0) = radial (boundaryLoop t s) / radial (corner t 0)
    rw [exp_sub, hp, hφ]
  have hL0 : L 0 = 0 := by change p 0 - φ 0 = 0; rw [p.source, sub_self]
  have hL1 : L 1 = (k : ℝ) := by change p 1 - φ 0 = _; rw [p.target]; ring
  have hk : (e (loopClass (normalizedLoop t))).toAdd = k :=
    Int.cast_injective (α := ℝ) ((he _ L hL hL0).trans hL1)
  rw [hk]
  dsimp [k]
  ring

/-- Two real arguments of the same unit vector differ by an integer. -/
private theorem integralArgumentDifference {a b : ℝ}
    (h : unitExpValue a = unitExpValue b) : ∃ k : ℤ, (k : ℝ) = a - b := by
  obtain ⟨k, hk⟩ := (unitExp_kernel (a - b)).mp (by rw [exp_sub, h, div_self'])
  exact ⟨k, hk.symm⟩

end Angles

section Boundary

open Convexity
open P202Specs.Topology
open Specs.Geo0702.Spin.UnitCircle (unitExpValue)
open Geo0702.Spin.UnitCircle (unitExp_add unitExp_covering)
open scoped unitInterval

open private unframe_proj chart_frame_inv param_face from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.TriangleThom
open private unitExp_surjective' exp_sub from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.LogClass

variable {M : Type u} [TopologicalSpace M] {ι : Type v}
variable {L : HermitianLine M ι}

local instance (L : HermitianLine M ι) : TopologicalSpace (UnitVectorSpace L) :=
  unitVectorSpaceTopology (K := ℂ) L

private abbrev Δ (n : ℕ) := P202.Cellular.StandardSimplex n

private def unitCoordinate (i : ι) (x : UnitVectorSpace L)
    (hx : x.val.proj ∈ L.baseSet i) : Circle :=
  ⟨(frame L i ⟨x.val, hx⟩).2, mem_sphere_zero_iff_norm.mpr (by
    change ‖(((lineCore L).localTriv i) x.val).2‖ = 1
    rw [FiberBundleCore.localTriv_apply]
    change ‖(L.g i ((lineCore L).indexAt x.val.proj) x.val.proj : ℂ) *
      (show ℂ from x.val.snd)‖ = 1
    rw [norm_mul, Circle.norm_coe, one_mul]
    exact x.property)⟩

private theorem unframe_unit_norm (i : ι) (p : L.baseSet i) (z : Circle) :
    lineLength L (unframe L i (p, (z : ℂ))) = 1 := by
  change ‖(show ℂ from
    (((lineCore L).localTriv i).toOpenPartialHomeomorph.symm ((p : M), (z : ℂ))).snd)‖ = 1
  rw [FiberBundleCore.localTriv_symm_apply]
  change ‖(L.g ((lineCore L).indexAt p.val) i p.val : ℂ) * (z : ℂ)‖ = 1
  rw [norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one]

private def unitUnframe (i : ι) : C(L.baseSet i × Circle, UnitVectorSpace L) := by
  let f : C(L.baseSet i × Circle, Total L) := (unframe L i).comp
    ⟨fun p => (p.1, (p.2 : ℂ)), continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd)⟩
  exact ⟨fun p => ⟨f p, unframe_unit_norm i p.1 p.2⟩, f.continuous.subtype_mk _⟩

private theorem unitUnframe_proj (i : ι) (p : L.baseSet i × Circle) :
    (unitUnframe (L := L) i p).val.proj = p.1.val :=
  unframe_proj i (p.1, (p.2 : ℂ))

private theorem unitUnframe_unitCoordinate (i : ι) (x : UnitVectorSpace L)
    (hx : x.val.proj ∈ L.baseSet i) :
    unitUnframe i (⟨x.val.proj,hx⟩, unitCoordinate i x hx) = x := by
  apply Subtype.ext
  exact chart_frame_inv i ⟨x.val, hx⟩

private theorem unitCoordinate_transition (i j : ι) (x : UnitVectorSpace L)
    (hi : x.val.proj ∈ L.baseSet i) (hj : x.val.proj ∈ L.baseSet j) :
    unitCoordinate i x hi = L.g i j x.val.proj * unitCoordinate j x hj := by
  apply Subtype.ext
  change (((lineCore L).localTriv i) x.val).2 =
    (L.g i j x.val.proj : ℂ) * (((lineCore L).localTriv j) x.val).2
  rw [FiberBundleCore.localTriv_apply, FiberBundleCore.localTriv_apply]
  change (L.g i ((lineCore L).indexAt x.val.proj) x.val.proj : ℂ) *
      (show ℂ from x.val.snd) =
    (L.g i j x.val.proj : ℂ) *
      ((L.g j ((lineCore L).indexAt x.val.proj) x.val.proj : ℂ) * (show ℂ from x.val.snd))
  rw [← mul_assoc]
  exact congrArg (fun z : Circle => (z : ℂ) * (show ℂ from x.val.snd))
    (L.comp i j ((lineCore L).indexAt x.val.proj) x.val.proj hi hj
      ((lineCore L).mem_baseSet_at _)).symm

private def chosenVertex (L : HermitianLine M ι) (x : M) : UnitVectorSpace L :=
  ⟨⟨x, (1 : ℂ)⟩, norm_one⟩

private def vertexAngle (L : HermitianLine M ι) (i : ι) (x : L.baseSet i) : ℝ :=
  (unitExp_surjective' (unitCoordinate i (chosenVertex L x) x.property)).choose

private theorem vertexAngle_exp (i : ι) (x : L.baseSet i) :
    unitExpValue (vertexAngle L i x) = unitCoordinate i (chosenVertex L x) x.property :=
  (unitExp_surjective' _).choose_spec

private def edgePoint (s : SmallSimplexOf L 1) (i : ι) (hi : supported (L.baseSet i) s.val)
    (x : Δ 1) : L.baseSet i := ⟨param s x, hi ⟨x, rfl⟩⟩

private def linearAngle (a b : ℝ) (x : Δ 1) : ℝ :=
  (1 - (StdSimplex.homeomorphI x : ℝ)) * a + (StdSimplex.homeomorphI x : ℝ) * b

private theorem linearAngle_vertex (a b : ℝ) (j : Fin 2) :
    linearAngle a b (StdSimplex.single j) = if j = 0 then a else b := by
  fin_cases j <;> simp [linearAngle, StdSimplex.homeomorphI_single_zero, StdSimplex.homeomorphI_single_one]

private def edgeInChart (s : SmallSimplexOf L 1) (i : ι)
    (hi : supported (L.baseSet i) s.val) : C(Δ 1, UnitVectorSpace L) :=
  let x := edgePoint s i hi
  let A := linearAngle (vertexAngle L i (x (StdSimplex.single 0)))
    (vertexAngle L i (x (StdSimplex.single 1)))
  (unitUnframe i).comp ⟨fun y => (x y, unitExpValue (A y)), by
    apply Continuous.prodMk
    · exact (param s).continuous.subtype_mk _
    · exact unitExp_covering.continuous.comp (by
        unfold A linearAngle
        fun_prop)⟩

private theorem edgeInChart_vertex (s : SmallSimplexOf L 1) (i : ι)
    (hi : supported (L.baseSet i) s.val) (j : Fin 2) :
    edgeInChart s i hi (StdSimplex.single j) = chosenVertex L (param s (StdSimplex.single j)) := by
  let x := edgePoint s i hi
  change unitUnframe (L := L) i (x (StdSimplex.single j),
    unitExpValue (linearAngle (vertexAngle L i (x (StdSimplex.single 0)))
      (vertexAngle L i (x (StdSimplex.single 1))) (StdSimplex.single j))) =
    chosenVertex L (param s (StdSimplex.single j))
  rw [linearAngle_vertex]
  by_cases hj : j = 0
  · subst j
    rw [ite_eq_left rfl, vertexAngle_exp]
    exact unitUnframe_unitCoordinate (L := L) i
      (chosenVertex L (param s (StdSimplex.single 0))) (hi ⟨_, rfl⟩)
  · have hj' : j = 1 := by omega
    subst j
    rw [ite_eq_right hj, vertexAngle_exp]
    exact unitUnframe_unitCoordinate (L := L) i
      (chosenVertex L (param s (StdSimplex.single 1))) (hi ⟨_, rfl⟩)

private def chooseBoundary (L : HermitianLine M ι) : BoundarySections L where
  vertex := chosenVertex L
  vertex_proj _ := rfl
  edge s := edgeInChart s s.property.choose s.property.choose_spec
  edge_proj s x := unitUnframe_proj (L := L) _ _
  edge_vertex s j := edgeInChart_vertex s _ _ j

private def edgeCoordinate (S : BoundarySections L) (s : SmallSimplexOf L 1) (i : ι)
    (hi : supported (L.baseSet i) s.val) : C(Δ 1, Circle) :=
  ⟨fun x => unitCoordinate i (S.edge s x) (by rw [S.edge_proj]; exact (edgePoint s i hi x).property),
    by
      apply Continuous.subtype_mk
      exact continuous_snd.comp ((frame L i).continuous.comp
        ((continuous_subtype_val.comp (S.edge s).continuous).subtype_mk _))⟩

private theorem chosen_edgeCoordinate_vertex (s : SmallSimplexOf L 1) (i : ι)
    (hi : supported (L.baseSet i) s.val) (j : Fin 2) :
    edgeCoordinate (chooseBoundary L) s i hi (StdSimplex.single j) =
      unitExpValue (vertexAngle L i (edgePoint s i hi (StdSimplex.single j))) := by
  rw [vertexAngle_exp]
  unfold edgeCoordinate
  change unitCoordinate i ((chooseBoundary L).edge s (StdSimplex.single j)) _ = _
  congr 1
  exact (chooseBoundary L).edge_vertex s j

private def edgeCoordinatePath (s : SmallSimplexOf L 1) (i : ι)
    (hi : supported (L.baseSet i) s.val) : C(unitInterval, Circle) :=
  (edgeCoordinate (chooseBoundary L) s i hi).comp
    ⟨StdSimplex.homeomorphI.symm, StdSimplex.homeomorphI.symm.continuous⟩

private def edgeLift (s : SmallSimplexOf L 1) (i : ι)
    (hi : supported (L.baseSet i) s.val) : C(unitInterval, ℝ) :=
  unitExp_covering.liftPath (edgeCoordinatePath s i hi)
    (vertexAngle L i (edgePoint s i hi (StdSimplex.single 0))) (by
    change edgeCoordinate (chooseBoundary L) s i hi (StdSimplex.homeomorphI.symm 0) = _
    rw [StdSimplex.homeomorphI_symm_zero]
    exact chosen_edgeCoordinate_vertex s i hi 0)

private theorem edgeLift_exp (s : SmallSimplexOf L 1) (i : ι)
    (hi : supported (L.baseSet i) s.val) (r : unitInterval) :
    unitExpValue (edgeLift s i hi r) = edgeCoordinatePath s i hi r :=
  congrFun (unitExp_covering.liftPath_lifts _ _ _) r

private theorem edgeLift_zero (s : SmallSimplexOf L 1) (i : ι)
    (hi : supported (L.baseSet i) s.val) :
    edgeLift s i hi 0 = vertexAngle L i (edgePoint s i hi (StdSimplex.single 0)) :=
  unitExp_covering.liftPath_zero _ _ _

private def discrepancy (s : SmallSimplexOf L 1) (i : ι)
    (hi : supported (L.baseSet i) s.val) : ℤ :=
  (integralArgumentDifference (a := edgeLift s i hi 1)
    (b := vertexAngle L i (edgePoint s i hi (StdSimplex.single 1))) (by
      rw [edgeLift_exp]
      change edgeCoordinate (chooseBoundary L) s i hi (StdSimplex.homeomorphI.symm 1) = _
      rw [StdSimplex.homeomorphI_symm_one]
      exact chosen_edgeCoordinate_vertex s i hi 1)).choose

private theorem discrepancy_eq (s : SmallSimplexOf L 1) (i : ι)
    (hi : supported (L.baseSet i) s.val) :
    (discrepancy s i hi : ℝ) =
      edgeLift s i hi 1 - vertexAngle L i (edgePoint s i hi (StdSimplex.single 1)) :=
  (Classical.choose_spec (integralArgumentDifference (by
    rw [edgeLift_exp]
    change edgeCoordinate (chooseBoundary L) s i hi (StdSimplex.homeomorphI.symm 1) = _
    rw [StdSimplex.homeomorphI_symm_one]
    exact chosen_edgeCoordinate_vertex s i hi 1)))

private theorem edgeLift_one (s : SmallSimplexOf L 1) (i : ι)
    (hi : supported (L.baseSet i) s.val) :
    edgeLift s i hi 1 =
      vertexAngle L i (edgePoint s i hi (StdSimplex.single 1)) + discrepancy s i hi := by
  rw [discrepancy_eq]
  ring

private abbrev canonicalPresentation (L : HermitianLine M ι) :
    Presentation (lineCover L) := ⟨L, rfl⟩

variable [LinearOrder ι]

private def overlapAngle (t : Logarithms (canonicalPresentation L))
    (i j : ι) (x : M) (hi : x ∈ L.baseSet i) (hj : x ∈ L.baseSet j) : ℤ :=
  (integralArgumentDifference
    (a := t.value i j x + vertexAngle L j ⟨x, hj⟩)
    (b := vertexAngle L i ⟨x, hi⟩) (by
      rw [unitExp_add, vertexAngle_exp, vertexAngle_exp, t.exp_eq i j x hi hj]
      exact (unitCoordinate_transition i j (chosenVertex L x) hi hj).symm)).choose

private theorem overlapAngle_eq (t : Logarithms (canonicalPresentation L))
    (i j : ι) (x : M) (hi : x ∈ L.baseSet i) (hj : x ∈ L.baseSet j) :
    (overlapAngle t i j x hi hj : ℝ) =
      t.value i j x + vertexAngle L j ⟨x, hj⟩ - vertexAngle L i ⟨x, hi⟩ :=
  (Classical.choose_spec (integralArgumentDifference (by
    rw [unitExp_add, vertexAngle_exp, vertexAngle_exp, t.exp_eq i j x hi hj]
    exact (unitCoordinate_transition i j (chosenVertex L x) hi hj).symm)))

private theorem discrepancy_compare (t : Logarithms (canonicalPresentation L))
    (s : SmallSimplexOf L 1) (i j : ι)
    (hi : supported (L.baseSet i) s.val) (hj : supported (L.baseSet j) s.val) :
    let p₀ := StdSimplex.single (0 : Fin 2)
    let p₁ := StdSimplex.single (1 : Fin 2)
    discrepancy s i hi - discrepancy s j hj =
      overlapAngle t i j (param s p₁) (hi ⟨p₁, rfl⟩) (hj ⟨p₁, rfl⟩) -
      overlapAngle t i j (param s p₀) (hi ⟨p₀, rfl⟩) (hj ⟨p₀, rfl⟩) := by
  dsimp only
  let x (r : unitInterval) := param s (StdSimplex.homeomorphI.symm r)
  have hx (r : unitInterval) : x r ∈ L.baseSet i ∩ L.baseSet j :=
    ⟨hi ⟨_, rfl⟩, hj ⟨_, rfl⟩⟩
  let b := overlapAngle t i j (x 0) (hx 0).1 (hx 0).2
  let A (r : unitInterval) := t.value i j (x r) + edgeLift s j hj r - (b : ℝ)
  have hA : Continuous A :=
    (((t.continuousOn i j).comp_continuous
      ((param s).continuous.comp StdSimplex.homeomorphI.symm.continuous) hx).add
        (edgeLift s j hj).continuous).sub continuous_const
  have hA0 : A 0 = edgeLift s i hi 0 := by
    simp only [A, b, overlapAngle_eq, edgeLift_zero, x, StdSimplex.homeomorphI_symm_zero, edgePoint]
    ring
  have hAexp : unitExpValue ∘ A = unitExpValue ∘ edgeLift s i hi := by
    funext r
    change unitExpValue (t.value i j (x r) + edgeLift s j hj r - (b : ℝ)) =
      unitExpValue (edgeLift s i hi r)
    rw [exp_sub, exp_int, div_one, unitExp_add, edgeLift_exp, edgeLift_exp]
    rw [t.exp_eq i j (x r) (hx r).1 (hx r).2]
    change L.g i j (x r) * unitCoordinate j ((chooseBoundary L).edge s
      (StdSimplex.homeomorphI.symm r)) _ =
        unitCoordinate i ((chooseBoundary L).edge s (StdSimplex.homeomorphI.symm r)) _
    rw [unitCoordinate_transition i j]
    rw [(chooseBoundary L).edge_proj]
  have hsame : A = edgeLift s i hi :=
    unitExp_covering.eq_of_comp_eq hA (edgeLift s i hi).continuous hAexp 0 hA0
  apply Int.cast_injective (α := ℝ)
  push_cast
  simp only [discrepancy_eq, edgePoint]
  rw [overlapAngle_eq t i j (param s (StdSimplex.single 1)),
    overlapAngle_eq t i j (param s (StdSimplex.single 0))]
  have h₁ := congrFun hsame 1
  simp only [A, b, overlapAngle_eq, x, StdSimplex.homeomorphI_symm_one,
    StdSimplex.homeomorphI_symm_zero] at h₁
  linarith

open Geo0702.WindingThom.Spec
open P202Specs.SpheresDisks P202Specs.Topology.BasicFundamentalGroups

private theorem radial_of_unit (z : Geo0702.WindingThom.Spec.complexPair.sub) (v : Circle)
    (h : z.val = (v : ℂ)) : radial z = v := by
  apply Subtype.ext
  change z.val / (‖z.val‖ : ℂ) = (v : ℂ)
  rw [h, Circle.norm_coe, Complex.ofReal_one, div_one]

private theorem winding_discrepancy (e : Pi1 Circle 1 ≃* Multiplicative ℤ)
    (he : IsWindingIso e) (s : SmallSimplexOf L 2) (i : ι)
    (hi : supported (L.baseSet i) s.val)
    (f : BaseSimplex (Total L) 2) (hf : Fills (chooseBoundary L) s f)
    (t : Triangle) (ht : ∀ x, ∃ hx : (f x).proj ∈ L.baseSet i,
      t.map x = ((frame L i) ⟨f x, hx⟩).2) :
    (e (loopClass (normalizedLoop t))).toAdd =
      ∑ j : Fin 3, (-1 : ℤ)^j.val * discrepancy (smallFaceOf s j) i (face_supported hi j) := by
  let φ (j : Fin 3) := vertexAngle L i ⟨param s (StdSimplex.single j), hi ⟨_, rfl⟩⟩
  let m (j : Fin 3) := discrepancy (smallFaceOf s j) i (face_supported hi j)
  have vertices (j : Fin 3) (k : Fin 2) :
      vertexAngle L i (edgePoint (smallFaceOf s j) i (face_supported hi j)
        (StdSimplex.single k)) = φ (j.succAbove k) := by
    unfold edgePoint φ
    congr 1
    apply Subtype.ext
    exact (param_face s j _).trans (congrArg (param s) (StdSimplex.map_single _ _))
  let A (j : Fin 3) : Path (φ (j.succAbove 0)) (φ (j.succAbove 1) + (m j : ℝ)) :=
    ⟨edgeLift (smallFaceOf s j) i (face_supported hi j),
      (edgeLift_zero _ _ _).trans (vertices j 0),
      (edgeLift_one _ _ _).trans (by rw [vertices])⟩
  have hA (j : Fin 3) (r : unitInterval) : unitExpValue (A j r) = radial (edge t j r) := by
    change unitExpValue (edgeLift (smallFaceOf s j) i (face_supported hi j) r) = _
    rw [edgeLift_exp (smallFaceOf s j) i (face_supported hi j) r]
    symm
    apply radial_of_unit
    let y : Δ 1 := StdSimplex.homeomorphI.symm r
    have hmem : ((chooseBoundary L).edge (smallFaceOf s j) y).val.proj ∈ L.baseSet i := by
      rw [(chooseBoundary L).edge_proj]
      exact face_supported hi j ⟨y, rfl⟩
    change t.map (faceInclusion j y) =
      ((frame L i) ⟨((chooseBoundary L).edge (smallFaceOf s j) y).val, hmem⟩).2
    obtain ⟨hx, hh⟩ := ht (faceInclusion j y)
    rw [hh]
    exact congrArg (fun x => (frame L i x).2) (Subtype.ext (hf.2 j y))
  rw [winding_from_angles e he t φ m A hA, Fin.sum_univ_three]
  change m 0 - m 1 + m 2 = _
  norm_num
  ring

open private horizontal_apply vertical_apply smallAug_apply nerveAug_apply
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CoverComplex
open P202.SingularChains (simplexEquiv_face faceInclusion_vertex)

private theorem no_simplex_in_empty {n : ℕ} (s : Simplex (TopCat.of M) n)
    (h : supported (∅ : Set M) s) : False :=
  h ⟨StdSimplex.single 0, rfl⟩

private theorem localSupport {p q : ℕ} (t : Tuple ι p)
    (s : LocalSimplex (AbsolutePair (TopCat.of M)) (intersection (lineCover L) t) q)
    (j : Fin (p+1)) : supported (L.baseSet (t j)) s.val :=
  fun _ hx => Set.mem_iInter.mp (s.property hx) j

private def overlapCochain (t : Logarithms (canonicalPresentation L)) :
    C ℤ (AbsolutePair (TopCat.of M)) (lineCover L) 1 0 :=
  fun k => ⟨fun s =>
    let x := StdSimplex.single (0 : Fin 1)
    overlapAngle t (k 0) (k 1) (simplexEquiv _ _ s.val x)
      (localSupport k s 0 ⟨x, rfl⟩) (localSupport k s 1 ⟨x, rfl⟩),
    fun s h => (no_simplex_in_empty s.val h).elim⟩

private def discrepancyCochain (L : HermitianLine M ι) :
    C ℤ (AbsolutePair (TopCat.of M)) (lineCover L) 0 1 :=
  fun k => ⟨fun s => discrepancy ⟨s.val, ⟨k 0, localSupport k s 0⟩⟩ (k 0)
    (localSupport k s 0), fun s h => (no_simplex_in_empty s.val h).elim⟩

private theorem overlapCochain_horizontal (t : Logarithms (canonicalPresentation L))
    (a : NerveCochain (lineCover L) 2) (ha : IsDefect t a) :
    horizontal (P := AbsolutePair (TopCat.of M)) ℤ (lineCover L) 1 0 (overlapCochain t) = nerveAugmentation ℤ (lineCover L) 2 a := by
  funext k
  apply Subtype.ext
  funext s
  rw [horizontal_apply, nerveAug_apply, Fin.sum_univ_three]
  let x := simplexEquiv _ _ s.val (StdSimplex.single (0 : Fin 1))
  have hx : x ∈ intersection (lineCover L) k := s.property ⟨_, rfl⟩
  let h (j : Fin 3) : x ∈ L.baseSet (k j) := Set.mem_iInter.mp hx j
  norm_num only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul,
    show (2 : Fin 3).val = 2 from rfl, neg_one_sq]
  change (overlapAngle t (k 1) (k 2) x (h 1) (h 2) +
    (-1) * overlapAngle t (k 0) (k 2) x (h 0) (h 2) +
    overlapAngle t (k 0) (k 1) x (h 0) (h 1)) = a.val k
  apply Int.cast_injective (α := ℝ)
  push_cast
  rw [overlapAngle_eq, overlapAngle_eq, overlapAngle_eq, ha k ⟨x, hx⟩]
  unfold defect
  ring

private theorem discrepancyCochain_horizontal (t : Logarithms (canonicalPresentation L)) :
    horizontal (P := AbsolutePair (TopCat.of M)) ℤ (lineCover L) 0 1 (discrepancyCochain L) =
      -vertical (P := AbsolutePair (TopCat.of M)) ℤ (lineCover L) 1 0 (overlapCochain t) := by
  funext k
  apply Subtype.ext
  funext s
  change (horizontal (P := AbsolutePair (TopCat.of M)) ℤ (lineCover L) 0 1 (discrepancyCochain L) k).val s =
    -(vertical (P := AbsolutePair (TopCat.of M)) ℤ (lineCover L) 1 0 (overlapCochain t) k).val s
  rw [horizontal_apply, vertical_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul]
  let hi := localSupport k s 0
  let hj := localSupport k s 1
  let z : SmallSimplexOf L 1 := ⟨s.val, ⟨k 0, hi⟩⟩
  let p (j : Fin 2) : Δ 1 := StdSimplex.single j
  have hv (j : Fin 2) : simplexEquiv _ _ (face (n := 0) j s.val)
      (StdSimplex.single 0) = param z (p (j.succAbove 0)) := by
    rw [simplexEquiv_face]
    change (param z) (faceInclusion j (StdSimplex.single 0)) = _
    rw [faceInclusion_vertex]
  let b (x : intersection (P := AbsolutePair (TopCat.of M)) (lineCover L) k) :=
    let hx : (x.val : M) ∈ ⋂ j : Fin 2, L.baseSet (k j) := x.property
    overlapAngle t (k 0) (k 1) x.val (Set.mem_iInter.mp hx 0) (Set.mem_iInter.mp hx 1)
  let c (j : Fin 2) : ℤ := b ⟨param z (p j), s.property ⟨p j, rfl⟩⟩
  have hface (j : Fin 2) :
      b ⟨simplexEquiv _ _ (face (n := 0) j s.val) (StdSimplex.single 0),
        (face_supported s.property j) ⟨_, rfl⟩⟩ = c (j.succAbove 0) :=
    congrArg b (Subtype.ext (hv j))
  change discrepancy z (k 1) hj + (-1) * discrepancy z (k 0) hi =
    -(b ⟨simplexEquiv _ _ (face (n := 0) 0 s.val) (StdSimplex.single 0),
       (face_supported s.property 0) ⟨_, rfl⟩⟩ +
      (-1) * b ⟨simplexEquiv _ _ (face (n := 0) 1 s.val) (StdSimplex.single 0),
       (face_supported s.property 1) ⟨_, rfl⟩⟩)
  rw [hface, hface]
  have h := discrepancy_compare t z (k 0) (k 1) hi hj
  change discrepancy z (k 0) hi - discrepancy z (k 1) hj = c 1 - c 0 at h
  change _ = -(c 1 + (-1) * c 0)
  omega

private theorem discrepancyCochain_vertical (T : Cochain L)
    (hT : (relativeCochains ℤ ℤ (linePair L)).d 2 3 T = 0) (hN : Normalized T) :
    ∃ k : Small ℤ (AbsolutePair (TopCat.of M)) (lineCover L) 1,
      ∀ (i : Tuple ι 0) (s : LocalSimplex (AbsolutePair (TopCat.of M))
        (intersection (lineCover L) i) 2), (vertical (P := AbsolutePair (TopCat.of M)) ℤ (lineCover L) 0 1 (discrepancyCochain L) i).val s =
        value T (zeroSimplex (L := L) ⟨s.val, ⟨i 0, localSupport i s 0⟩⟩) +
        (vertical (P := AbsolutePair (TopCat.of M)) ℤ (lineCover L) 0 1 (smallAugmentation (P := AbsolutePair (TopCat.of M)) ℤ (lineCover L) 1 k) i).val s := by
  obtain ⟨e, he, ht⟩ := Geo0702.TriangleThom.triangleWinding.{u,v}
  obtain ⟨f, k, hf, hw⟩ := ht L (chooseBoundary L) T hT hN
  refine ⟨k, fun i s => ?_⟩
  let z : SmallSimplexOf L 2 := ⟨s.val, ⟨i 0, localSupport i s 0⟩⟩
  obtain ⟨t, ht, -, hzero⟩ := hw z (i 0) (localSupport i s 0)
  have h := winding_discrepancy e he z (i 0) (localSupport i s 0) (f z) (hf z) t ht
  rw [vertical_apply]
  change (∑ j : Fin 3, (-1 : ℤ)^j.val * discrepancy (smallFaceOf z j) (i 0)
    (face_supported (localSupport i s 0) j)) = _
  rw [← h, hzero]
  have hs := (Geo0702.CoverComplex.smallAugmentationLaws ℤ (P := AbsolutePair (TopCat.of M)) (lineCover L) 1).2
  have hh := congrArg (fun (g : Small ℤ (AbsolutePair (TopCat.of M)) (lineCover L) 1 →ₗ[ℤ]
    C ℤ (AbsolutePair (TopCat.of M)) (lineCover L) 0 2) => (g k i).val s) hs
  exact congrArg (value T (zeroSimplex z) + ·) hh.symm

open private relativeValue_pullback from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SmallCochains

private def zeroPair (L : HermitianLine M ι) :
    AbsolutePair (TopCat.of M) ⟶ linePair L :=
  ⟨Spec.zeroSection L, fun _ h => False.elim h⟩

private theorem zeroPair_value (T : Cochain L)
    (s : SmallSimplexOf L 2) :
    relativeSimplexValue (AbsolutePair (TopCat.of M)) 2
      (((relativeCochainFunctor ℤ ℤ).map (zeroPair L).op).f 2 T) s.val =
      value T (zeroSimplex s) := by
  refine (relativeValue_pullback ℤ (zeroPair L) 2 T s.val).trans ?_
  unfold value
  congr 1

private theorem normalizationOnCover (hU : GoodCover (lineCover L))
    (B : Comparison (lineCover L)) (t : Logarithms (canonicalPresentation L))
    (a : NerveCochain (lineCover L) 2) (ha : IsDefect t a)
    (h : ∃ c, Spec.IsComplexThom L c) :
    Represents B a (Spec.firstChern L h) := by
  obtain ⟨T, hT, hN, hc⟩ := Classical.choose_spec h
  let R := relativeCochains ℤ ℤ (linePair L)
  let D := relativeCochains ℤ ℤ (AbsolutePair (TopCat.of M))
  let ψ : R ⟶ D := (relativeCochainFunctor ℤ ℤ).map (zeroPair L).op
  let T₀ : (R.sc 2).moduleCatLeftHomologyData.K :=
    ⟨T, by
      change R.d 2 ((up ℤ).next 2) T = 0
      rw [(up ℤ).next_eq' (by simp : (up ℤ).Rel 2 3)]
      exact hT⟩
  let z₀ : R.cycles 2 := (R.sc 2).moduleCatCyclesIso.inv T₀
  let z : D.cycles 2 := cyclesMap ψ 2 z₀
  have hval : D.iCycles 2 z = ψ.f 2 T := by
    have hz := congrArg (fun f => f z₀) (cyclesMap_i ψ 2)
    change D.iCycles 2 z = ψ.f 2 (R.iCycles 2 z₀) at hz
    rw [hz]
    congr 1
    exact congrArg (fun f => f T₀) (R.sc 2).moduleCatCyclesIso_inv_iCycles
  have hclass : Spec.firstChern L h =
      homologyMap (emptyToAbsolute ℤ (TopCat.of M)) 2 (D.homologyπ 2 z) := by
    unfold Spec.firstChern
    rw [← hc]
    have heq : Spec.representedClass L T hT = R.homologyπ 2 z₀ :=
      P202.UniversalCoefficientsCohomology.cycleClass_eq ℤ R 2 T₀
    rw [heq]
    have hnat := ((P202.CohomologyPairs.long_exact ℤ ℤ).choose_spec.2 _ _ (zeroPair L)).1 2
    have hp := congrArg (fun f => f (R.homologyπ 2 z₀)) hnat
    change Geo0702.Cohomology.Spec.pullback ℤ (Spec.zeroSection L) 2
      (forgetRelative ℤ (linePair L) 2 (R.homologyπ 2 z₀)) =
        homologyMap (emptyToAbsolute ℤ (TopCat.of M)) 2
          (homologyMap ψ 2 (R.homologyπ 2 z₀)) at hp
    rw [hp]
    exact congrArg (fun x => homologyMap (emptyToAbsolute ℤ (TopCat.of M)) 2 x)
      (congrArg (fun f => f z₀) (homologyπ_naturality ψ 2))
  let c : C ℤ (AbsolutePair (TopCat.of M)) (lineCover L) 0 2 :=
    fun i => ⟨fun s => relativeSimplexValue (AbsolutePair (TopCat.of M)) 2 (D.iCycles 2 z) s.val,
      fun s h => (no_simplex_in_empty s.val h).elim⟩
  have hcval (i : Tuple ι 0) (s : LocalSimplex (AbsolutePair (TopCat.of M))
        (intersection (lineCover L) i) 2) :
      (c i).val s = value T (zeroSimplex ⟨s.val, ⟨i 0, localSupport i s 0⟩⟩ : BaseSimplex (Total L) 2) := by
    change relativeSimplexValue (AbsolutePair (TopCat.of M)) 2 (D.iCycles 2 z) s.val = _
    exact (congrArg (fun b => relativeSimplexValue (AbsolutePair (TopCat.of M)) 2 b s.val)
      hval).trans (zeroPair_value T ⟨s.val, ⟨i 0, localSupport i s 0⟩⟩)
  obtain ⟨k, hk⟩ := discrepancyCochain_vertical (L := L) T hT hN
  have hvertical : vertical (P := AbsolutePair (TopCat.of M)) ℤ (lineCover L) 0 1 (discrepancyCochain L) =
      c + vertical (P := AbsolutePair (TopCat.of M)) ℤ (lineCover L) 0 1 (smallAugmentation (P := AbsolutePair (TopCat.of M)) ℤ (lineCover L) 1 k) := by
    funext i
    apply Subtype.ext
    funext s
    change _ = (c i).val s + _
    rw [hcval]
    exact hk i s
  have hhorizontal : horizontal (P := AbsolutePair (TopCat.of M)) ℤ (lineCover L) 0 1 (smallAugmentation (P := AbsolutePair (TopCat.of M)) ℤ (lineCover L) 1 k) = 0 :=
    congrArg (fun f => f k) (Geo0702.CoverComplex.smallAugmentationLaws ℤ (P := AbsolutePair (TopCat.of M)) (lineCover L) 1).1
  obtain ⟨a', ha', hda'⟩ := Geo0702.LogClass.cocycle hU t
  have haa' : a = a' := by
    apply Subtype.ext
    funext i
    by_cases hi : (intersection (P := AbsolutePair (TopCat.of M)) (lineCover L) i).Nonempty
    · obtain ⟨x, hx⟩ := hi
      exact Int.cast_injective (α := ℝ) ((ha i ⟨x,hx⟩).trans (ha' i ⟨x,hx⟩).symm)
    · exact (a.property i hi).trans (a'.property i hi).symm
  subst a'
  rw [hclass]
  exact represents_of_total_boundary B a hda' z c (fun _ _ => rfl) _
    (totalDifference B.grid a (overlapCochain t) (discrepancyCochain L) c k
      (overlapCochain_horizontal t a ha) (discrepancyCochain_horizontal t) hvertical hhorizontal)

end Boundary

theorem normalization : Spec.normalizationType.{u,v} := by
  intro X ι _ U hU B L t a ha h
  obtain ⟨L, hL⟩ := L
  have he : U = lineCover L := by
    cases U
    cases hL
    rfl
  subst U
  exact normalizationOnCover hU B t a ha h

theorem naturality : Spec.naturalityType.{u,v} := naturality_of_normalization normalization
theorem refinement : Spec.refinementType.{u,v} := refinement_of_normalization normalization
theorem tensor : Spec.tensorType.{u,v} := tensor_of_normalization normalization

open private chart_frame_inv from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.TriangleThom

section Thom

open SmoothManifolds.ModelData (Euclidean)
open Geo0702.ThomData.Spec (RealBundleAtlas BundleOrientation IsThomClass
  bundlePair fiberSimplex simplexClass liftedSimplex)
open SmoothManifolds.MetricVolumeResults (wedge_basis_expansion)
open Bundle

/-- Put the complex fibre in the universe required by the real bundle atlas. -/
private def RealFibre {M : Type u} [TopologicalSpace M] {ι : Type v}
    (_L : HermitianLine M ι) (_p : M) := ULift.{u} ℂ

local instance {M : Type u} [TopologicalSpace M] {ι : Type v}
    (L : HermitianLine M ι) (p : M) : AddCommGroup (RealFibre L p) :=
  inferInstanceAs (AddCommGroup (ULift.{u} ℂ))

local instance {M : Type u} [TopologicalSpace M] {ι : Type v}
    (L : HermitianLine M ι) (p : M) : Module ℝ (RealFibre L p) :=
  inferInstanceAs (Module ℝ (ULift.{u} ℂ))

private abbrev RealTotal {M : Type u} [TopologicalSpace M] {ι : Type v}
    (L : HermitianLine M ι) :=
  Bundle.TotalSpace (Euclidean 2) (RealFibre L)

variable {M : Type u} [TopologicalSpace M] {ι : Type v} (L : HermitianLine M ι)

private def complexTotalEquiv : RealTotal L ≃ Total L where
  toFun z := ⟨z.proj, (show ULift.{u} ℂ from z.snd).down⟩
  invFun z := ⟨z.proj, ULift.up z.snd⟩
  left_inv _ := rfl
  right_inv _ := rfl

local instance (L : HermitianLine M ι) : TopologicalSpace (RealTotal L) :=
  TopologicalSpace.induced (complexTotalEquiv L) inferInstance

private def complexTotalHomeomorph : RealTotal L ≃ₜ Total L :=
  (complexTotalEquiv L).toHomeomorphOfIsInducing ⟨rfl⟩

private def realChart (i : ι) : Trivialization (Euclidean 2)
    (TotalSpace.proj (F := Euclidean 2) (E := (RealFibre L))) :=
  let t := ((lineCore L).localTriv i).transFiberHomeomorph
    Complex.basisOneI.equivFun.toContinuousLinearEquiv.toHomeomorph
  { toOpenPartialHomeomorph := (complexTotalHomeomorph L).transOpenPartialHomeomorph
      t.toOpenPartialHomeomorph
    baseSet := L.baseSet i
    open_baseSet := L.isOpen_baseSet i
    source_eq := by
      change (complexTotalHomeomorph L) ⁻¹' t.source = _
      rw [t.source_eq]
      rfl
    target_eq := t.target_eq
    proj_toFun := fun z h => t.proj_toFun ((complexTotalHomeomorph L) z) h }

private def realAtlas : RealBundleAtlas 2 ι (RealFibre L) where
  trivialization := realChart L
  covers := L.covers
  linear i := ⟨fun x hx => by
    let Z := lineVectorCore L
    let e := Z.coordChange (Z.indexAt x) i x
    let f := Complex.basisOneI.equivFun.toLinearMap.comp
      ((e.restrictScalars ℝ).toLinearMap.comp (ULift.moduleEquiv : ULift.{u} ℂ ≃ₗ[ℝ] ℂ).toLinearMap)
    exact f.isLinear⟩
  zero_continuous := continuous_induced_rng.mpr (Spec.zeroSection L).hom.continuous

private def planePairIso : bundlePair (realAtlas L) ≅ linePair L :=
  P202.ThomClass.pairIsoOfHomeomorph _ _ (complexTotalHomeomorph L) (by
    rintro ⟨p, ⟨v⟩⟩
    constructor
    · intro h hz
      exact h ⟨p, by change v = 0 at hz; subst v; rfl⟩
    · intro h ⟨q, hq⟩
      have hqp : q = p := congrArg TotalSpace.proj hq
      subst q
      exact h (congrArg (fun w : RealFibre L p => (show ULift.{u} ℂ from w).down) (TotalSpace.mk_injective p hq).symm))

private theorem chartCoordinates (i : ι) (p : L.baseSet i) (v : ULift.{u} ℂ) :
    (realAtlas L).fiberCoordinates i p.val p.property (show RealFibre L p.val from v) =
      Complex.basisOneI.equivFun (rotation (L.g i ((lineCore L).indexAt p.val) p.val) v.down) :=
  rfl

open SmoothManifolds.OrientationData (IsPositive)

private theorem wedge_ne_zero {V : Type u} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis (Fin 2) ℝ V) : exteriorPower.ιMulti ℝ 2 b ≠ 0 := by
  intro h
  have he := congrArg (exteriorPower.alternatingMapLinearEquiv b.det) h
  rw [map_zero, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    Module.Basis.det_self] at he
  exact one_ne_zero he

private def basisRay {V : Type u} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis (Fin 2) ℝ V) : Module.Ray ℝ (⋀[ℝ]^2 V) :=
  rayOfNeZero ℝ (exteriorPower.ιMulti ℝ 2 b) (wedge_ne_zero b)

private theorem wedge_rotation (g : Circle) :
    exteriorPower.ιMulti ℝ 2 (Complex.basisOneI.map (rotation g).toLinearEquiv) =
      exteriorPower.ιMulti ℝ 2 Complex.basisOneI := by
  rw [wedge_basis_expansion Complex.basisOneI]
  have h := (Geo0702.Spin.Lines.complexOrientationInvariant g).1
  have he : Complex.basisOneI.det
      (Complex.basisOneI.map (rotation g).toLinearEquiv) = 1 := by
    rw [show (⇑(Complex.basisOneI.map (rotation g).toLinearEquiv)) =
        ((rotation g).toLinearEquiv.toLinearMap : ℂ → ℂ) ∘ Complex.basisOneI from rfl,
      Module.Basis.det_comp, Module.Basis.det_self, mul_one]
    exact h
  rw [he, one_smul]

private abbrev planeBasis := Complex.basisOneI.map
  (ULift.moduleEquiv : ULift.{u} ℂ ≃ₗ[ℝ] ℂ).symm

private def complexPlaneOrientation : BundleOrientation (realAtlas L) := by
  refine ⟨fun _ => basisRay planeBasis.{u}, fun i => ?_⟩
  let e (p : (realAtlas L).baseSet i) :=
    (realAtlas L).fiberCoordinates i p.val p.property
  let D (p : (realAtlas L).baseSet i) :=
    LinearEquiv.ofBijective (exteriorPower.map 2 (e p).toLinearMap)
      ⟨exteriorPower.map_injective_field (e p).injective,
        exteriorPower.map_surjective (e p).surjective⟩
  change IsLocallyConstant (fun p => Module.Ray.map (D p) (basisRay planeBasis.{u}))
  have hconst (p : (realAtlas L).baseSet i) :
      Module.Ray.map (D p) (basisRay planeBasis.{u}) =
        basisRay (Complex.basisOneI.map Complex.basisOneI.equivFun) := by
    rw [basisRay, Module.Ray.map_apply]
    have hD : D p (exteriorPower.ιMulti ℝ 2 planeBasis.{u}) =
        exteriorPower.map 2 Complex.basisOneI.equivFun.toLinearMap
          (exteriorPower.ιMulti ℝ 2
            (Complex.basisOneI.map (rotation
              (L.g i ((lineCore L).indexAt p.val) p.val)).toLinearEquiv)) := by
      change exteriorPower.map 2 (e p).toLinearMap _ = _
      rw [exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti]
      rfl
    have hEq := hD.trans (congrArg
      (exteriorPower.map 2 Complex.basisOneI.equivFun.toLinearMap) (wedge_rotation _))
    rw [exteriorPower.map_apply_ιMulti] at hEq
    unfold basisRay
    exact (ray_eq_iff _ _).2 (hEq ▸ SameRay.rfl)
  simp_rw [hconst]
  exact IsLocallyConstant.const _

open Geo0702.FibreGenerator.Spec (InteriorWeights fibrePair enclosingSimplex linearPairMap)
open P202.ComplexProjectiveRing (positiveRealLocalSimplex)
open P202Specs.ComplexProjectiveRing (positiveSimplexCoordinates)
open private liftPair liftPairMap liftPairMap_id liftPairMap_comp liftPairHomotopy
  transportedSimplex evaluate_simplexClass relativeEvaluation_pullback relativePullback_comp
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Thom
open private standardSimplexHomotopy positiveLinear_homotopy enclosingSimplex_comp
  equalInteriorWeights from MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.FibreGenerator
open private unframe_nonzero from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.TriangleThom

private abbrev fibreModel := liftPair.{u} (fibrePair ℂ)

private def includeFibre (i : ι) (p : L.baseSet i) : fibreModel.{u} ⟶ linePair L where
  map := TopCat.ofHom ((unframe L i).comp ⟨fun x => (p, x.down),
    continuous_const.prodMk continuous_uliftDown⟩)
  mapsTo := fun x hx => unframe_nonzero i p x.down hx

private def chartTriangle (i : ι) (p : L.baseSet i) (a : InteriorWeights 2) :
    liftedSimplex.{u} 2 ⟶ linePair L :=
  liftPairMap (enclosingSimplex Complex.basisOneI a) ≫ includeFibre L i p

private def frameRotation (i : ι) (p : M) : ULift.{u} ℂ ≃ₗ[ℝ] ℂ :=
  (ULift.moduleEquiv : ULift.{u} ℂ ≃ₗ[ℝ] ℂ).trans
    (rotation (L.g i ((lineCore L).indexAt p) p)).toLinearEquiv

private theorem fibre_in_chart (i : ι) (p : L.baseSet i)
    (b : Module.Basis (Fin 2) ℝ ((RealFibre L) p.val)) :
    fiberSimplex (realAtlas L) p.val b ≫ (planePairIso L).hom =
      liftPairMap (positiveRealLocalSimplex 2 ≫
        linearPairMap (b.map (show RealFibre L p.val ≃ₗ[ℝ] ℂ from frameRotation L i p.val)).equivFun.symm) ≫ includeFibre L i p := by
  apply PairMap.ext
  apply TopCat.ext
  intro x
  let z : Total L := ⟨p.val, (show ULift.{u} ℂ from b.equivFun.symm (positiveSimplexCoordinates 2 x.down)).down⟩
  have hz := chart_frame_inv (L := L) i ⟨z, p.property⟩
  exact hz.symm

private theorem positive_basis_orientation (b : Module.Basis (Fin 2) ℝ ℂ)
    (hb : IsPositive (basisRay Complex.basisOneI) (exteriorPower.ιMulti ℝ 2 b)) :
    b.orientation = Complex.basisOneI.orientation := by
  apply Eq.symm
  apply (Complex.basisOneI.orientation_eq_iff_det_pos b).mpr
  obtain ⟨hn, hr⟩ := hb
  have h := (ray_eq_iff _ _).1 hr
  obtain ⟨r, hr, h⟩ := h.exists_pos_right hn (wedge_ne_zero Complex.basisOneI)
  rw [wedge_basis_expansion Complex.basisOneI] at h
  have he : Complex.basisOneI.det b = r :=
    (smul_left_injective ℝ (wedge_ne_zero Complex.basisOneI)) h
  exact he.symm ▸ hr

private theorem positive_basis_in_frame (i : ι) (p : M)
    (b : Module.Basis (Fin 2) ℝ ((RealFibre L) p))
    (hb : IsPositive ((complexPlaneOrientation L).val p) (exteriorPower.ιMulti ℝ 2 b)) :
    (b.map (show RealFibre L p ≃ₗ[ℝ] ℂ from frameRotation L i p)).orientation = Complex.basisOneI.orientation := by
  let e : RealFibre L p ≃ₗ[ℝ] ℂ := ULift.moduleEquiv
  let D := LinearEquiv.ofBijective (exteriorPower.map 2 e.toLinearMap)
    ⟨exteriorPower.map_injective_field e.injective, exteriorPower.map_surjective e.surjective⟩
  obtain ⟨hn, hr⟩ := hb
  have hh : IsPositive (basisRay Complex.basisOneI) (exteriorPower.ιMulti ℝ 2 (b.map e)) := by
    have hD : D (exteriorPower.ιMulti ℝ 2 b) = exteriorPower.ιMulti ℝ 2 (b.map e) :=
      exteriorPower.map_apply_ιMulti _ _
    refine ⟨hD ▸ D.map_ne_zero_iff.mpr hn, ?_⟩
    have hh : rayOfNeZero ℝ (exteriorPower.ιMulti ℝ 2 (b.map e))
        (hD ▸ D.map_ne_zero_iff.mpr hn) =
        Module.Ray.map D (rayOfNeZero ℝ _ hn) := by
      rw [Module.Ray.map_apply]
      apply (ray_eq_iff _ _).2
      rw [hD]
    rw [hh, hr]
    change Module.Ray.map D (basisRay planeBasis.{u}) = _
    unfold basisRay
    rw [Module.Ray.map_apply]
    apply (ray_eq_iff _ _).2
    have he : D (exteriorPower.ιMulti ℝ 2 planeBasis.{u}) =
        exteriorPower.ιMulti ℝ 2 Complex.basisOneI := by
      change exteriorPower.map 2 e.toLinearMap _ = _
      rw [exteriorPower.map_apply_ιMulti]
      rfl
    exact he.symm ▸ SameRay.rfl
  have h := positive_basis_orientation (b.map e) hh
  change ((b.map e).map (rotation (L.g i ((lineCore L).indexAt p) p)).toLinearEquiv).orientation = _
  rw [Module.Basis.orientation_map, h]
  exact (Geo0702.Spin.Lines.complexOrientationInvariant _).2

/-- The enclosing triangle represents the positive fibre generator of the real atlas. -/
private theorem chartTriangle_homology (i : ι) (p : L.baseSet i)
    (a : InteriorWeights 2) (b : Module.Basis (Fin 2) ℝ ((RealFibre L) p.val))
    (hb : IsPositive ((complexPlaneOrientation L).val p.val) (exteriorPower.ιMulti ℝ 2 b)) :
    (relativeHomologyFunctor ℤ ℤ 2).map (fiberSimplex (realAtlas L) p.val b ≫
      (planePairIso L).hom) =
      (relativeHomologyFunctor ℤ ℤ 2).map (chartTriangle L i p a) := by
  let c := b.map (show RealFibre L p.val ≃ₗ[ℝ] ℂ from frameRotation L i p.val)
  let e : ℂ ≃ₗ[ℝ] ℂ := Complex.basisOneI.equivFun.trans c.equivFun.symm
  have hce : Complex.basisOneI.map e = c := by
    ext j : 1
    apply c.equivFun.injective
    change c.equivFun (c.equivFun.symm (Complex.basisOneI.equivFun (Complex.basisOneI j))) = _
    rw [LinearEquiv.apply_symm_apply]
    funext k
    rw [Complex.basisOneI.equivFun_self, c.equivFun_self]
  have he := (Complex.basisOneI.orientation_comp_linearEquiv_eq_iff_det_pos e).mp
    (by rw [hce]; exact positive_basis_in_frame L i p.val b hb)
  obtain ⟨H⟩ := positiveLinear_homotopy (by decide : 0 < 2) Complex.basisOneI e he
  let F := relativeHomologyFunctor ℤ ℤ 2
  have hpos : F.map (liftPairMap.{u} (positiveRealLocalSimplex 2 ≫ linearPairMap c.equivFun.symm)) =
      F.map (liftPairMap.{u} (enclosingSimplex c a)) :=
    (P202.PrismHomotopy.relativeHomology ℤ ℤ
      (liftPairHomotopy.{u} (standardSimplexHomotopy c a)) 2).1
  have hrot : F.map (liftPairMap.{u} (linearPairMap e)) =
      𝟙 (F.obj fibreModel.{u}) := by
    rw [← (P202.PrismHomotopy.relativeHomology ℤ ℤ (liftPairHomotopy.{u} H) 2).1,
      liftPairMap_id, F.map_id]
  change F.map _ = F.map _
  rw [fibre_in_chart, chartTriangle, F.map_comp, F.map_comp, hpos]
  have hc : enclosingSimplex c a = enclosingSimplex Complex.basisOneI a ≫ linearPairMap e := by
    rw [enclosingSimplex_comp, hce]
  rw [hc, liftPairMap_comp, F.map_comp, hrot, Category.comp_id]

private theorem chartTriangle_value (i : ι) (p : L.baseSet i) (a : InteriorWeights 2)
    (z : (relativeCochains ℤ ℤ (linePair L)).cycles 2) :
    relativeEval ℤ (linePair L) 2 ((relativeCochains ℤ ℤ (linePair L)).homologyπ 2 z)
      ((relativeHomologyFunctor ℤ ℤ 2).map (chartTriangle L i p a) (simplexClass ℤ 2)) =
    value ((relativeCochains ℤ ℤ (linePair L)).iCycles 2 z)
      ((unframe L i).comp ⟨fun x => (p, (enclosingSimplex Complex.basisOneI a).map x),
        continuous_const.prodMk (enclosingSimplex Complex.basisOneI a).map.hom.continuous⟩) :=
  evaluate_simplexClass ℤ 2 (chartTriangle L i p a) z

private theorem eval_fibre_in_chart (i : ι) (p : L.baseSet i) (a : InteriorWeights 2)
    (b : Module.Basis (Fin 2) ℝ (RealFibre L p.val))
    (hb : IsPositive ((complexPlaneOrientation L).val p.val) (exteriorPower.ιMulti ℝ 2 b))
    (z : (relativeCochains ℤ ℤ (linePair L)).cycles 2) :
    relativeEval ℤ (bundlePair (realAtlas L)) 2
        (relativePullback ℤ (planePairIso L).hom 2
          ((relativeCochains ℤ ℤ (linePair L)).homologyπ 2 z))
        ((relativeHomologyFunctor ℤ ℤ 2).map (fiberSimplex (realAtlas L) p.val b)
          (simplexClass ℤ 2)) =
      value ((relativeCochains ℤ ℤ (linePair L)).iCycles 2 z)
        ((unframe L i).comp ⟨fun x => (p, (enclosingSimplex Complex.basisOneI a).map x),
          continuous_const.prodMk (enclosingSimplex Complex.basisOneI a).map.hom.continuous⟩) := by
  let F := relativeHomologyFunctor ℤ ℤ (2 : ℤ)
  let f := fiberSimplex (realAtlas L) p.val b
  let g := (planePairIso L).hom
  let c := (relativeCochains ℤ ℤ (linePair L)).homologyπ 2 z
  refine (relativeEvaluation_pullback ℤ g 2 c (F.map f (simplexClass ℤ 2))).trans ?_
  have h := congrArg (fun m => m (simplexClass ℤ 2)) (chartTriangle_homology L i p a b hb)
  change F.map (f ≫ g) (simplexClass ℤ 2) =
    F.map (chartTriangle L i p a) (simplexClass ℤ 2) at h
  rw [F.map_comp, ModuleCat.comp_apply] at h
  change relativeEval ℤ (linePair L) 2 c (F.map g (F.map f (simplexClass ℤ 2))) = _
  rw [h]
  exact chartTriangle_value L i p a z

/-- Identify normalization in unitary frames with the real Thom normalization. -/
private theorem isComplexThom_iff (c : Geo0702.Cohomology.Spec.Relative ℤ (linePair L) 2) :
    Spec.IsComplexThom L c ↔
      IsThomClass ℤ (realAtlas L) (by decide : 0 < 2) (complexPlaneOrientation L)
        (relativePullback ℤ (planePairIso L).hom 2 c) := by
  let R := relativeCochains ℤ ℤ (linePair L)
  have hcyc (z : R.cycles 2) : R.d 2 3 (R.iCycles 2 z) = 0 :=
    congrArg (fun f => f z) (R.iCycles_d 2 3)
  have hrep (z : R.cycles 2) : Spec.representedClass L (R.iCycles 2 z) (hcyc z) =
      R.homologyπ 2 z := by
    rw [Spec.representedClass, P202.UniversalCoefficientsCohomology.cycleClass_eq]
    congr 1
    apply (ModuleCat.mono_iff_injective (R.iCycles 2)).mp inferInstance
    let y : (R.sc 2).moduleCatLeftHomologyData.K := ⟨R.iCycles 2 z, by
      change R.d 2 ((up ℤ).next 2) (R.iCycles 2 z) = 0
      rw [(up ℤ).next_eq' (by simp : (up ℤ).Rel 2 3)]
      exact hcyc z⟩
    exact congrArg (fun f => f y) (R.sc 2).moduleCatCyclesIso_inv_iCycles
  constructor
  · rintro ⟨T, hT, hN, rfl⟩ p b hb
    let z : R.cycles 2 := R.cyclesMk T 3 ((up ℤ).next_eq' (by simp)) hT
    have hz : R.iCycles 2 z = T := R.i_cyclesMk T 3 _ hT
    have ht : Spec.representedClass L T hT = R.homologyπ 2 z := by
      rw [← hrep z]
      have EQ (a b : Cochain L) (h : a = b)
          (ha : R.d 2 3 a = 0) (hb : R.d 2 3 b = 0) :
          Spec.representedClass L a ha = Spec.representedClass L b hb := by
        subst b
        rfl
      exact EQ _ _ hz.symm _ _
    obtain ⟨i, hi⟩ := L.covers p
    let a := equalInteriorWeights 2
    rw [ht]
    refine (eval_fibre_in_chart L i ⟨p, hi⟩ a b hb z).trans ?_
    rw [hz]
    exact hN i ⟨p, hi⟩ a
  · intro hc
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (R.homologyπ 2)).mp inferInstance c
    refine ⟨R.iCycles 2 z, hcyc z, ?_, hrep z⟩
    intro i p a
    have hb : IsPositive ((complexPlaneOrientation L).val p.val)
        (exteriorPower.ιMulti ℝ 2 planeBasis.{u}) :=
      ⟨wedge_ne_zero planeBasis.{u}, rfl⟩
    have h := hc p.val planeBasis.{u} hb
    exact (eval_fibre_in_chart L i p a planeBasis.{u} hb z).symm.trans h

private theorem pullback_identity (P : Pair.{u}) (c : Geo0702.Cohomology.Spec.Relative ℤ P 2) :
    relativePullback ℤ (𝟙 P) 2 c = c := by
  let F := relativeCohomologyFunctor ℤ ℤ (2 : ℤ)
  have h : F.map (𝟙 P).op = 𝟙 (F.obj (.op P)) := by
    rw [op_id]
    exact F.map_id _
  exact congrArg (fun f => f c) h

theorem thomExistence : Spec.thomExistenceType.{u,v} := by
  intro M _ ι _ L _
  obtain ⟨T, hT, huniq⟩ := Geo0702.Thom.thomClass_existsUnique ℤ (realAtlas L)
    (by decide : 0 < 2) (complexPlaneOrientation L)
  let C := relativePullback ℤ (planePairIso L).inv 2 T
  have hback : relativePullback ℤ (planePairIso L).hom 2 C = T := by
    rw [relativePullback_comp, Iso.hom_inv_id]
    exact pullback_identity _ _
  refine ⟨C, (isComplexThom_iff L C).2 (hback.symm ▸ hT), fun C' hC' => ?_⟩
  have h := huniq _ ((isComplexThom_iff L C').1 hC')
  have he := congrArg (relativePullback ℤ (planePairIso L).inv 2) h
  rw [relativePullback_comp, Iso.inv_hom_id] at he
  exact (pullback_identity _ _).symm.trans he

end Thom
end Geo0702.ChernNormalization
