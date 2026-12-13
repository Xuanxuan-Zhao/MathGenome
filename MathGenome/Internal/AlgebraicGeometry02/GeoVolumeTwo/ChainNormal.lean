import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ChainNormal
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ChainFan
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.CurveDegree
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ContractingLinearSystem
import Batteries.Tactic.OpenPrivate

noncomputable section
open AlgebraicGeometry CategoryTheory SchemeFoundations
open scoped AlgebraicGeometry
open SchemeFoundations.LineBundles (unit nonvanishing tensorSection IsLineBundle restrictSection)
open Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts)
open Specs.SchemeFoundations.RepresentableProjectivePoints (Tuple IsUniversal HasChartCoordinates)
open Specs.SchemeFoundations.ProjTwistingLine (restrictModule)

namespace GeoVolumeTwo.ChainNormal
open Chain Toric
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

lemma axisFrame {A : Type u} [CommRing A] [IsDomain A] {b : A} (hb : b ≠ 0) :
    AxisFrame b := by
  let I : Ideal A := Ideal.span {b}
  let v : I := ⟨b, Ideal.mem_span_singleton_self b⟩
  let e := I.toCotangent v
  change Function.Bijective (fun x : A ⧸ I => x • e)
  constructor
  · intro x y h
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
    change x • e = y • e at h
    have hz : I.toCotangent ((x-y) • v) = 0 := by
      rw [map_smul, sub_smul]; exact sub_eq_zero.mpr h
    have hm := (I.toCotangent_eq_zero _).mp hz
    change (x-y)*b ∈ (Ideal.span {b} : Ideal A)^2 at hm
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, sq] at hm
    obtain ⟨z,hz'⟩ := hm
    apply Ideal.Quotient.eq.mpr
    apply Ideal.mem_span_singleton.mpr
    exact ⟨z, mul_right_cancel₀ hb (hz'.trans (by ring))⟩
  · intro x
    obtain ⟨w,rfl⟩ := I.toCotangent_surjective x
    obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp w.property
    refine ⟨Ideal.Quotient.mk I z, ?_⟩
    change z • I.toCotangent v = _
    rw [← map_smul]
    exact congrArg I.toCotangent (Subtype.ext ((mul_comm z b).trans hz.symm))

variable (k : Type u) [Field k]

lemma changeOfFrame (i : ℕ) :
    AxisChange (ChainFan.coords k i) (ChainFan.coords k (i+1)) 2 := by
  let c := ChainFan.coords k i
  let d := ChainFan.coords k (i+1)
  let : IsDomain (U k i) := c.e.symm.injective.isDomain c.e.symm.toRingHom
  let : IsDomain (U k (i+1)) := d.e.symm.injective.isDomain d.e.symm.toRingHom
  have h := ChainFan.adjacentLines k i
  simp only [ChainFan.equation, Nat.succ_ne_self, ↓reduceIte] at h
  let l : plane.{u} i ∩ plane (i+1) ⊆ plane i := Set.inter_subset_left
  let g : plane.{u} i ∩ plane (i+1) ⊆ plane (i+1) := Set.inter_subset_right
  obtain ⟨hu,he⟩ := ChainFan.transition k l g
  rw [map_mul,map_pow] at he
  refine ⟨axisFrame (c.e.map_ne_zero_iff.mpr (MvPolynomial.X_ne_zero _)),
    axisFrame (d.e.map_ne_zero_iff.mpr (MvPolynomial.X_ne_zero _)), h.1,h.2,hu,he,?_⟩
  let I : Ideal _ := Ideal.span {restrictRing k l c.b}
  let v : I := ⟨restrictRing k l c.b, Ideal.mem_span_singleton_self _⟩
  have ha : restrictRing k g d.a ∈ I := by
    rw [show restrictRing k g d.a = _ from he]
    exact I.mul_mem_left _ v.property
  refine ⟨ha,?_⟩
  rw [← map_smul]
  exact congrArg I.toCotangent (Subtype.ext he)

open private tensorSection_smul from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private projectiveLine_proper from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveLineDegreeAndTwists
open private euler_congr from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SurfaceRiemannRoch
open private χ from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.CurveDegree

private lemma idCoord {X : Scheme.{u}} {M : X.Modules} {U V : X.Opens}
    (a : Γ(X,U)) (s t : Γ(M,⊤)) (h : V = U)
    (he : restrictModule (show V ≤ ⊤ from le_top) t =
      Scheme.Hom.appLE (𝟙 X) U V h.le a • restrictModule (show V ≤ ⊤ from le_top) s) :
    restrictModule (show U ≤ ⊤ from le_top) t =
      a • restrictModule (show U ≤ ⊤ from le_top) s := by
  subst V
  erw [Scheme.Hom.appLE_eq_app, Scheme.Hom.id_app] at he
  exact he

lemma squareFrames (C : StandardCharts (Spec (.of k)) 1)
    (q : Tuple (projectiveSpace (Spec (.of k)) 1).left 1)
    (hc : HasChartCoordinates C q (𝟙 _)) :
    MatchingFrames C (LineBundles.tensorLineBundle q.line q.line) 2 := by
  let s := q.sectionAt
  let M := q.line.val
  refine ⟨fun j => tensorSection M M ⊤ (s j) (s j), fun j => ?_, ?_⟩
  · exact (LineBundles.nonvanishing_tensor q.line.property q.line.property (s j) (s j)).trans
      (Eq.trans (inf_idem _) (hc j).choose)
  · obtain ⟨h,he⟩ := hc 0
    have ht := idCoord (C.coord 0 1) (s 0) (s 1) h (he 1)
    change restrictSection (homOfLE (show C.opens 0 ≤ ⊤ from le_top))
        (tensorSection M M ⊤ (s 1) (s 1)) =
      C.coord 0 1 ^ 2 • restrictSection (homOfLE (show C.opens 0 ≤ ⊤ from le_top))
        (tensorSection M M ⊤ (s 0) (s 0))
    erw [LineBundles.restrictSection_tensorSection, LineBundles.restrictSection_tensorSection]
    change restrictSection (homOfLE (show C.opens 0 ≤ ⊤ from le_top)) (s 1) =
      C.coord 0 1 • restrictSection (homOfLE (show C.opens 0 ≤ ⊤ from le_top)) (s 0) at ht
    erw [ht, tensorSection_smul, sq]

private lemma dualDegree {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [IsProper p]
    (hc : IsIntegralCurve p) (L : LineBundle X) :
    lineBundleDegree p (LineBundles.dualLineBundle L) = -lineBundleDegree p L := by
  obtain ⟨v, _, hv⟩ := LineBundles.dualEvaluation X _ L.property
  let D := LineBundles.dualLineBundle L
  have ht := LineBundles.tensorIsLineBundle X _ _ D.property L.property
  have he : χ p (tensor D.val L.val) = χ p (unit X) := euler_congr p (asIso v)
  have ha := CurveDegree.additive p hc D L ht
  change χ p (tensor D.val L.val) - χ p (unit X) =
    lineBundleDegree p D + lineBundleDegree p L at ha
  rw [he, sub_self] at ha
  exact eq_neg_of_add_eq_zero_left ha.symm

theorem normalDegree : Specs.GeoVolumeTwo.ChainNormal.normalDegree.{u} := by
  intro k _ r hr
  refine ⟨ChainFan.poly k r, ChainFan.present k r, ChainFan.resolve k hr,
    ChainFan.coords k, ChainFan.axes k hr, ?_⟩
  intro i _
  let P := projectiveSpace (Spec (.of k)) 1
  have : IsProper P.hom := projectiveLine_proper
  obtain ⟨hi,hd⟩ := ContractingLinearSystem.projectiveLine_integral_and_dimension k
  have hc : IsIntegralCurve P.hom := ⟨hi, inferInstance, inferInstance, hd⟩
  obtain ⟨C⟩ := RelativeProjectiveSpace.standardCharts (Spec (.of k)) 1
  obtain ⟨q,hu,hq⟩ := RepresentableProjectivePoints.universalTuple _ _ C
  let L := LineBundles.tensorLineBundle q.line q.line
  let D := LineBundles.dualLineBundle L
  have hl : lineBundleDegree P.hom L = 2 := by
    refine (CurveDegree.additive P.hom hc q.line q.line L.property).trans ?_
    rw [CurveDegree.projectiveLine C q hu]
    norm_num
  have hn : lineBundleDegree P.hom D = -2 := by
    rw [show lineBundleDegree P.hom D = _ from dualDegree k P.hom hc L, hl]
  exact ⟨inferInstance, C, q, hu, hq, L.property, D.property, changeOfFrame k i,
    squareFrames k C q hq, hl, hn⟩

end GeoVolumeTwo.ChainNormal
