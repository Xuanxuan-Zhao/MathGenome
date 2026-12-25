import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_A01_Parallelogram
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_A01_Degree
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_A01_Heights
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_A01_Regular

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry WeierstrassCurve.Affine

universe u

namespace JointGeometry.ShortWeierstrass.Parallelogram

open Specs.JointGeometry.ShortWeierstrass.Parallelogram
open Specs.JointGeometry.ShortWeierstrass.Heights (FunctionField ClosedPoint FunctionFieldPoint height minimumOrder addSubCoordinates)
open Specs.JointGeometry.ShortWeierstrass.Cubic (originValue chartRatio AffineOver)
open Specs.SchemeFoundations.IntegralSchemeNormalization (genericPointMorphism)
open SchemeFoundations.Specs.IntegralCurves (genericStalkMap nonconstant map_genericPoint)
open WeierstrassCurve.Affine.Point (xRep_zero xRep_some sym2x_ne_zero sym2x_add_sub_eq_addSubMap_sym2x)

open private dominant_iff endomorphism_nonconstant_iff from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_A01_Degree
open private chart chartPull chartPull_congr specPoint_chart specPoint_ratio origin_base_extension chartPull_mem imagePoint
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_A01_Cubic
open private genericPointOnCubic specPoint_genericPointOnCubic chartPull_specMap evaluateAt_generic evaluateAt
  closed_of_ne_generic genericPointMorphism_apply
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_A01_Translation
open private genericStalkMap_algebraMap from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves
open private stalkDVR minimumOrder_of_integral from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_A01_Heights
open private coheight_genericPoint from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CurveDivisorDegree

attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxHeartbeats 500000

variable {k : Type u} [Field k] (E : Data k)
variable [IsIntegral (scheme E)]

local instance : Algebra k (FunctionField E) :=
  (Specs.JointGeometry.ShortWeierstrass.Heights.constantMap E).toAlgebra

private theorem specMap_genericStalkMap (f : scheme E ⟶ scheme E) [IsDominant f] :
    Spec.map (genericStalkMap f) ≫ genericPointMorphism (scheme E) =
      genericPointMorphism (scheme E) ≫ f := by
  unfold genericStalkMap
  rw [Spec.map_comp, Category.assoc]
  let h : f (genericPoint (scheme E)) ⤳ genericPoint (scheme E) :=
    (Inseparable.of_eq (map_genericPoint f).symm).ge
  change Spec.map (f.stalkMap _) ≫
      Spec.map ((scheme E).presheaf.stalkSpecializes h) ≫ (scheme E).fromSpecStalk _ = _
  rw [Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.SpecMap_stalkMap_fromSpecStalk]

private theorem generic_image_x (a : Endomorphism E) [IsDominant a.hom]
    (η : FunctionFieldPoint E) (hη : specPoint η = genericPointMorphism (scheme E))
    (hZ : genericPoint (scheme E) ∈ chart E 2) :
    ∃ (x y : FunctionField E) (h : (AffineOver E (FunctionField E)).Nonsingular x y),
      a.mapPoint (FunctionField E) η = .some x y h ∧
      x = genericStalkMap a.hom
        ((scheme E).presheaf.germ _ _ hZ (chartRatio E 2 0)) := by
  let g := genericPointMorphism (scheme E)
  let P := a.mapPoint (FunctionField E) η
  have hg : g (IsLocalRing.closedPoint (FunctionField E)) ∈ chart E 2 := by
    rw [genericPointMorphism_apply E]
    exact hZ
  have hP : specPoint P = g ≫ a.hom :=
    (a.realizes (FunctionField E) η).symm.trans (congrArg (fun t ↦ t ≫ a.hom) hη)
  have hp : specPoint P (IsLocalRing.closedPoint (FunctionField E)) ∈ chart E 2 := by
    rw [hP, Scheme.Hom.comp_apply]
    change a.hom (genericPointMorphism (scheme E) (IsLocalRing.closedPoint (FunctionField E))) ∈ _
    rw [genericPointMorphism_apply E, map_genericPoint a.hom]
    exact hZ
  cases h : P with
  | zero =>
    rw [h] at hp
    have ho := (chartPull_mem _ (specPoint_chart (0 : FunctionFieldPoint E)) 2).mp hp
    rw [specPoint_ratio] at ho
    exact (ho rfl).elim
  | some x y w =>
    refine ⟨x, y, w, h, ?_⟩
    have he : specPoint (.some x y w : FunctionFieldPoint E) =
        Spec.map (genericStalkMap a.hom) ≫ g :=
      h ▸ (hP.trans (specMap_genericStalkMap E a.hom).symm)
    have hg' : imagePoint (E := E) (L := FunctionField E) (Spec.map (genericStalkMap a.hom) ≫ g) ∈ chart E 2 := by
      rw [← he]
      exact specPoint_chart (.some x y w : FunctionFieldPoint E)
    have hcomp : chartPull (specPoint (.some x y w : FunctionFieldPoint E))
        (specPoint_chart (.some x y w : FunctionFieldPoint E)) =
        chartPull g hg ≫ genericStalkMap a.hom :=
      (chartPull_congr he _ hg').trans
        (chartPull_specMap (E := E) (L := FunctionField E) (M := FunctionField E) (i := 2)
          (genericStalkMap a.hom) g hg)
    have hval := ConcreteCategory.congr_hom hcomp (chartRatio E 2 0)
    have hx : chartPull (specPoint (.some x y w : FunctionFieldPoint E))
        (specPoint_chart (.some x y w : FunctionFieldPoint E)) (chartRatio E 2 0) = x :=
      specPoint_ratio (.some x y w : FunctionFieldPoint E) 0
    rw [hx, ConcreteCategory.comp_apply] at hval
    change x = genericStalkMap a.hom (evaluateAt g hg (chartRatio E 2 0)) at hval
    change x = genericStalkMap a.hom
      (evaluateAt (genericPointMorphism (scheme E)) _ (chartRatio E 2 0)) at hval
    rw [evaluateAt_generic E hZ] at hval
    exact hval

variable [IsLocallyNoetherian (scheme E)]

private theorem minimumOrder_one_zero (p : ClosedPoint E) :
    minimumOrder E (![1, 0] : Fin 2 → FunctionField E) p = 0 := by
  let v : Fin 2 → (scheme E).presheaf.stalk p.val := ![1, 0]
  have hv : (fun i ↦ algebraMap _ (FunctionField E) (v i)) = ![1, 0] := by
    funext i
    fin_cases i
    · exact map_one _
    · exact map_zero _
  rw [← hv]
  exact minimumOrder_of_integral E p v ⟨0, isUnit_one⟩

private theorem minimumOrder_x_one (x : FunctionField E) (hx : x ≠ 0) (p : ClosedPoint E) :
    minimumOrder E ![x, 1] p = min (Scheme.ord x p.val) 0 := by
  let v : Fin 2 → FunctionField E := ![x, 1]
  have hv : v ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)
  have hone : Scheme.ord (1 : FunctionField E) p.val = 0 := by
    have h := Scheme.ord_mul (X := scheme E) (x := p.val)
      (one_ne_zero : (1 : FunctionField E) ≠ 0) one_ne_zero
    rw [one_mul] at h
    omega
  apply le_antisymm
  · apply le_min
    · exact (Heights.minimumOrder_le_iff E hv p).mp le_rfl 0 hx
    · rw [← hone]
      exact (Heights.minimumOrder_le_iff E hv p).mp le_rfl 1 one_ne_zero
  · apply (Heights.minimumOrder_le_iff E hv p).mpr
    intro i _
    fin_cases i
    · exact min_le_left _ _
    · change min (Scheme.ord x p.val) 0 ≤ Scheme.ord (1 : FunctionField E) p.val
      rw [hone]
      exact min_le_right _ _

private theorem height_add_sub [IsAlgClosed k] (P Q : FunctionFieldPoint E) :
    height E (P + Q).xRep + height E (P - Q).xRep =
      2 * (height E P.xRep + height E Q.xRep) := by
  obtain ⟨a, ha, he⟩ := sym2x_add_sub_eq_addSubMap_sym2x P Q
  have h := Heights.scaling E ((P + Q).sym2x (P - Q)) a (sym2x_ne_zero (P + Q) (P - Q)) ha
  change a • (P + Q).sym2x (P - Q) = addSubCoordinates E (P.sym2x Q) at he
  rw [he, Heights.additionSubtraction E P Q, Heights.symmetricSquare E P Q,
    Heights.symmetricSquare E (P + Q) (P - Q)] at h
  exact h.symm

private theorem ord_nonneg_of_regular (p : ClosedPoint E)
    (r : (scheme E).presheaf.stalk p.val) (hr : r ≠ 0) :
    0 ≤ Scheme.ord (algebraMap _ (FunctionField E) r) p.val := by
  letI := stalkDVR E p
  letI := krullDimLE_of_coheight_le (Heights.closedPointCoheight E p).le
  have hn := (map_ne_zero_iff _ (IsFractionRing.injective _ (FunctionField E))).mpr hr
  exact (Scheme.le_ord_iff (Heights.closedPointCoheight E p) hn).mpr
    (Ring.ordFrac_ge_one_of_ne_zero hr)

private theorem minimumOrder_of_pulled_pole (p : ClosedPoint E) (x : FunctionField E)
    (r : (scheme E).presheaf.stalk p.val) (w : ((scheme E).presheaf.stalk p.val)ˣ)
    (h : x * (algebraMap _ (FunctionField E) r) ^ 2 =
      algebraMap _ (FunctionField E) (w : (scheme E).presheaf.stalk p.val)) :
    minimumOrder E ![x, 1] p = -(2 * Scheme.ord (algebraMap _ (FunctionField E) r) p.val) := by
  let R := (scheme E).presheaf.stalk p.val
  letI := stalkDVR E p
  letI := krullDimLE_of_coheight_le (Heights.closedPointCoheight E p).le
  let f := algebraMap R (FunctionField E)
  have hw := (w.isUnit.map f).ne_zero
  have hx : x ≠ 0 := fun hz ↦ hw (by rw [← h, hz, zero_mul])
  have hr : r ≠ 0 := fun hz ↦ hw (by rw [← h, hz, map_zero, zero_pow (by decide), mul_zero])
  have hr' : f r ≠ 0 := (map_ne_zero_iff f (IsFractionRing.injective _ _)).mpr hr
  have hunit : Scheme.ord (f w) p.val = 0 :=
    (Scheme.ord_eq_iff (Heights.closedPointCoheight E p) hw).mpr (Ring.ordFrac_of_isUnit w.isUnit)
  have horder := congrArg (fun z : FunctionField E ↦ Scheme.ord z p.val) h
  change Scheme.ord (x * (f r) ^ 2) p.val = Scheme.ord (f w) p.val at horder
  rw [pow_two, Scheme.ord_mul hx (mul_ne_zero hr' hr'), Scheme.ord_mul hr' hr', hunit] at horder
  have hnonneg : 0 ≤ Scheme.ord (f r) p.val := ord_nonneg_of_regular E p r hr
  change minimumOrder E ![x, 1] p = -(2 * Scheme.ord (f r) p.val)
  rw [minimumOrder_x_one E x hx, min_eq_left (by omega)]
  omega

omit [IsLocallyNoetherian (scheme E)] in
private theorem genericStalkMap_algebraMap_transport (f : scheme E ⟶ scheme E) [IsDominant f]
    (p q : scheme E) (e : f p = q) (r : (scheme E).presheaf.stalk q) :
    genericStalkMap f (algebraMap _ (FunctionField E) r) =
      algebraMap _ (FunctionField E)
        (f.stalkMap p ((eqToHom (congrArg (scheme E).presheaf.stalk e.symm)).hom r)) := by
  subst q
  simpa using genericStalkMap_algebraMap f p r

private theorem height_of_pullback_x [IsAlgClosed k] (a : Endomorphism E)
    (ha : nonconstant a.hom) [IsDominant a.hom]
    (hZ : genericPoint (scheme E) ∈ chart E 2)
    (hY : originValue E ∈ chart E 1)
    (hO : IsClosed ({originValue E} : Set (scheme E)))
    (ht : Ideal.span {(scheme E).presheaf.germ _ _ hY (chartRatio E 1 0)} =
      IsLocalRing.maximalIdeal ((scheme E).presheaf.stalk (originValue E))) :
    height E ![genericStalkMap a.hom
        ((scheme E).presheaf.germ _ _ hZ (chartRatio E 2 0)), 1] = 2 * (degree a : ℤ) := by
  let X := scheme E
  let F := FunctionField E
  let O := originValue E
  let R := X.presheaf.stalk O
  let u : R := X.presheaf.germ _ _ hY (chartRatio E 1 0)
  let x : F := X.presheaf.germ _ _ hZ (chartRatio E 2 0)
  let m := genericStalkMap a.hom
  obtain ⟨hY', hZ', ⟨w, hw⟩, hx, hxreg⟩ := Cubic.xPole E
  change x * (algebraMap R F u) ^ 2 = algebraMap R F (w : R) at hw
  change x ∉ Set.range (algebraMap R F) at hx
  have hx' : x ≠ 0 := fun hz ↦ hx ⟨0, by rw [map_zero, hz]⟩
  have hmx : m x ≠ 0 := (map_ne_zero_iff m.hom m.hom.injective).mpr hx'
  obtain ⟨hN, hfibre⟩ := CurveDegree.fibreOrders E a.hom a.over_base ha
  obtain ⟨hfinite, hsum⟩ := hfibre O hO
  let Fibre := {p : X // a.hom p = O}
  let pull (p : Fibre) : X.presheaf.stalk p.val :=
    a.hom.stalkMap p.val ((eqToHom (congrArg X.presheaf.stalk p.property.symm)).hom u)
  let orders (p : Fibre) : ℤ := Scheme.ord (algebraMap _ F (pull p)) p.val
  have hsum' : (∑ᶠ p : Fibre, orders p) = (degree a : ℤ) := by
    exact (hsum u ht).trans (congrArg (fun n : ℕ ↦ (n : ℤ))
      (CurveDegree.endomorphismDegreeEq E a).symm)
  have hclosed (p : Fibre) : IsClosed ({p.val} : Set X) := by
    apply closed_of_ne_generic p.val
    intro e
    have he : O = genericPoint X :=
      p.property.symm.trans ((congrArg a.hom e).trans (map_genericPoint a.hom))
    have hh : Order.coheight (genericPoint X) = 0 := coheight_genericPoint
    have hc := Heights.closedPointCoheight E ⟨O, hO⟩
    change Order.coheight O = 1 at hc
    rw [he, hh] at hc
    exact zero_ne_one hc
  let S : Set (ClosedPoint E) := {p | a.hom p.val = O}
  let e : Fibre ≃ S :=
    { toFun := fun p ↦ ⟨⟨p.val, hclosed p⟩, p.property⟩
      invFun := fun p ↦ ⟨p.val.val, p.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hS : S.Finite := by
    letI : Finite Fibre := hfinite
    letI : Finite S := Finite.of_equiv Fibre e
    exact Set.toFinite S
  let weight := minimumOrder E ![m x, 1]
  have hvanish (p : ClosedPoint E) (hp : p ∉ S) : weight p = 0 := by
    obtain ⟨r, hr⟩ := hxreg (a.hom p.val) hp
    change algebraMap _ F r = x at hr
    have heq : m x = algebraMap _ F (a.hom.stalkMap p.val r) := by
      rw [← hr]
      exact genericStalkMap_algebraMap a.hom p.val r
    have hne : a.hom.stalkMap p.val r ≠ 0 := fun h ↦ hmx (by rw [heq, h, map_zero])
    have hnonneg : 0 ≤ Scheme.ord (m x) p.val :=
      heq ▸ ord_nonneg_of_regular E p (a.hom.stalkMap p.val r) hne
    exact (minimumOrder_x_one E _ hmx p).trans (min_eq_right hnonneg)
  have hpole (p : Fibre) : weight (e p).val = -(2 * orders p) := by
    let t : R ⟶ X.presheaf.stalk (a.hom p.val) :=
      eqToHom (congrArg X.presheaf.stalk p.property.symm)
    let wp := w.map ((t ≫ a.hom.stalkMap p.val).hom.toMonoidHom)
    have hmul := congrArg (fun z : F ↦ m z) hw
    change m.hom _ = m.hom _ at hmul
    rw [map_mul, map_pow, genericStalkMap_algebraMap_transport E a.hom p.val O p.property u,
      genericStalkMap_algebraMap_transport E a.hom p.val O p.property (w : R)] at hmul
    exact minimumOrder_of_pulled_pole E (e p).val (m x) (pull p) wp hmul
  change -(∑ᶠ p, weight p) = _
  have hrestrict : (∑ᶠ p, weight p) = ∑ᶠ p : S, weight p.val := by
    rw [finsum_set_coe_eq_finsum_mem, finsum_mem_eq_finite_toFinset_sum weight hS]
    exact finsum_eq_sum_of_support_subset weight (fun p hp ↦
      hS.mem_toFinset.mpr (by by_contra hn; exact hp (hvanish p hn)))
  rw [hrestrict, ← finsum_comp_equiv e]
  simp_rw [hpole]
  rw [← finsum_neg_distrib]
  simp_rw [neg_neg]
  rw [← mul_finsum, hsum']

theorem genericImageHeight : GenericImageHeight.{u} := by
  intro k _ _ E _ _ a η hη
  classical
  by_cases ha : a.hom = zeroMorphism E
  · have hzero : a.mapPoint (FunctionField E) η = 0 := by
      apply (Cubic.fieldPoints E (FunctionField E)).1
      rw [← a.realizes, ha]
      change specPoint η ≫ (structureMap E ≫ origin E) = specPoint (0 : FunctionFieldPoint E)
      rw [← Category.assoc, specPoint_over_base η, origin_base_extension]
    change height E (a.mapPoint (FunctionField E) η).xRep = _
    rw [hzero, xRep_zero]
    simp [height, minimumOrder_one_zero E, Specs.JointGeometry.ShortWeierstrass.degree, ha]
  · have hn := (endomorphism_nonconstant_iff a).mpr ha
    letI := (dominant_iff a.hom a.over_base).mpr hn
    obtain ⟨hO, _, hY, _, ht, _, _⟩ := Cubic.originParameter E
    obtain ⟨_, hZ, _, _, _⟩ := Cubic.xPole E
    obtain ⟨x, y, h, himg, hx⟩ := generic_image_x E a η hη hZ
    change height E (a.mapPoint (FunctionField E) η).xRep = _
    rw [himg, xRep_some, hx]
    exact height_of_pullback_x E a hn hZ hY hO ht.symm

theorem degreeParallelogram : DegreeParallelogram.{u} := by
  intro k _ _ _ E _ a b s d hs hd
  letI := Heights.locallyNoetherian E
  let η := genericPointOnCubic E
  have hη : specPoint η = genericPointMorphism (scheme E) := specPoint_genericPointOnCubic E
  have he := height_add_sub E (a.mapPoint (FunctionField E) η) (b.mapPoint (FunctionField E) η)
  rw [← hs (FunctionField E) η, ← hd (FunctionField E) η,
    genericImageHeight E s η hη, genericImageHeight E d η hη,
    genericImageHeight E a η hη, genericImageHeight E b η hη] at he
  omega

end JointGeometry.ShortWeierstrass.Parallelogram
