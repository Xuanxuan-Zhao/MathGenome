import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ChowProjectionForFlatProperMaps
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatProjectionSourceCoefficient
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatProjectionTargetCoefficient
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatPullbackOfChowProducts
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped BigOperators

universe u

namespace SchemeFoundations.ChowProjectionForFlatProperMaps

open ChowCycleSpecs DivisorOrderSpecs
open Specs.SchemeFoundations.ChowProjectionForFlatProperMaps
open Specs.SchemeFoundations.ChowIntersectionRing
open Specs.SchemeFoundations.FlatPullbackOfChowProducts
open Specs.SchemeFoundations.ProperIntersectionTorCycle
open Specs.SchemeFoundations.ChowFirstChernAction (cycleClass)
open Specs.SchemeFoundations.ClassicalProjectiveMorphisms (ClassicallyProjective)
open SchemeFoundations.Specs.ProperPushforwardOnChow (LiftsProperPush noetherianOfFiniteType)
open SchemeFoundations.Specs.IntegralSchemeDimension (functionFieldAlgebra)
open SchemeFoundations.Specs.IntegralCurves (genericStalkMap map_genericPoint)

open private moveAgainstCycle cycleClass_cast from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatPullbackOfChowProducts
open private exists_generic_specializing genericPointsIn_subset range_reducedClosureι properIn_iff_pointwise
  addHom_eq_on_cycle cycleProductLeft cycleProductRight
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AssociativityOfProperIntersections
open private flatPullSingle_zero_of_image_ne flatPull_apply
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatPullbackPrincipalDescent
open private reducedClosure_genericImage from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatPullbackPrincipalDescent
open private range_inverseImageClosure genericPointsIn_range from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierFlatModuleCycles
open private pointDim_closedImmersion from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups
open private pointDim_lt_of_strictSpecialization from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperIntersectionTorCycle
open private pointDim_map_le functionFieldTower pointDim_generic integral_image properPush_single
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow


noncomputable section

set_option linter.style.haveILetI false

private def dimensionCycleProduct {X : Scheme.{u}} [IsNoetherian X] (n : ℕ) {r j : ℤ}
    (a : Cycles X r) (b : Cycles X ((n : ℤ) - j)) : Cycles X (r - j) :=
  cast (congrArg (Cycles X) (show r + ((n : ℤ) - j) - n = r - j by omega))
    (cycleProduct n a b)

private theorem meetsProperly_cast_left {X : Scheme.{u}} (n : ℕ)
    {r s j : ℤ} (h : r = s) (a : Cycles X r) (b : Cycles X j) :
    CyclesMeetProperly n (cast (congrArg (Cycles X) h) a) b ↔
      CyclesMeetProperly n a b := by
  subst s
  rfl

private theorem cycleProduct_cast_left {X : Scheme.{u}} [IsNoetherian X] (n : ℕ)
    {r s j : ℤ} (h : r = s) (a : Cycles X r) (b : Cycles X ((n : ℤ) - j)) :
    cycleProduct n (cast (congrArg (Cycles X) h) a) b =
      cast (congrArg (Cycles X) (show r + ((n : ℤ) - j) - n =
        s + ((n : ℤ) - j) - n by omega)) (cycleProduct n a b) := by
  subst s
  rfl

private theorem dimensionProduct_cycleClass {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
    {n : ℕ} {hn : topologicalKrullDim X = (n : WithBot ℕ∞)}
    {R : DirectSum.GCommRing (GradedChow X n)} (hR : IsIntersectionRing n hn R)
    {r j : ℤ} (a : Cycles X r) (b : Cycles X ((n : ℤ) - j))
    (hab : CyclesMeetProperly n a b) :
    dimensionProduct R (cycleClass _ a) (cycleClass _ b) =
      cycleClass _ (dimensionCycleProduct n a b) := by
  let i := (n : ℤ) - r
  have h : r = (n : ℤ) - i := by dsimp [i]; omega
  let a' := cast (congrArg (Cycles X) h) a
  have hab' : CyclesMeetProperly n a' b := (meetsProperly_cast_left n h a b).2 hab
  unfold dimensionProduct
  rw [cycleClass_cast h, hR.1 i j a' b hab',
    cycleClass_cast (show (n : ℤ) - (i + j) = r - j by omega)]
  congr 1
  unfold gradedCycleProduct dimensionCycleProduct
  rw [cycleProduct_cast_left n h, cast_cast, cast_cast]

private def dimensionProductLeft {X : Scheme.{u}} [IsNoetherian X]
    {n : ℕ} (R : DirectSum.GCommRing (GradedChow X n)) {r j : ℤ}
    (b : GradedChow X n j) : Chow X r →+ Chow X (r - j) := by
  let i := (n : ℤ) - r
  let before := AddEquiv.cast (M := Chow X) (show r = (n : ℤ) - i by dsimp [i]; omega)
  let after := AddEquiv.cast (M := Chow X) (show (n : ℤ) - (i + j) = r - j by dsimp [i]; omega)
  let mul : GradedChow X n i →+ GradedChow X n (i + j) :=
    { toFun := fun a => R.mul a b
      map_zero' := R.zero_mul b
      map_add' := fun a a' => R.add_mul a a' b }
  exact after.toAddMonoidHom.comp (mul.comp before.toAddMonoidHom)

private theorem properPush_cycleClass {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y]
    (f : X ⟶ Y) [IsProper f] (r : ℤ) (P : Chow X r →+ Chow Y r)
    (hP : LiftsProperPush f r P) (a : Cycles X r) :
    P (cycleClass _ a) = cycleClass _ (properPush f r a) :=
  DFunLike.congr_fun hP a

/-- Reduction from the cycle projection formula for properly meeting pairs
to the formula for all Chow classes. -/
private theorem projectionFormula_of_cycleComparison
    (compare : ∀ {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}}
      [IsIntegral X] [IsIntegral Y] [IsNoetherian X] [IsNoetherian Y]
      (p : X ⟶ Spec (.of k)) (q : Y ⟶ Spec (.of k)) [Smooth p] [Smooth q],
      ClassicallyProjective p → ClassicallyProjective q →
      ∀ (f : X ⟶ Y) [Flat f] [IsProper f], f ≫ q = p →
      ∀ (nx ny : ℕ), topologicalKrullDim X = (nx : WithBot ℕ∞) →
      topologicalKrullDim Y = (ny : WithBot ℕ∞) →
      ∀ (e : ℕ) (hd : ny + e = nx) (he : PureRelativeDimension f e)
        (r j : ℤ) (a : Cycles X r) (b : Cycles Y ((ny : ℤ) - j)),
        CyclesMeetProperly nx a (gradedCyclePull f hd he j b) →
        CyclesMeetProperly ny (properPush f r a) b ∧
        properPush f (r - j) (dimensionCycleProduct nx a (gradedCyclePull f hd he j b)) =
          dimensionCycleProduct ny (properPush f r a) b) :
    projectionFormulaType.{u} := by
  intro k _ _ X Y _ _ _ _ p q _ _ hp hq f _ _ hf nx ny hx hy RX RY hRX hRY e hd he
    F P hF hP r j a b
  obtain ⟨a₀, ha₀⟩ := QuotientAddGroup.mk'_surjective (RationalEquivalence X r) a
  obtain ⟨B, hB⟩ := QuotientAddGroup.mk'_surjective (RationalEquivalence Y ((ny : ℤ) - j)) b
  change cycleClass _ a₀ = a at ha₀
  change cycleClass _ B = b at hB
  obtain ⟨A, hA, hab⟩ := moveAgainstCycle p hp nx hx a₀ (gradedCyclePull f hd he j B)
  obtain ⟨hproper, hcycle⟩ := compare p q hp hq f hf nx ny hx hy e hd he r j A B hab
  rw [← hA.trans ha₀, ← hB, hF, dimensionProduct_cycleClass hRX _ _ hab,
    properPush_cycleClass f _ _ (hP (r - j)), hcycle,
    properPush_cycleClass f _ _ (hP r), dimensionProduct_cycleClass hRY _ _ hproper]

/-- Assemble the component formulas in dimension grading. Multiplication
by the fixed target class is additive, including for an empty sum. -/
private theorem componentwiseProjectionFormula_of_integral (h : projectionFormulaType.{u}) :
    componentwiseProjectionFormulaType.{u} := by
  classical
  intro k _ _ X Y p q ι κ _ _ EX EY f _ _ hf RX RY hRX hRY t g hg hp hfac e hd he
    F P hF hP r j a b v
  letI : IsNoetherian (EY.scheme v) := EY.noetherian v
  let : Fintype ι := Fintype.ofFinite ι
  change _ = dimensionProductLeft (RY v) (b v) _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases ht : t i = v
  · letI := EX.noetherian i
    letI := EY.noetherian (t i)
    letI := EX.integral i
    letI := EY.integral (t i)
    letI := EX.smooth i
    letI := EY.smooth (t i)
    letI := hg i
    letI := hp i
    have hc : g i ≫ EY.inclusion (t i) ≫ q = EX.inclusion i ≫ p := by
      rw [← Category.assoc, hfac, Category.assoc, hf]
    have hproj := h (EX.inclusion i ≫ p) (EY.inclusion (t i) ≫ q)
      (EX.projective i) (EY.projective (t i)) (g i) hc (EX.dim i) (EY.dim (t i))
      (EX.dimension i) (EY.dimension (t i)) (RX i) (RY (t i)) (hRX i) (hRY (t i))
      (e i) (hd i) (he i) (F i) (P i) (hF i) (hP i) r j (a i) (b (t i))
    simp only [dite_eq_left ht, hproj]
    subst v
    rfl
  · simp only [dite_eq_right ht, map_zero]

/-- A point whose closure has maximal allowed dimension is a generic point
of the closed set containing it. -/
private theorem generic_of_dimension_bound {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    {S : Set X} (hS : IsClosed S) {d : WithBot ℕ∞}
    (hbound : ∀ x ∈ S, pointDim x ≤ d) {x : X} (hx : x ∈ S)
    (hd : pointDim x = d) : x ∈ genericPointsIn S := by
  obtain ⟨η, hη, hxη⟩ := exists_generic_specializing hS hx
  by_cases he : x = η
  · exact he ▸ hη
  · have hl := pointDim_lt_of_strictSpecialization p (specializes_iff_mem_closure.mpr hxη) he
    have hle : pointDim η ≤ pointDim x := hd.symm ▸ hbound η (genericPointsIn_subset S hη)
    exact False.elim ((not_lt_of_ge hle) hl)

/-- A proper map has finite restriction near points at the dimension bound
of an inverse image. -/
private theorem finiteNear_point_of_dimension_bound
    {k : Type u} [Field k] {V Y : Scheme.{u}} [IsNoetherian V]
    (q : Y ⟶ Spec (.of k)) [LocallyOfFiniteType q] [QuasiCompact q]
    (f : V ⟶ Y) [IsProper f] {W : Set Y} (hW : IsClosed W)
    {d : WithBot ℕ∞} (hbound : ∀ x, f x ∈ W → pointDim x ≤ d)
    {y : Y} (hy : y ∈ W) (hd : pointDim y = d) :
    ∃ U : Y.Opens, y ∈ U ∧ IsFinite (f ∣_ U) := by
  apply exists_isFinite_morphismRestrict_of_finite_preimage_singleton f y
  apply (finite_genericPointsIn (f ⁻¹' W)).subset
  intro z hz
  have hzy : f z = y := hz
  have hzW : f z ∈ W := hzy.symm ▸ hy
  have hzdim : d ≤ pointDim z := by
    rw [← hd, ← hzy]
    exact pointDim_map_le q f z
  have hd' : pointDim z = d := le_antisymm (hbound z hzW) hzdim
  exact generic_of_dimension_bound (f ≫ q) (hW.preimage f.continuous) hbound hzW hd'

/-- A dominant finite-type map that is quasi-finite somewhere has function
fields of the same transcendence degree. -/
private theorem dimension_eq_of_quasiFiniteAt {k : Type u} [Field k]
    {V W : Scheme.{u}} [IsIntegral V] [IsIntegral W]
    (q : W ⟶ Spec (.of k)) [LocallyOfFiniteType q] [QuasiCompact q]
    (g : V ⟶ W) [LocallyOfFiniteType g] [QuasiCompact g] [IsDominant g]
    {x : V} (hx : g.QuasiFiniteAt x) :
    topologicalKrullDim V = topologicalKrullDim W := by
  have hη : g.QuasiFiniteAt (genericPoint V) :=
    (genericPoint_specializes x).mem_open g.quasiFiniteLocus.isOpen hx
  letI := functionFieldAlgebra q
  letI := functionFieldAlgebra (g ≫ q)
  letI := (genericStalkMap g).hom.toAlgebra
  letI := functionFieldTower q g
  have hqf : (genericStalkMap g).hom.QuasiFinite := by
    unfold genericStalkMap
    rw [CommRingCat.hom_comp]
    apply RingHom.QuasiFinite.comp hη
    exact RingHom.QuasiFinite.of_finite (RingHom.Finite.of_surjective _
      ((W.presheaf.stalkCongr (Inseparable.of_eq
        (map_genericPoint g).symm)).commRingCatIsoToRingEquiv.surjective))
  haveI : Algebra.QuasiFinite W.functionField V.functionField := hqf
  haveI : Module.Finite W.functionField V.functionField := Module.Finite.of_quasiFinite
  have ht := trdeg_add_eq k W.functionField (A := V.functionField)
  have htr : Algebra.trdeg W.functionField V.functionField = 0 := trdeg_eq_zero
  rw [htr, add_zero] at ht
  obtain ⟨v, hv, htv⟩ := SchemeFoundations.IntegralSchemeDimension.dimension k V (g ≫ q)
  obtain ⟨w, hw, htw⟩ := SchemeFoundations.IntegralSchemeDimension.dimension k W q
  have he : w = v := by exact_mod_cast htw.symm.trans (ht.trans htv)
  rw [hv, hw, he]

/-- For a dimension-dropping dominant map there can be no image point
attaining the dimension bound of the inverse image of the closed test. -/
private theorem dimension_drop_at_bound
    {k : Type u} [Field k] {V W : Scheme.{u}} [IsIntegral V] [IsIntegral W] [IsNoetherian V]
    (q : W ⟶ Spec (.of k)) [LocallyOfFiniteType q] [QuasiCompact q]
    (g : V ⟶ W) [IsProper g] [IsDominant g] (hdrop : topologicalKrullDim V ≠ topologicalKrullDim W)
    {S : Set W} (hS : IsClosed S) {d : WithBot ℕ∞}
    (hbound : ∀ x, g x ∈ S → pointDim x ≤ d) {x : V} (hx : g x ∈ S) :
    pointDim (g x) < d := by
  have hle := (pointDim_map_le q g x).trans (hbound x hx)
  refine hle.lt_of_ne fun he ↦ hdrop ?_
  obtain ⟨U, hxU, hfin⟩ := finiteNear_point_of_dimension_bound q g hS hbound hx he
  letI := hfin
  let z : (g ⁻¹ᵁ U).toScheme := ⟨x, hxU⟩
  have hqf : (g ∣_ U).QuasiFiniteAt z := (g ∣_ U).quasiFiniteAt z
  have hh : (g ⁻¹ᵁ U).ι ≫ g = (g ∣_ U) ≫ U.ι := (morphismRestrict_ι g U).symm
  have hqf' : ((g ⁻¹ᵁ U).ι ≫ g).QuasiFiniteAt z :=
    hh.symm ▸ (Scheme.Hom.quasiFiniteAt_comp_iff.mpr hqf)
  exact dimension_eq_of_quasiFiniteAt q g
    (Scheme.Hom.quasiFiniteAt_comp_iff_of_isOpenImmersion.mp hqf')

private theorem support_flatPull_single_subset {X Y : Scheme.{u}} [IsNoetherian X]
    (f : X ⟶ Y) [Flat f] {r : ℤ} (e : ℕ) (he : PureRelativeDimension f e)
    (c : Cycles Y r) {y : CyclePoint Y r} (hy : y ∈ c.support) :
    (flatPull f r e he (Finsupp.single y 1)).support ⊆ (flatPull f r e he c).support := by
  classical
  intro z hz
  have hz' := Finsupp.mem_support_iff.mp hz
  have hzy : f z.val = y.val := by
    by_contra hn
    exact hz' (flatPullSingle_zero_of_image_ne f r e he y z hn)
  have hd : HasDimension (pointDim (f z.val)) r := hzy.symm ▸ y.2
  have heq : (⟨f z.val, hd⟩ : CyclePoint Y r) = y := Subtype.ext hzy
  apply Finsupp.mem_support_iff.mpr
  rw [flatPull_apply, dite_eq_left hd, heq]
  exact mul_ne_zero (Finsupp.mem_support_iff.mp hy) hz'

private theorem cycleMap_support {X Y : Scheme.{u}} {r s : ℤ}
    (P : Cycles X r →+ Cycles Y s) (a : Cycles X r)
    {y : CyclePoint Y s} (hy : y ∈ (P a).support) :
    ∃ x ∈ a.support, y ∈ (P (Finsupp.single x 1)).support := by
  classical
  by_contra! hn
  apply (Finsupp.mem_support_iff.mp hy)
  conv_lhs => rw [← Finsupp.sum_single a]
  simp only [Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro x hx
  rw [← Finsupp.smul_single_one, map_zsmul, Finsupp.smul_apply,
    Finsupp.notMem_support_iff.mp (hn x hx), smul_zero]

private theorem cycleProjection_of_generators
    {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y]
    (f : X ⟶ Y) [Flat f] [IsProper f]
    {nx ny e : ℕ} (hd : ny + e = nx) (he : PureRelativeDimension f e)
    {r s : ℤ} (a : Cycles X r) (b : Cycles Y s)
    (hSupport : ∀ y ∈ b.support, ∀ z ∈ (flatPull f s e he (Finsupp.single y 1)).support,
      z ∈ (flatPull f s e he b).support)
    (hCompare : ∀ (x : CyclePoint X r) (y : CyclePoint Y s),
      CyclesMeetProperly nx (Finsupp.single x 1) (flatPull f s e he (Finsupp.single y 1)) →
      CyclesMeetProperly ny (properPush f r (Finsupp.single x 1)) (Finsupp.single y 1) ∧
      properPush f (r + s - ny)
        (cast (congrArg (Cycles X) (show r + (s + (e : ℤ)) - nx = r + s - ny by omega))
          (cycleProduct nx (Finsupp.single x 1) (flatPull f s e he (Finsupp.single y 1)))) =
      cycleProduct ny (properPush f r (Finsupp.single x 1)) (Finsupp.single y 1))
    (hproper : CyclesMeetProperly nx a (flatPull f s e he b)) :
    CyclesMeetProperly ny (properPush f r a) b ∧
      properPush f (r + s - ny)
        (cast (congrArg (Cycles X) (show r + (s + (e : ℤ)) - nx = r + s - ny by omega))
          (cycleProduct nx a (flatPull f s e he b))) =
        cycleProduct ny (properPush f r a) b := by
  classical
  let P := properPush f r
  let F := flatPull f s e he
  let shift : Cycles X (r + (s + (e : ℤ)) - nx) ≃+ Cycles X (r + s - ny) :=
    AddEquiv.cast (M := Cycles X) (by omega)
  let G := (properPush f (r + s - ny)).comp shift.toAddMonoidHom
  have hsingle (x) (hx : x ∈ a.support) (y) (hy : y ∈ b.support) :
      CyclesMeetProperly nx (Finsupp.single x 1) (F (Finsupp.single y 1)) := by
    intro x' hx' z hz
    have heq := ((Finsupp.mem_support_single _ _ _).mp hx').1
    subst x'
    exact hproper x hx z (hSupport y hy z hz)
  refine ⟨?_, ?_⟩
  · intro z hz y hy
    obtain ⟨x, hx, hz⟩ := cycleMap_support P a hz
    exact (hCompare x y (hsingle x hx y hy)).1 z hz y (by simp)
  · let addLeft : cycleProductAddLeftType.{u} := SchemeFoundations.ProperIntersectionTorCycle.cycleProductAddLeft
    let addRight : cycleProductAddRightType.{u} := SchemeFoundations.ProperIntersectionTorCycle.cycleProductAddRight
    change (G.comp (cycleProductLeft addLeft nx (F b))) a =
      ((cycleProductLeft addLeft ny b).comp P) a
    apply addHom_eq_on_cycle _ _ _
    intro x hx
    let ax : Cycles X r := Finsupp.single x 1
    change ((G.comp (cycleProductRight addRight nx ax)).comp F) b =
      cycleProductRight addRight ny (P ax) b
    apply addHom_eq_on_cycle _ _ _
    intro y hy
    exact (hCompare x y (hsingle x hx y hy)).2

private theorem properPush_cast {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f]
    {r s : ℤ} (h : r = s) (a : Cycles X r) :
    properPush f s (cast (congrArg (Cycles X) h) a) =
      cast (congrArg (Cycles Y) h) (properPush f r a) := by
  subst s
  rfl

private theorem meetsProperly_cast_right {X : Scheme.{u}} (n : ℕ)
    {r s t : ℤ} (h : s = t) (a : Cycles X r) (b : Cycles X s) :
    CyclesMeetProperly n a (cast (congrArg (Cycles X) h) b) ↔
      CyclesMeetProperly n a b := by
  subst t
  rfl

private theorem cycleProduct_cast_right {X : Scheme.{u}} [IsNoetherian X] (n : ℕ)
    {r s t : ℤ} (h : s = t) (a : Cycles X r) (b : Cycles X s) :
    cycleProduct n a (cast (congrArg (Cycles X) h) b) =
      cast (congrArg (Cycles X) (show r + s - n = r + t - n by omega))
        (cycleProduct n a b) := by
  subst t
  rfl

private theorem cycleProjection_graded_of_dimensionGraded
    {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y]
    (f : X ⟶ Y) [Flat f] [IsProper f] {nx ny e : ℕ} (hd : ny + e = nx)
    (he : PureRelativeDimension f e) (r j : ℤ) (a : Cycles X r)
    (b : Cycles Y ((ny : ℤ) - j))
    (hab : CyclesMeetProperly nx a (gradedCyclePull f hd he j b))
    (compare : CyclesMeetProperly nx a (flatPull f ((ny : ℤ) - j) e he b) →
      CyclesMeetProperly ny (properPush f r a) b ∧
      properPush f (r + ((ny : ℤ) - j) - ny)
        (cast (congrArg (Cycles X) (show r + (((ny : ℤ) - j) + (e : ℤ)) - nx =
          r + ((ny : ℤ) - j) - ny by omega))
          (cycleProduct nx a (flatPull f ((ny : ℤ) - j) e he b))) =
        cycleProduct ny (properPush f r a) b) :
    CyclesMeetProperly ny (properPush f r a) b ∧
      properPush f (r - j) (dimensionCycleProduct nx a (gradedCyclePull f hd he j b)) =
        dimensionCycleProduct ny (properPush f r a) b := by
  let s := (ny : ℤ) - j
  have h₁ : s + (e : ℤ) = (nx : ℤ) - j := by dsimp [s]; omega
  have h₂ : r + s - ny = r - j := by dsimp [s]; omega
  let B := flatPull f s e he b
  have hab' : CyclesMeetProperly nx a B :=
    (meetsProperly_cast_right nx h₁ a B).mp hab
  obtain ⟨hproper, hcycles⟩ := compare hab'
  refine ⟨hproper, ?_⟩
  have H := congrArg (cast (congrArg (Cycles Y) h₂)) hcycles
  rw [← properPush_cast f h₂, cast_cast] at H
  unfold dimensionCycleProduct gradedCyclePull
  rw [cycleProduct_cast_right nx h₁, cast_cast]
  exact H

/-- A comparison on properly meeting integral generators suffices for the
projection formula for all classes. -/
private theorem projectionFormula_of_generators
    (compare : ∀ {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}}
      [IsIntegral X] [IsIntegral Y] [IsNoetherian X] [IsNoetherian Y]
      (p : X ⟶ Spec (.of k)) (q : Y ⟶ Spec (.of k)) [Smooth p] [Smooth q],
      ClassicallyProjective p → ClassicallyProjective q →
      ∀ (f : X ⟶ Y) [Flat f] [IsProper f], f ≫ q = p →
      ∀ (nx ny : ℕ), topologicalKrullDim X = (nx : WithBot ℕ∞) →
      topologicalKrullDim Y = (ny : WithBot ℕ∞) →
      ∀ (e : ℕ) (_ : ny + e = nx) (he : PureRelativeDimension f e)
        (r s : ℤ) (x : CyclePoint X r) (y : CyclePoint Y s),
        CyclesMeetProperly nx (Finsupp.single x 1) (flatPull f s e he (Finsupp.single y 1)) →
        CyclesMeetProperly ny (properPush f r (Finsupp.single x 1)) (Finsupp.single y 1) ∧
        properPush f (r + s - ny)
          (cast (congrArg (Cycles X) (show r + (s + (e : ℤ)) - nx = r + s - ny by omega))
            (cycleProduct nx (Finsupp.single x 1) (flatPull f s e he (Finsupp.single y 1)))) =
          cycleProduct ny (properPush f r (Finsupp.single x 1)) (Finsupp.single y 1)) :
    projectionFormulaType.{u} := by
  apply projectionFormula_of_cycleComparison
  intro k _ _ X Y _ _ _ _ p q _ _ hp hq f _ _ hf nx ny hx hy e hd he r j a b hab
  apply cycleProjection_graded_of_dimensionGraded f hd he r j a b hab
  exact cycleProjection_of_generators f hd he a b
    (fun y hy => support_flatPull_single_subset f e he b hy)
    (compare p q hp hq f hf nx ny hx hy e hd he r ((ny : ℤ) - j))

/-- At a contributing dimension, the target intersection satisfies the same
upper bound as the corresponding source intersection. -/
private theorem image_intersection_dimension_bound {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (.of k)) [LocallyOfFiniteType q] [QuasiCompact q]
    (f : X ⟶ Y) [IsProper f] (x : X) {S : Set Y} {d : WithBot ℕ∞}
    (hbound : ∀ z ∈ closure ({x} : Set X), f z ∈ S → pointDim z ≤ d)
    (y : Y) (hy : y ∈ closure ({f x} : Set Y)) (hyS : y ∈ S) :
    pointDim y ≤ d := by
  have hrange := f.isClosedMap.closure_image_eq_of_continuous f.continuous ({x} : Set X)
  rw [Set.image_singleton] at hrange
  obtain ⟨z, hz, rfl⟩ := hrange ▸ hy
  exact (pointDim_map_le q f z).trans (hbound z hz hyS)

private theorem pointDim_closed {X Y : Scheme.{u}} (i : X ⟶ Y)
    [IsClosedImmersion i] (x : X) : pointDim (i x) = pointDim x :=
  pointDim_closedImmersion i x

/-- In the dimension-drop case, all cycles of the expected degree supported
on the intersection of the source component and the pulled-back test vanish
under pushforward. -/
private theorem pushSupportedCycle_eq_zero_of_dimension_drop
    {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (.of k)) [LocallyOfFiniteType q] [QuasiCompact q]
    (f : X ⟶ Y) [IsProper f] (x : X) (hdrop : pointDim (f x) < pointDim x)
    {S : Set Y} (hS : IsClosed S) {d : ℤ}
    (hbound : ∀ z ∈ closure ({x} : Set X), f z ∈ S → pointDim z ≤ dimBound d)
    (c : Cycles X d)
    (hsupport : ∀ z ∈ c.support, z.val ∈ closure ({x} : Set X) ∧ f z.val ∈ S) :
    properPush f d c = 0 := by
  classical
  let V := reducedClosure x
  let i : V ⟶ X := reducedClosureι x
  let h := i ≫ f
  let W := h.image
  let j : W ⟶ Y := h.imageι
  let g : V ⟶ W := h.toImage
  have hgj : g ≫ j = i ≫ f := h.toImage_imageι
  letI : IsIntegral V := ChowCycleGroups.reducedClosureIntegral x
  letI : IsIntegral W := integral_image h
  letI : IsProper g := by
    letI : IsProper (g ≫ j) := hgj.symm ▸ (inferInstance : IsProper h)
    exact IsProper.of_comp g j
  letI : IsDominant g := inferInstanceAs (IsDominant h.toImage)
  letI : IsNoetherian V := noetherianOfFiniteType (i ≫ f ≫ q)
  have hgi (z : V) : j (g z) = f (i z) := by
    exact congrArg (fun φ : V ⟶ Y => φ z) hgj
  have hi : i (genericPoint V) = x := reducedClosure_genericImage x
  have hj : j (genericPoint W) = f x := by
    rw [← map_genericPoint g, hgi, hi]
  have hV : topologicalKrullDim V = pointDim x := ChowCycleGroups.reducedClosureDimension x
  have hW : topologicalKrullDim W = pointDim (f x) := by
    rw [← pointDim_generic W, ← pointDim_closed j, hj]
  have hne : topologicalKrullDim V ≠ topologicalKrullDim W := by
    rw [hV, hW]
    exact hdrop.ne.symm
  let S' := j ⁻¹' S
  have hS' : IsClosed S' := hS.preimage j.continuous
  have hb (z : V) (hz : g z ∈ S') : pointDim z ≤ dimBound d := by
    have hx' : i z ∈ closure ({x} : Set X) := range_reducedClosureι x ▸ Set.mem_range_self z
    have hy' : f (i z) ∈ S := by
      rw [← hgi]
      exact hz
    rw [← pointDim_closed i]
    exact hbound _ hx' hy'
  rw [← Finsupp.sum_single c]
  simp only [Finsupp.sum, map_sum]
  apply Finset.sum_eq_zero
  intro z hz
  obtain ⟨hzX, hzS⟩ := hsupport z hz
  have hz' : z.val ∈ Set.range i := (range_reducedClosureι x).symm ▸ hzX
  obtain ⟨v, hv⟩ := hz'
  have hvS : g v ∈ S' := by
    change j (g v) ∈ S
    rwa [hgi, hv]
  have hl := dimension_drop_at_bound (j ≫ q) g hne hS' hb hvS
  rw [← pointDim_closed j, hgi, hv] at hl
  have hdim : ¬ HasDimension (pointDim (f z.val)) d := by
    intro H
    have heq : pointDim (f z.val) = dimBound d := by
      rw [dimBound, ite_eq_left H.1, H.2]
    exact hl.ne heq
  rw [properPush_single]
  simp [pushGenerator, hdim]

/-- A proper intersection with the pulled-back generator bounds the entire
scheme-theoretic inverse image on the source component. -/
private theorem inverseImage_intersection_dimension_bound
    {k : Type u} [Field k] {X Y : Scheme.{u}} [IsNoetherian X]
    (q : Y ⟶ Spec (.of k)) [LocallyOfFiniteType q] [QuasiCompact q]
    (f : X ⟶ Y) [IsProper f] [Flat f]
    (n e : ℕ) (he : PureRelativeDimension f e)
    {r s : ℤ} (x : CyclePoint X r) (y : CyclePoint Y s)
    (hproper : CyclesMeetProperly n (Finsupp.single x 1)
      (flatPull f s e he (Finsupp.single y 1))) :
    ∀ z ∈ closure ({x.val} : Set X), f z ∈ closure ({y.val} : Set Y) →
      pointDim z ≤ dimBound (r + (s + e) - n) := by
  classical
  intro z hz hw
  let I := inverseImageClosure f y.val
  let i := I.subschemeι
  have hzR : z ∈ Set.range i := (range_inverseImageClosure f y.val).symm ▸ hw
  obtain ⟨η, hη, hzη⟩ := exists_generic_specializing i.isClosedEmbedding.isClosed_range hzR
  rw [genericPointsIn_range i] at hη
  obtain ⟨v, hv, rfl⟩ := hη
  obtain ⟨hlen, hd, hcoeff⟩ :=
    FlatCycleFunctoriality.inverseImageMultiplicity q f e he s y v hv
  let η' : CyclePoint X (s + (e : ℤ)) := ⟨i v, hd⟩
  have hm : η' ∈ (flatPull f s e he (Finsupp.single y 1)).support := by
    apply Finsupp.mem_support_iff.mpr
    rw [show flatPull f s e he (Finsupp.single y 1) η' = _ from hcoeff]
    exact_mod_cast (ENat.toNat_pos Module.length_pos.ne' (Module.length_ne_top_iff.mpr hlen)).ne'
  obtain h := hproper x (by simp) η' hm
  exact (properIn_iff_pointwise (isClosed_closure.inter isClosed_closure)).mp h z ⟨hz, hzη⟩

private theorem cycleProduct_single_left_support
    {X Y : Scheme.{u}} [IsNoetherian X] (f : X ⟶ Y) [Flat f]
    (n e : ℕ) (he : PureRelativeDimension f e)
    {r s : ℤ} (x : CyclePoint X r) (y : CyclePoint Y s) :
    ∀ z ∈ (cycleProduct n (Finsupp.single x 1) (flatPull f s e he (Finsupp.single y 1))).support,
      z.val ∈ closure ({x.val} : Set X) ∧ f z.val ∈ closure ({y.val} : Set Y) := by
  classical
  intro z hz
  by_contra hn
  apply Finsupp.mem_support_iff.mp hz
  unfold cycleProduct
  rw [Finsupp.sum_single_index (by simp)]
  simp only [one_mul, Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.smul_apply]
  apply Finset.sum_eq_zero
  intro v hv
  have hfv : f v.val = y.val := by
    by_contra hne
    exact Finsupp.mem_support_iff.mp hv (flatPullSingle_zero_of_image_ne f s e he y v hne)
  suffices hz' : ¬ z.val ∈ genericPointsIn
      (IntersectionSupport (reducedClosureι x.val) (reducedClosureι v.val)) by
    simp [intersectionCycle, hz']
  intro hz'
  have hs := genericPointsIn_subset _ hz'
  change z.val ∈ Set.range (reducedClosureι x.val) ∩ Set.range (reducedClosureι v.val) at hs
  rw [range_reducedClosureι x.val, range_reducedClosureι v.val] at hs
  have hs' := (specializes_iff_mem_closure.mpr hs.2).map f.continuous
  rw [hfv] at hs'
  exact hn ⟨hs.1, hs'.mem_closure⟩

private theorem castCycles_support {X : Scheme.{u}} {r s : ℤ} (h : r = s)
    {c : Cycles X r} (z : CyclePoint X s) (hz : z ∈ (cast (congrArg (Cycles X) h) c).support) :
    ∃ w ∈ c.support, w.val = z.val := by
  subst s
  exact ⟨z, hz, rfl⟩

/-- Properness descends to the pushed generator. In the dimension-drop
case both sides of the cycle formula vanish. -/
private theorem projectionCycle_geometry
    {k : Type u} [Field k] {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y]
    (q : Y ⟶ Spec (.of k)) [LocallyOfFiniteType q] [QuasiCompact q]
    (f : X ⟶ Y) [IsProper f] [Flat f] {nx ny e : ℕ} (hd : ny + e = nx)
    (he : PureRelativeDimension f e)
    {r s : ℤ} (x : CyclePoint X r) (y : CyclePoint Y s)
    (hab : CyclesMeetProperly nx (Finsupp.single x 1) (flatPull f s e he (Finsupp.single y 1))) :
    let d := r + s - ny
    let a := Finsupp.single x 1
    let b := Finsupp.single y 1
    let C := cast (congrArg (Cycles X) (show r + (s + (e : ℤ)) - nx = d by dsimp [d]; omega))
      (cycleProduct nx a (flatPull f s e he b))
    CyclesMeetProperly ny (properPush f r a) b ∧
      (pointDim (f x.val) ≠ pointDim x.val → properPush f d C = cycleProduct ny (properPush f r a) b) := by
  classical
  dsimp only
  let d := r + s - ny
  let C := cycleProduct nx (Finsupp.single x 1) (flatPull f s e he (Finsupp.single y 1))
  have hdeg : r + (s + (e : ℤ)) - nx = d := by dsimp [d]; omega
  have hbound := inverseImage_intersection_dimension_bound q f nx e he x y hab
  rw [hdeg] at hbound
  have hsource (z : CyclePoint X d) (hz : z ∈ (cast (congrArg (Cycles X) hdeg) C).support) :
      z.val ∈ closure ({x.val} : Set X) ∧ f z.val ∈ closure ({y.val} : Set Y) := by
    obtain ⟨w, hw, heq⟩ := castCycles_support hdeg z hz
    exact heq ▸ cycleProduct_single_left_support f nx e he x y w hw
  have hle := pointDim_map_le q f x.val
  obtain heq | hlt := hle.eq_or_lt
  · have hx : HasDimension (pointDim (f x.val)) r := heq.symm ▸ x.property
    refine ⟨?_, fun hn => False.elim (hn heq)⟩
    rw [properPush_single, one_zsmul]
    simp only [pushGenerator, dite_eq_left hx]
    intro w hw v hv
    have hw' := ((Finsupp.mem_support_single _ _ _).mp hw).1
    have hv' := ((Finsupp.mem_support_single _ _ _).mp hv).1
    subst w
    subst v
    apply (properIn_iff_pointwise (isClosed_closure.inter isClosed_closure)).mpr
    intro z hz
    exact image_intersection_dimension_bound q f x.val hbound z hz.1 hz.2
  · have hx : ¬ HasDimension (pointDim (f x.val)) r := fun H =>
      hlt.ne (H.2.trans x.2.2.symm)
    have hzero : properPush f r (Finsupp.single x 1) = 0 := by
      rw [properPush_single]
      simp [pushGenerator, hx]
    rw [hzero]
    refine ⟨by simp [CyclesMeetProperly], fun _ => ?_⟩
    rw [show cycleProduct ny (0 : Cycles Y r) (Finsupp.single y 1) = 0 by simp [cycleProduct]]
    exact pushSupportedCycle_eq_zero_of_dimension_drop q f x.val hlt isClosed_closure hbound _ hsource

/-- For each target coefficient, the restriction of the source integral
component is finite on a neighbourhood of the target point. -/
private theorem finite_near_intersection_coefficient
    {k : Type u} [Field k] {X Y : Scheme.{u}} [IsNoetherian X]
    (q : Y ⟶ Spec (.of k)) [LocallyOfFiniteType q] [QuasiCompact q]
    (f : X ⟶ Y) [IsProper f] [Flat f] {nx ny e : ℕ} (hd : ny + e = nx)
    (he : PureRelativeDimension f e) {r s : ℤ} (x : CyclePoint X r) (y : CyclePoint Y s)
    (hab : CyclesMeetProperly nx (Finsupp.single x 1) (flatPull f s e he (Finsupp.single y 1)))
    (z : CyclePoint Y (r + s - ny)) (hz : z.val ∈ closure ({y.val} : Set Y)) :
    ∃ U : Y.Opens, z.val ∈ U ∧ IsFinite ((reducedClosureι x.val ≫ f) ∣_ U) := by
  let i := reducedClosureι x.val
  let g := i ≫ f
  letI : IsNoetherian (reducedClosure x.val) := noetherianOfFiniteType (i ≫ f ≫ q)
  have hb := inverseImage_intersection_dimension_bound q f nx e he x y hab
  rw [show r + (s + (e : ℤ)) - nx = r + s - ny by omega] at hb
  have hdim : pointDim z.val = dimBound (r + s - ny) := by
    rw [dimBound, ite_eq_left z.2.1, z.2.2]
  refine finiteNear_point_of_dimension_bound q g isClosed_closure ?_ hz hdim
  intro w hw
  rw [← pointDim_closed i w]
  exact hb (i w) (range_reducedClosureι x.val ▸ Set.mem_range_self w) hw

/-- The localization over the base stalk is finite whenever the map is
finite on an open neighbourhood of that stalk's point. -/
private theorem finite_over_stalk_of_finite_restriction {V Y : Scheme.{u}}
    (g : V ⟶ Y) {y : Y} (U : Y.Opens) (hy : y ∈ U) [IsFinite (g ∣_ U)] :
    IsFinite (pullback.snd g (Y.fromSpecStalk y)) := by
  have hU : Set.range (Y.fromSpecStalk y) ⊆ Set.range U.ι := by
    rw [Y.range_fromSpecStalk]
    intro z hz
    have hz' := (show z ⤳ y from hz).mem_open U.isOpen hy
    exact ⟨⟨z, hz'⟩, rfl⟩
  let b := IsOpenImmersion.lift U.ι (Y.fromSpecStalk y) hU
  have hb : b ≫ U.ι = Y.fromSpecStalk y := IsOpenImmersion.lift_fac ..
  have H := (IsPullback.of_hasPullback (g ∣_ U) b).paste_horiz
    (isPullback_morphismRestrict g U).flip
  rw [hb] at H
  let E := H.isoPullback
  rw [← H.isoPullback_inv_snd]
  exact inferInstanceAs (IsFinite (E.inv ≫ pullback.snd (g ∣_ U) b))

/-- A finite restriction near a point supplies a finite algebra model over
the actual target stalk. -/
private theorem affine_model_over_stalk {V Y : Scheme.{u}}
    (g : V ⟶ Y) {y : Y} (U : Y.Opens) (hy : y ∈ U) [IsFinite (g ∣_ U)] :
    ∃ (S : CommRingCat.{u}) (a : Y.presheaf.stalk y ⟶ S) (i : Spec S ⟶ V),
      a.hom.Finite ∧ IsPullback i (Spec.map a) g (Y.fromSpecStalk y) := by
  let A := Y.presheaf.stalk y
  let Z := pullback g (Y.fromSpecStalk y)
  let h : Z ⟶ Spec A := pullback.snd g (Y.fromSpecStalk y)
  letI : IsFinite h := finite_over_stalk_of_finite_restriction g U hy
  letI : IsAffine Z := isAffine_of_isAffineHom h
  let S := Γ(Z, ⊤)
  let a : A ⟶ S := (Scheme.ΓSpecIso A).inv ≫ h.appTop
  let E := Z.isoSpec
  have ha : a.hom.Finite := by
    change (h.appTop.hom.comp (Scheme.ΓSpecIso A).inv.hom).Finite
    exact RingHom.Finite.comp h.finite_appTop
      (RingHom.Finite.of_surjective _ (Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv.symm.surjective)
  have hh : E.hom ≫ Spec.map a = h := by
    dsimp only [a]
    rw [Spec.map_comp, ← Category.assoc, Scheme.isoSpec_hom_naturality,
      Category.assoc, Scheme.isoSpec_Spec_hom A]
    simp
  refine ⟨S, a, E.inv ≫ pullback.fst g (Y.fromSpecStalk y), ha, ?_⟩
  apply (IsPullback.of_hasPullback g (Y.fromSpecStalk y)).of_iso E (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · simp
  · simpa [h] using hh.symm
  · simp
  · simp

/-- A proper pushforward coefficient vanishes when no point of the input
cycle's support maps to the coefficient's point. -/
private theorem properPush_apply_eq_zero_of_no_preimage {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsProper f] {r : ℤ} (c : Cycles X r) (z : CyclePoint Y r)
    (h : ∀ w ∈ c.support, f w.val ≠ z.val) : properPush f r c z = 0 := by
  classical
  by_contra hn
  obtain ⟨w, hw, hzw⟩ := cycleMap_support (properPush f r) c (Finsupp.mem_support_iff.mpr hn)
  rw [properPush_single, one_zsmul] at hzw
  by_cases hd : HasDimension (pointDim (f w.val)) r
  · rw [pushGenerator, dite_eq_left hd] at hzw
    have heq := ((Finsupp.mem_support_single _ _ _).mp hzw).1
    exact h w hw (congrArg Subtype.val heq).symm
  · simp [pushGenerator, hd] at hzw

open private residueDegree_comp from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves
open private residueDegree_preimmersion from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow

/-- On a proper pair of integral generators, compare the two cycles at each
target point of the expected dimension. -/
private theorem cycleProjection_pair
    {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsNoetherian X] [IsNoetherian Y]
    (p : X ⟶ Spec (.of k)) (q : Y ⟶ Spec (.of k)) [Smooth p] [Smooth q]
    (hp : ClassicallyProjective p) (hq : ClassicallyProjective q)
    (f : X ⟶ Y) [Flat f] [IsProper f] (hf : f ≫ q = p)
    (nx ny : ℕ) (hx : topologicalKrullDim X = (nx : WithBot ℕ∞))
    (hy : topologicalKrullDim Y = (ny : WithBot ℕ∞))
    (e : ℕ) (hd : ny + e = nx) (he : PureRelativeDimension f e)
    (r s : ℤ) (x : CyclePoint X r) (y : CyclePoint Y s)
    (hab : CyclesMeetProperly nx (Finsupp.single x 1) (flatPull f s e he (Finsupp.single y 1))) :
    CyclesMeetProperly ny (properPush f r (Finsupp.single x 1)) (Finsupp.single y 1) ∧
    properPush f (r + s - ny)
      (cast (congrArg (Cycles X) (show r + (s + (e : ℤ)) - nx = r + s - ny by omega))
        (cycleProduct nx (Finsupp.single x 1) (flatPull f s e he (Finsupp.single y 1)))) =
      cycleProduct ny (properPush f r (Finsupp.single x 1)) (Finsupp.single y 1) := by
  classical
  letI : IsProper p := ProjectiveMorphismCalculus.isProper_of_classicallyProjective p hp
  letI : IsProper q := ProjectiveMorphismCalculus.isProper_of_classicallyProjective q hq
  obtain ⟨hproper, hdrop⟩ := projectionCycle_geometry q f hd he x y hab
  refine ⟨hproper, ?_⟩
  by_cases heq : pointDim (f x.val) = pointDim x.val
  · let d := r + s - ny
    let B := cycleProduct nx (Finsupp.single x 1) (flatPull f s e he (Finsupp.single y 1))
    have hgrade : r + (s + (e : ℤ)) - nx = d := by dsimp [d]; omega
    let C := cast (congrArg (Cycles X) hgrade) B
    have hfx : HasDimension (pointDim (f x.val)) r := heq.symm ▸ x.property
    have hbound := inverseImage_intersection_dimension_bound q f nx e he x y hab
    rw [hgrade] at hbound
    change properPush f d C = _
    apply Finsupp.ext
    intro z
    have hrhs :
        cycleProduct ny (properPush f r (Finsupp.single x 1)) (Finsupp.single y 1) z =
          (f.residueDegree x.val : ℤ) *
            intersectionCycle d (reducedClosureι (f x.val)) (reducedClosureι y.val) z := by
      rw [properPush_single, one_zsmul]
      simp [d, pushGenerator, hfx, cycleProduct, Finsupp.sum_single_index, Finsupp.smul_apply]
    rw [hrhs]
    by_cases hz : z.val ∈ closure ({f x.val} : Set Y) ∩ closure ({y.val} : Set Y)
    · letI : IsIntegral (reducedClosure x.val) := ChowCycleGroups.reducedClosureIntegral x.val
      let g := reducedClosureι x.val ≫ f
      let η := genericPoint (reducedClosure x.val)
      letI : IsProper g := inferInstanceAs (IsProper (reducedClosureι x.val ≫ f))
      have hgeneric : g η = f x.val := by
        change (reducedClosureι x.val ≫ f) (genericPoint (reducedClosure x.val)) = _
        rw [Scheme.Hom.comp_apply, reducedClosure_genericImage]
      have hdegree : g.residueDegree η = f.residueDegree x.val := by
        change (reducedClosureι x.val ≫ f).residueDegree η = _
        rw [residueDegree_comp, residueDegree_preimmersion (reducedClosureι x.val) η,
          mul_one, reducedClosure_genericImage]
      have hdimImage (w : Y)
          (hw : w ∈ closure ({g η} : Set Y) ∩ closure ({y.val} : Set Y)) :
          pointDim w ≤ dimBound d := by
        rw [hgeneric] at hw
        exact image_intersection_dimension_bound q f x.val hbound w hw.1 hw.2
      obtain ⟨U, hU, hfin⟩ := finite_near_intersection_coefficient q f hd he x y hab z hz.2
      letI : IsFinite (g ∣_ U) := hfin
      obtain ⟨S, a, i, ha, hi⟩ := affine_model_over_stalk g U hU
      have hs := FlatProjectionSourceCoefficient.pushed_intersection_coefficient
        p q f hf nx ny hx hy e he hd r s x y hbound z hz S a ha i hi
      have ht := FlatProjectionTargetCoefficient.finite_model_euler_eq_image_coefficient
        q ny hy g r s y (hgeneric.symm ▸ hfx) hdimImage z (hgeneric.symm ▸ hz) S a ha i hi
      dsimp only at hs ht
      rw [hgeneric, hdegree] at ht
      exact hs.trans ht
    · have hnot : z.val ∉ genericPointsIn
          (IntersectionSupport (reducedClosureι (f x.val)) (reducedClosureι y.val)) := by
        intro hz'
        apply hz
        have h := genericPointsIn_subset _ hz'
        change z.val ∈ Set.range (reducedClosureι (f x.val)) ∩ Set.range (reducedClosureι y.val) at h
        rwa [range_reducedClosureι, range_reducedClosureι] at h
      rw [show intersectionCycle d (reducedClosureι (f x.val)) (reducedClosureι y.val) z = 0 by
        simp [intersectionCycle, hnot], mul_zero]
      apply properPush_apply_eq_zero_of_no_preimage f C z
      intro w hw hwz
      obtain ⟨v, hv, hvw⟩ := castCycles_support hgrade w hw
      obtain ⟨hvX, hvY⟩ := cycleProduct_single_left_support f nx e he x y v hv
      apply hz
      have hspec := (specializes_iff_mem_closure.mpr hvX).map f.continuous
      rw [hvw, hwz] at hspec hvY
      exact ⟨hspec.mem_closure, hvY⟩
  · exact hdrop heq

/-- Proper pushforward satisfies the projection formula with flat pullback. -/
theorem projectionFormula : projectionFormulaType.{u} :=
  projectionFormula_of_generators cycleProjection_pair

/-- Apply the integral projection formula on the components mapping to each target component. -/
theorem componentwiseProjectionFormula : componentwiseProjectionFormulaType.{u} :=
  componentwiseProjectionFormula_of_integral projectionFormula

end
end SchemeFoundations.ChowProjectionForFlatProperMaps
