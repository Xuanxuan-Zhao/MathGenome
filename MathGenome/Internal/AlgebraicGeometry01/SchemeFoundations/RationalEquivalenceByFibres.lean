import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RationalEquivalenceByFibres
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow
import Mathlib.RingTheory.Polynomial.Ideal
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing
open scoped nonZeroDivisors

universe u

namespace SchemeFoundations.RationalEquivalenceByFibres

open Specs.RationalEquivalenceByFibres
  (Line lineMap Endpoint HorizontalComponent horizontalDifferenceZeroType principalIsFibreDifferenceType)
open Specs.ProperPushforwardOnChow (noetherianOfFiniteType)
open Specs.IntegralCurves (genericStalkMap map_genericPoint)
open ChowCycleSpecs DivisorSpecs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

abbrev fibreCycle := @Specs.RationalEquivalenceByFibres.fibreCycle
abbrev projectedDifference := @Specs.RationalEquivalenceByFibres.projectedDifference

open scoped Classical in
private theorem fibreCycle_apply {A T : Scheme.{u}} [IsNoetherian A]
    (q : A ⟶ T) (a : T) (r : ℤ) (x : CyclePoint A r) :
    fibreCycle q a r x =
      if h : x.1 ∈ genericPointsIn (q ⁻¹' {a}) then
        let y := (q.fiberHomeo a).symm ⟨x.1, by obtain ⟨y, _, hy⟩ := h; exact hy ▸ y.property⟩
        ((Module.length ((q.fiber a).presheaf.stalk y)
          ((q.fiber a).presheaf.stalk y)).toNat : ℤ)
      else 0 := by
  classical
  unfold fibreCycle Specs.RationalEquivalenceByFibres.fibreCycle
  rw [dite_eq_left (finite_genericPointsIn (q ⁻¹' {a}))]
  rfl

private theorem singleton_closed_of_section {k : Type u} [Field k] (a : Endpoint k) :
    IsClosed ({a.point} : Set (Line k)) := by
  letI : IsProper (lineMap k) := ProperProjectiveSpace.isProper (Spec (.of k)) 1
  letI : IsProper (a.sectionMap ≫ lineMap k) := a.overBase.symm ▸ inferInstance
  letI : IsProper a.sectionMap := IsProper.of_comp a.sectionMap (lineMap k)
  have h := a.sectionMap.isClosedMap Set.univ isClosed_univ
  rwa [Set.image_univ, show Set.range a.sectionMap = {a.point} by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact congrArg (fun z ↦ a.sectionMap z) (Subsingleton.elim y (closedPoint k))
    · rintro rfl
      exact ⟨closedPoint k, rfl⟩] at h

private theorem proper_projection {k : Type u} [Field k] {P : Scheme.{u}}
    {p : P ⟶ Spec (.of k)} {r : ℤ} (A : HorizontalComponent p r) :
    IsProper A.projection := by
  letI : IsProper (lineMap k) := ProperProjectiveSpace.isProper (Spec (.of k)) 1
  letI := A.closed
  change IsProper (A.ι ≫ pullback.fst _ _)
  infer_instance

private theorem projectedDifference_eq {k : Type u} [Field k] {P : Scheme.{u}}
    {p : P ⟶ Spec (.of k)} {r : ℤ} (a b : Endpoint k) (A : HorizontalComponent p r)
    [IsProper A.projection] :
    projectedDifference p r a b A =
      properPush A.projection r
        (fibreCycle A.parameter a.point r - fibreCycle A.parameter b.point r) := rfl

attribute [local instance] specializationOrder

open private pointDim_add_coheight coheight_eq_zero_iff_generic dominant_of_generic_in_range
  map_comp_of_dimension genericStalkAlgEquiv
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow

private theorem coheight_of_cyclePoint {k : Type u} [Field k] {A : Scheme.{u}} [IsIntegral A]
    (s : A ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
    {r : ℤ} (hA : HasDimension (topologicalKrullDim A) (r + 1))
    (x : CyclePoint A r) : Order.coheight x.val = 1 := by
  obtain ⟨d, h, hd, hh, he⟩ := pointDim_add_coheight s (r + 1).toNat hA.2 x.val
  have hdim : d = r.toNat := by exact_mod_cast hd.symm.trans x.property.2
  rw [hh]
  have hr : 0 ≤ r := x.property.1
  have : h = 1 := by omega
  simp [this]

/-- A point of codimension one in a proper closed fibre is generic in that fibre. -/
private theorem mem_genericPointsIn_fibre {A T : Scheme.{u}} [IsIntegral A] (q : A ⟶ T)
    (a : T) (hη : q (genericPoint A) ≠ a)
    (x : A) (hx : Order.coheight x = 1) :
    x ∈ genericPointsIn (q ⁻¹' {a}) ↔ q x = a := by
  constructor
  · rintro ⟨z, _, rfl⟩
    exact z.property
  · intro hx'
    let z : q ⁻¹' {a} := ⟨x, hx'⟩
    refine ⟨z, ?_, rfl⟩
    change closure {z} ∈ irreducibleComponents (q ⁻¹' {a})
    refine ⟨isIrreducible_singleton.closure, ?_⟩
    intro S hS hzS
    letI : QuasiSober (q ⁻¹' {a} : Set A) := (q.fiberHomeo a).symm.isOpenEmbedding.quasiSober
    let w := hS.genericPoint
    have hw := hS.genericPoint_closure_eq
    have hzw : w ⤳ z := specializes_iff_mem_closure.mpr
      (hw.symm ▸ subset_closure (hzS (subset_closure (Set.mem_singleton z))))
    have hle : x ≤ w.val := hzw.map continuous_subtype_val
    have hEq : x = w.val := by
      by_contra hn
      have hc := Order.coheight_add_one_le (lt_of_le_of_ne hle hn)
      rw [hx] at hc
      have hh : Order.coheight w.val = 0 := by
        exact nonpos_iff_eq_zero.mp ((ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp hc)
      exact hη (((coheight_eq_zero_iff_generic A _).mp hh) ▸ w.property)
    have hzw' : z = w := Subtype.ext hEq
    calc
      S ⊆ closure S := subset_closure
      _ = closure {z} := hw.symm.trans (congrArg (fun v ↦ closure {v}) hzw'.symm)

private theorem specMap_stalkCongr_fromSpecStalk {X : Scheme.{u}} {x y : X} (h : x = y) :
    Spec.map (X.presheaf.stalkCongr (Inseparable.of_eq h)).hom ≫ X.fromSpecStalk x =
      X.fromSpecStalk y := by
  subst y
  simp

/-- The stalk of a scheme-theoretic fibre is the quotient by the extended
maximal ideal at the base point. -/
private theorem fibre_stalk_ker {A T : Scheme.{u}} (q : A ⟶ T) (a : T) (z : q.fiber a) :
    let x := q.fiberι a z
    let h : q x = a := (q.fiberHomeo a z).property
    RingHom.ker ((q.fiberι a).stalkMap z).hom =
      (maximalIdeal (T.presheaf.stalk a)).map
        (((T.presheaf.stalkCongr (Inseparable.of_eq h.symm)).hom ≫ q.stalkMap x).hom) := by
  let F := q.fiber a
  let i := q.fiberι a
  let x := i z
  let h : q x = a := (q.fiberHomeo a z).property
  let R := T.presheaf.stalk a
  let S := A.presheaf.stalk x
  let V := F.presheaf.stalk z
  let φ : R ⟶ S := (T.presheaf.stalkCongr (Inseparable.of_eq h.symm)).hom ≫ q.stalkMap x
  let ψ : S ⟶ V := i.stalkMap z
  let I : Ideal S := (maximalIdeal R).map φ.hom
  change RingHom.ker ψ.hom = I
  have hφ : Spec.map φ ≫ T.fromSpecStalk a = A.fromSpecStalk x ≫ q := by
    dsimp [φ]
    rw [Spec.map_comp_assoc]
    rw [specMap_stalkCongr_fromSpecStalk h.symm, Scheme.SpecMap_stalkMap_fromSpecStalk]
  have hψ : Spec.map ψ ≫ A.fromSpecStalk x = F.fromSpecStalk z ≫ i :=
    Scheme.SpecMap_stalkMap_fromSpecStalk i
  have hle : I ≤ RingHom.ker ψ.hom := by
    let v := F.fromSpecStalk z ≫ q.fiberToSpecResidueField a
    have hc : φ ≫ ψ = T.residue a ≫ Spec.preimage v := by
      apply Spec.map_inj.mp
      apply (cancel_mono (T.fromSpecStalk a)).mp
      calc
        _ = F.fromSpecStalk z ≫ i ≫ q := by
          rw [Spec.map_comp_assoc, hφ, ← Category.assoc, hψ, Category.assoc]
        _ = v ≫ T.fromSpecResidueField a := by rw [q.fiber_fac]; simp [v]
        _ = _ := by simp [Scheme.fromSpecResidueField]
    apply Ideal.map_le_iff_le_comap.mpr
    intro b hb
    change ((φ ≫ ψ) b) = 0
    rw [hc]
    have hb' : T.residue a b = 0 := by
      change IsLocalRing.residue R b = 0
      exact RingHom.mem_ker.mp ((@ker_residue R _ _).symm ▸ hb)
    change (Spec.preimage v) (T.residue a b) = 0
    rw [hb', map_zero]
  let W := S ⧸ I
  haveI : Nontrivial W := Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top
    (RingHom.ker_ne_top ψ.hom) hle)
  haveI : IsLocalRing W := IsLocalRing.of_surjective' (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective
  let π : S ⟶ CommRingCat.of W := CommRingCat.ofHom (Ideal.Quotient.mk I)
  letI : IsLocalHom π.hom := IsLocalHom.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  let τ : T.residueField a ⟶ CommRingCat.of W := CommRingCat.ofHom
    (Ideal.Quotient.lift (maximalIdeal R) (π.hom.comp φ.hom) (fun b hb ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem φ.hom hb)))
  have hτ : T.residue a ≫ τ = φ ≫ π := by
    ext b
    rfl
  let m := Spec.map π ≫ A.fromSpecStalk x
  let l : Spec (.of W) ⟶ F := pullback.lift m (Spec.map τ) (by
    change (Spec.map π ≫ A.fromSpecStalk x) ≫ q =
      Spec.map τ ≫ T.fromSpecResidueField a
    rw [Category.assoc, ← hφ, ← Spec.map_comp_assoc, ← hτ]
    simp [Scheme.fromSpecResidueField, Spec.map_comp])
  have hl : l ≫ i = m := pullback.lift_fst _ _ _
  have hz : l (closedPoint W) = z := by
    apply i.isEmbedding.injective
    change (l ≫ i) (closedPoint W) = x
    rw [hl]
    change A.fromSpecStalk x (Spec.map π (closedPoint W)) = x
    rw [Spec_closedPoint, Scheme.fromSpecStalk_closedPoint]
  let descMap : V ⟶ CommRingCat.of W :=
    (F.presheaf.stalkCongr (Inseparable.of_eq hz.symm)).hom ≫ Scheme.stalkClosedPointTo l
  have hm : Spec.map descMap ≫ F.fromSpecStalk z = l := by
    dsimp only [descMap]
    rw [Spec.map_comp_assoc, specMap_stalkCongr_fromSpecStalk hz.symm,
      Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
  have hfac : ψ ≫ descMap = π := by
    apply Spec.map_inj.mp
    apply (cancel_mono (A.fromSpecStalk x)).mp
    rw [Spec.map_comp_assoc, hψ, reassoc_of% hm, hl]
  apply le_antisymm _ hle
  intro s hs
  have hzero : π s = 0 := by
    rw [← hfac, CommRingCat.comp_apply, RingHom.mem_ker.mp hs, map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mp hzero

private theorem fibre_stalk_length {A T : Scheme.{u}} (q : A ⟶ T) (a : T) (z : q.fiber a) :
    let x := q.fiberι a z
    let h : q x = a := (q.fiberHomeo a z).property
    let I := (maximalIdeal (T.presheaf.stalk a)).map
      (((T.presheaf.stalkCongr (Inseparable.of_eq h.symm)).hom ≫ q.stalkMap x).hom)
    Module.length ((q.fiber a).presheaf.stalk z) ((q.fiber a).presheaf.stalk z) =
      Module.length (A.presheaf.stalk x) ((A.presheaf.stalk x) ⧸ I) := by
  dsimp only
  rw [← fibre_stalk_ker q a z]
  let R := A.presheaf.stalk (q.fiberι a z)
  let S := (q.fiber a).presheaf.stalk z
  let f := ((q.fiberι a).stalkMap z).hom
  have hf : Function.Surjective f := (q.fiberι a).stalkMap_surjective z
  letI : Algebra R S := f.toAlgebra
  let e : (R ⧸ RingHom.ker f) ≃ₗ[R] S :=
    { f.quotientKerEquivOfSurjective hf with
      map_smul' := fun r y ↦ by
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
        change f.quotientKerEquivOfSurjective hf (Ideal.Quotient.mk _ (r * z)) =
          f r * f.quotientKerEquivOfSurjective hf (Ideal.Quotient.mk _ z)
        simp }
  exact (Module.length_eq_of_surjective (M := S) hf).symm.trans e.length_eq.symm

open private genericStalkMap_algebraMap stalkFractionOrder
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves

private theorem stalkMap_injective_of_dominant {A T : Scheme.{u}}
    [IsIntegral A] [IsIntegral T] (q : A ⟶ T) [IsDominant q] (x : A) :
    Function.Injective (q.stalkMap x) := by
  intro r s h
  apply (IsFractionRing.injective (T.presheaf.stalk (q x)) T.functionField)
  apply (genericStalkMap q).hom.injective
  rw [genericStalkMap_algebraMap, genericStalkMap_algebraMap, h]

/-- A presentation of a parameter by local equations for its zero and pole. -/
private def HasFibreEquations {T : Scheme.{u}} [IsIntegral T]
    (t : T.functionField) (a b : T) : Prop := by
  classical
  exact ∀ y : T, ∃ (n d : T.presheaf.stalk y), n ≠ 0 ∧ d ≠ 0 ∧
    t = algebraMap (T.presheaf.stalk y) T.functionField n /
      algebraMap (T.presheaf.stalk y) T.functionField d ∧
    Ideal.span {n} = (if y = a then maximalIdeal (T.presheaf.stalk y) else ⊤) ∧
    Ideal.span {d} = (if y = b then maximalIdeal (T.presheaf.stalk y) else ⊤)

private theorem fibreCycle_eq_localLength {A T : Scheme.{u}} [IsIntegral A] [IsNoetherian A]
    (q : A ⟶ T) (a : T) (r : ℤ) (x : CyclePoint A r)
    (hη : q (genericPoint A) ≠ a) (hx : Order.coheight x.val = 1)
    (n : T.presheaf.stalk (q x.val))
    (hn : Ideal.span {n} = (@ite _ (q x.val = a) (Classical.propDecidable _) (maximalIdeal (T.presheaf.stalk (q x.val))) ⊤)) :
    fibreCycle q a r x =
      ((Ring.ord (A.presheaf.stalk x.val) (q.stalkMap x.val n)).toNat : ℤ) := by
  classical
  have key (z' : q.fiber a) (hx' : HasDimension (pointDim (q.fiberι a z')) r)
      (hx : Order.coheight (q.fiberι a z') = 1)
      (n : T.presheaf.stalk (q (q.fiberι a z')))
      (hn : Ideal.span {n} = maximalIdeal (T.presheaf.stalk (q (q.fiberι a z')))) :
      fibreCycle q a r ⟨q.fiberι a z', hx'⟩ =
        ((Ring.ord (A.presheaf.stalk (q.fiberι a z'))
          (q.stalkMap (q.fiberι a z') n)).toNat : ℤ) := by
    have hy : q (q.fiberι a z') = a := (q.fiberHomeo a z').property
    rw [fibreCycle_apply, dite_eq_left ((mem_genericPointsIn_fibre q a hη _ hx).mpr hy)]
    change ((Module.length ((q.fiber a).presheaf.stalk ((q.fiberHomeo a).symm
        (q.fiberHomeo a z'))) ((q.fiber a).presheaf.stalk
          ((q.fiberHomeo a).symm (q.fiberHomeo a z')))).toNat : ℤ) = _
    rw [(q.fiberHomeo a).symm_apply_apply, fibre_stalk_length]
    let e := T.presheaf.stalkCongr (Inseparable.of_eq hy.symm)
    have he : (maximalIdeal (T.presheaf.stalk a)).map e.hom.hom =
        maximalIdeal (T.presheaf.stalk (q (q.fiberι a z'))) := by
      apply IsLocalRing.map_maximalIdeal_of_surjective
      exact ConcreteCategory.bijective_of_isIso e.hom |>.2
    change ((Module.length _ (_ ⧸ (maximalIdeal _).map (e.hom ≫ _).hom)).toNat : ℤ) = _
    rw [CommRingCat.hom_comp, ← Ideal.map_map, he, ← hn, Ideal.map_span, Set.image_singleton]
    rfl
  by_cases h : q x.val = a
  · rw [ite_eq_left h] at hn
    rcases x with ⟨x, hx'⟩
    have hr : x ∈ Set.range (q.fiberι a) := by rw [q.range_fiberι]; exact h
    obtain ⟨z, rfl⟩ := hr
    exact key z hx' hx n hn
  · rw [fibreCycle_apply, dite_eq_right (fun h' ↦ h ((mem_genericPointsIn_fibre q a hη _ hx).mp h'))]
    rw [ite_eq_right h] at hn
    have hu := (Ideal.span_singleton_eq_top.mp hn).map (q.stalkMap x.val).hom
    rw [Ring.ord_of_isUnit hu]
    rfl

private theorem fibreDifference_eq_order {k : Type u} [Field k] {A T : Scheme.{u}}
    [IsIntegral A] [IsIntegral T] [IsNoetherian A]
    (s : A ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
    (q : A ⟶ T) [IsDominant q] (a b : T)
    (ha : genericPoint T ≠ a) (hb : genericPoint T ≠ b)
    (r : ℤ) (hA : HasDimension (topologicalKrullDim A) (r + 1))
    {t : T.functionField} (ht : HasFibreEquations t a b) (x : CyclePoint A r) :
    (fibreCycle q a r - fibreCycle q b r) x = Scheme.ord (genericStalkMap q t) x.val := by
  have hx := coheight_of_cyclePoint s hA x
  obtain ⟨n, d, hn, hd, he, hna, hdb⟩ := ht (q x.val)
  rw [he, map_div₀, genericStalkMap_algebraMap, genericStalkMap_algebraMap,
    stalkFractionOrder x.val hx, Finsupp.sub_apply]
  · congr 1
    · exact fibreCycle_eq_localLength q a r x ((map_genericPoint q).symm ▸ ha) hx n hna
    · exact fibreCycle_eq_localLength q b r x ((map_genericPoint q).symm ▸ hb) hx d hdb
  · simpa only [map_zero] using (stalkMap_injective_of_dominant q x.val).ne hn
  · simpa only [map_zero] using (stalkMap_injective_of_dominant q x.val).ne hd

private theorem horizontalDifferenceZero_of_principal
    (h : ∀ {k : Type u} [Field k] {P : Scheme.{u}}
      (p : P ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
      (r : ℤ) (a b : Endpoint k), a.point ≠ b.point →
      ∀ A : HorizontalComponent p r,
        letI := A.integral
        letI := A.closed
        letI := proper_projection A
        letI : IsLocallyNoetherian A.scheme :=
          LocallyOfFiniteType.isLocallyNoetherian (A.projection ≫ p)
        letI := noetherianOfFiniteType p
        letI : IsNoetherian A.scheme := noetherianOfFiniteType (A.projection ≫ p)
        ∃ D ∈ PrincipalWeil A.scheme,
          fibreCycle A.parameter a.point r - fibreCycle A.parameter b.point r =
            principalImage r (𝟙 A.scheme) D) :
    horizontalDifferenceZeroType.{u} := by
  intro k _ P p _ _ r a b hab
  letI : IsNoetherian P := noetherianOfFiniteType p
  intro c
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  unfold Finsupp.sum
  apply AddSubgroup.sum_mem
  intro A _
  apply AddSubgroup.zsmul_mem
  letI := A.closed
  letI := A.integral
  letI := proper_projection A
  letI : IsNoetherian A.scheme := noetherianOfFiniteType (A.projection ≫ p)
  obtain ⟨D, hD, he⟩ := h p r a b hab A
  change projectedDifference p r a b A ∈ RationalEquivalence P r
  rw [projectedDifference_eq, he]
  apply ProperPushforwardOnChow.properPushPreserves p A.projection r
  apply AddSubgroup.subset_closure
  exact ⟨A.scheme, 𝟙 _, inferInstance, inferInstance, A.dimension, D, hD, rfl⟩

open _root_.Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts lineIndex)
open _root_.Specs.SchemeFoundations.GluedAffineLines (affineLine projectiveLineModel chart origin)
open Specs.IntegralSchemeDimension (functionFieldAlgebra)
open private projectiveLineModel_isIntegral lineChart_stalkCoordinate
  germToFunctionField_res_apply coordinateFieldEmbedding
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves

private structure LineCharts (k : Type u) [Field k] where
  charts : StandardCharts (Spec (.of k)) 1
  modelIso : projectiveLineModel k ≅ Line k
  affineIso (b : Bool) : affineLine k ≅ (charts.opens (lineIndex b)).toScheme
  chart_eq (b : Bool) :
    (affineIso b).hom ≫ (charts.opens (lineIndex b)).ι = chart k .inversion b ≫ modelIso.hom
  over_base (b : Bool) :
    (affineIso b).hom ≫ (charts.opens (lineIndex b)).ι ≫ lineMap k =
      Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k))
  coordinate (b : Bool) :
    (affineIso b).hom.appTop
      ((charts.opens (lineIndex b)).topIso.inv (charts.coord (lineIndex b) (lineIndex (!b)))) =
      (Scheme.ΓSpecIso _).inv Polynomial.X

private def lineCharts (k : Type u) [Field k] : LineCharts k := Classical.choice (by
  obtain ⟨C⟩ := RelativeProjectiveSpace.standardCharts (Spec (.of k)) 1
  obtain ⟨e, ha⟩ := RelativeProjectiveSpace.projectiveLine k C
  choose a hchart hover hcoord using ha
  exact ⟨⟨C, e, a, hchart, hover, hcoord⟩⟩)

private instance lineIntegral (k : Type u) [Field k] : IsIntegral (Line k) := by
  letI := projectiveLineModel_isIntegral k
  exact IsIntegral.of_isIso (lineCharts k).modelIso.hom

private abbrev LineCharts.U {k : Type u} [Field k] (C : LineCharts k) (b : Bool) :
    (Line k).Opens := C.charts.opens (lineIndex b)

private abbrev LineCharts.j {k : Type u} [Field k] (C : LineCharts k) (b : Bool) :
    affineLine k ⟶ Line k := (C.affineIso b).hom ≫ (C.U b).ι

private instance lineChartIsOpenImmersion {k : Type u} [Field k] (C : LineCharts k) (b : Bool) :
    IsOpenImmersion (C.j b) := inferInstance

private theorem lineChart_range {k : Type u} [Field k] (C : LineCharts k) (b : Bool) :
    Set.range (C.j b) = C.U b := by
  ext y
  exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ ((C.affineIso b).hom z).property,
    fun hy ↦ ⟨(C.affineIso b).inv ⟨y, hy⟩, by simp [LineCharts.j]⟩⟩

private instance chartNonempty {k : Type u} [Field k] (C : LineCharts k) (b : Bool) :
    Nonempty (C.U b) := ⟨(C.affineIso b).hom (origin k)⟩

private abbrev LineCharts.coord {k : Type u} [Field k] (C : LineCharts k) (b : Bool) :
    Γ(Line k, C.U b) := C.charts.coord (lineIndex b) (lineIndex (!b))

private def LineCharts.t {k : Type u} [Field k] (C : LineCharts k) (b : Bool) :
    (Line k).functionField := (Line k).germToFunctionField (C.U b) (C.coord b)

private theorem chartCoordinates_mul {k : Type u} [Field k] (C : LineCharts k) :
    C.t true * C.t false = 1 := by
  let X := Line k
  let W := C.U false ⊓ C.U true
  letI : Nonempty W := ⟨⟨genericPoint X,
    ((genericPoint_spec X).mem_open_set_iff (C.U false).isOpen).mpr (by
      exact ⟨C.j false (origin k), trivial, ((C.affineIso false).hom (origin k)).property⟩),
    ((genericPoint_spec X).mem_open_set_iff (C.U true).isOpen).mpr (by
      exact ⟨C.j true (origin k), trivial, ((C.affineIso true).hom (origin k)).property⟩)⟩⟩
  have H :
      X.presheaf.map (homOfLE (inf_le_right : W ≤ C.U true)).op (C.coord true) *
        X.presheaf.map (homOfLE (inf_le_left : W ≤ C.U false)).op (C.coord false) = 1 :=
    RelativeProjectiveSpace.projectiveLine_reciprocal (Spec (.of k)) C.charts
  have H' := congrArg (X.germToFunctionField W) H
  rw [map_mul, map_one, germToFunctionField_res_apply, germToFunctionField_res_apply] at H'
  exact H'

private def chartCoordinateAt {k : Type u} [Field k] (C : LineCharts k) (b : Bool)
    (z : affineLine k) : (Line k).presheaf.stalk (C.j b z) :=
  (Line k).presheaf.germ (C.U b) (C.j b z) ((C.affineIso b).hom z).property (C.coord b)

private theorem chartCoordinateAt_map {k : Type u} [Field k] (C : LineCharts k) (b : Bool)
    (z : affineLine k) :
    (C.j b).stalkMap z (chartCoordinateAt C b z) =
      StructureSheaf.toStalk (Polynomial k) z Polynomial.X :=
  lineChart_stalkCoordinate C.charts b (C.affineIso b) (C.coordinate b) z

private theorem algebraMap_chartCoordinateAt {k : Type u} [Field k] (C : LineCharts k)
    (b : Bool) (z : affineLine k) :
    algebraMap ((Line k).presheaf.stalk (C.j b z)) (Line k).functionField
      (chartCoordinateAt C b z) = C.t b :=
  (Line k).algebraMap_germ_eq_germToFunctionField ((C.affineIso b).hom z).property (C.coord b)

private def scalarAt {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) (x : X) :
    k →+* X.presheaf.stalk x :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫ X.presheaf.Γgerm x).hom

private theorem scalarAt_natural {k : Type u} [Field k] {X Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) (g : X ⟶ Y) (z : X) (c : k) :
    g.stalkMap z (scalarAt p (g z) c) = scalarAt (g ≫ p) z c := by
  have h : Y.presheaf.Γgerm (g z) ≫ g.stalkMap z = g.appTop ≫ X.presheaf.Γgerm z := by
    simpa only [Scheme.Hom.germ_stalkMap, Scheme.Hom.appTop, TopCat.Presheaf.Γgerm]
      using (show Y.presheaf.germ ⊤ (g z) trivial ≫ g.stalkMap z =
        g.app ⊤ ≫ X.presheaf.germ ⊤ z trivial by
      rw [Scheme.Hom.germ_stalkMap]
      exact congrArg (fun e ↦ g.app ⊤ ≫ e) (by
        convert TopCat.Presheaf.germ_res X.presheaf (homOfLE (show g ⁻¹ᵁ ⊤ ≤ ⊤ from le_top)) z
          (show z ∈ g ⁻¹ᵁ ⊤ from trivial) using 1
        rw [Scheme.Hom.preimage_top]
        simp))
  change ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫
    Y.presheaf.Γgerm (g z) ≫ g.stalkMap z) c =
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (g ≫ p).appTop ≫ X.presheaf.Γgerm z) c
  rw [h, Scheme.Hom.comp_appTop, Category.assoc]

private theorem scalarAt_chart {k : Type u} [Field k] (C : LineCharts k) (b : Bool)
    (z : affineLine k) (c : k) :
    (C.j b).stalkMap z (scalarAt (lineMap k) (C.j b z) c) =
      StructureSheaf.toStalk (Polynomial k) z (Polynomial.C c) := by
  rw [scalarAt_natural, show C.j b ≫ lineMap k = _ by
    simpa only [LineCharts.j, Category.assoc] using C.over_base b]
  unfold scalarAt
  rw [← Scheme.ΓSpecIso_inv_naturality_assoc]
  rfl

private theorem algebraMap_scalarAt {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) (x : X) (c : k) :
    letI := functionFieldAlgebra p
    algebraMap (X.presheaf.stalk x) X.functionField (scalarAt p x c) =
      algebraMap k X.functionField c := by
  letI := functionFieldAlgebra p
  letI : Nonempty (⊤ : X.Opens) := ⟨⟨x, trivial⟩⟩
  exact X.algebraMap_germ_eq_germToFunctionField (U := ⊤) (show x ∈ (⊤ : X.Opens) from trivial)
    (((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop) c)

private def affineEndpoint {k : Type u} [Field k] (C : LineCharts k) (b : Bool) (c : k) :
    Endpoint k where
  sectionMap := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom c)) ≫ C.j b
  overBase := by
    rw [Category.assoc, show C.j b ≫ lineMap k = _ by
      simpa only [LineCharts.j, Category.assoc] using C.over_base b, ← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext d
    exact Polynomial.eval_C

private abbrev finiteEndpoint {k : Type u} [Field k] (C : LineCharts k) (c : k) : Endpoint k :=
  affineEndpoint C false c

private abbrev infinityEndpoint {k : Type u} [Field k] (C : LineCharts k) : Endpoint k :=
  affineEndpoint C true 0

private def affinePoint {k : Type u} [Field k] (c : k) : affineLine k :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom c)) (closedPoint k)

private theorem affinePoint_asIdeal {k : Type u} [Field k] (c : k) :
    (affinePoint c).asIdeal = Ideal.span {Polynomial.X - Polynomial.C c} := by
  change (maximalIdeal k).comap (Polynomial.evalRingHom c) = _
  rw [IsLocalRing.maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot, Polynomial.ker_evalRingHom]

private theorem endpoint_point {k : Type u} [Field k] (C : LineCharts k) (b : Bool) (c : k) :
    (affineEndpoint C b c).point = C.j b (affinePoint c) := rfl

private theorem affineCoordinate_span {k : Type u} [Field k] (z : affineLine k) (c : k) :
    Ideal.span {StructureSheaf.toStalk (Polynomial k) z (Polynomial.X - Polynomial.C c)} =
      @ite _ (z = affinePoint c) (Classical.propDecidable _) (maximalIdeal ((affineLine k).presheaf.stalk z)) ⊤ := by
  classical
  let R := (affineLine k).presheaf.stalk z
  let f := (StructureSheaf.toStalk (Polynomial k) z).hom
  letI : Algebra (Polynomial k) R := f.toAlgebra
  letI : IsLocalization.AtPrime R z.asIdeal := StructureSheaf.IsLocalization.to_stalk _ _
  by_cases hz : z = affinePoint c
  · rw [ite_eq_left hz, ← Set.image_singleton, ← Ideal.map_span]
    change (Ideal.span {Polynomial.X - Polynomial.C c}).map (algebraMap (Polynomial k) R) = _
    rw [← affinePoint_asIdeal, ← hz]
    exact IsLocalization.AtPrime.map_eq_maximalIdeal z.asIdeal R
  · rw [ite_eq_right hz, Ideal.span_singleton_eq_top]
    apply (IsLocalization.AtPrime.isUnit_to_map_iff R z.asIdeal _).mpr
    intro h
    have hm : (affinePoint c).asIdeal.IsMaximal := by
      rw [affinePoint_asIdeal]
      exact PrincipalIdealRing.isMaximal_of_irreducible (Polynomial.irreducible_X_sub_C c)
    have hle : (affinePoint c).asIdeal ≤ z.asIdeal := by
      rw [affinePoint_asIdeal, Ideal.span_singleton_le_iff_mem]
      exact h
    exact hz (PrimeSpectrum.ext (hm.eq_of_le z.isPrime.ne_top hle).symm)

private theorem chartCoordinate_span {k : Type u} [Field k] (C : LineCharts k)
    (b : Bool) (z : affineLine k) (c : k) :
    Ideal.span {chartCoordinateAt C b z - scalarAt (lineMap k) (C.j b z) c} =
      @ite _ (z = affinePoint c) (Classical.propDecidable _) (maximalIdeal ((Line k).presheaf.stalk (C.j b z))) ⊤ := by
  classical
  let e := (asIso ((C.j b).stalkMap z)).commRingCatIsoToRingEquiv
  apply e.idealComapOrderIso.symm.injective
  change Ideal.map e.toRingHom _ = Ideal.map e.toRingHom _
  rw [Ideal.map_span, Set.image_singleton]
  change Ideal.span {(C.j b).stalkMap z (chartCoordinateAt C b z -
    scalarAt (lineMap k) (C.j b z) c)} = _
  rw [map_sub, chartCoordinateAt_map, scalarAt_chart, ← map_sub (StructureSheaf.toStalk (Polynomial k) z).hom, affineCoordinate_span]
  split
  · exact (IsLocalRing.map_maximalIdeal_of_surjective e.toRingHom e.surjective).symm
  · rw [Ideal.map_top]

private theorem in_rightChart_of_not_leftChart {k : Type u} [Field k] (C : LineCharts k)
    {y : Line k} (hy : y ∉ C.U false) : y ∈ C.U true := by
  have h : y ∈ ⨆ i, C.charts.opens i := by rw [C.charts.cover]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp h
  fin_cases i
  · exact (hy hi).elim
  · exact hi

private theorem not_leftChart_iff {k : Type u} [Field k] (C : LineCharts k)
    (y : Line k) : y ∉ C.U false ↔ y = (infinityEndpoint C).point := by
  classical
  have hcomp (z : affineLine k) :
      C.j true z ∉ C.U false ↔ z = affinePoint (0 : k) := by
    have hU : C.j true z ∈ C.U true := ((C.affineIso true).hom z).property
    have hb := RelativeProjectiveSpace.standardCharts_overlapOpen C.charts 1 0
    have ht : C.j true z ∈ C.U false ↔ IsUnit (chartCoordinateAt C true z) := by
      unfold chartCoordinateAt
      rw [← (Line k).mem_basicOpen (C.coord true) _ hU]
      change _ ↔ C.j true z ∈ (Line k).basicOpen (C.charts.coord 1 0)
      rw [hb]
      exact ⟨fun h ↦ ⟨hU, h⟩, fun h ↦ h.2⟩
    rw [ht, ← Ideal.span_singleton_eq_top]
    have hsp := chartCoordinate_span C true z (0 : k)
    rw [map_zero, sub_zero] at hsp
    rw [hsp]
    split <;> simp_all [Ideal.IsMaximal.ne_top]
  constructor
  · intro hy
    have hr : y ∈ Set.range (C.j true) := by
      rw [lineChart_range]; exact in_rightChart_of_not_leftChart C hy
    obtain ⟨z, rfl⟩ := hr
    rw [(hcomp z).mp hy, endpoint_point]
  · rintro rfl
    exact (hcomp (affinePoint (0 : k))).mpr rfl

private theorem finite_ne_infinity {k : Type u} [Field k] (C : LineCharts k) (c : k) :
    (finiteEndpoint C c).point ≠ (infinityEndpoint C).point := by
  intro h
  exact ((not_leftChart_iff C _).mpr h) ((C.affineIso false).hom (affinePoint c)).property

private theorem genericPoint_ne_endpoint {k : Type u} [Field k] (C : LineCharts k) (a : Endpoint k) :
    genericPoint (Line k) ≠ a.point := by
  intro he
  have h : ({a.point} : Set (Line k)) = Set.univ :=
    (singleton_closed_of_section a).closure_eq.symm.trans
      (he ▸ genericPoint_closure (α := Line k))
  have h0 : (finiteEndpoint C 0).point = a.point := by rw [← Set.mem_singleton_iff, h]; trivial
  have hInf : (infinityEndpoint C).point = a.point := by rw [← Set.mem_singleton_iff, h]; trivial
  exact finite_ne_infinity C 0 (h0.trans hInf.symm)

private theorem endpoint_eq_finite_or_infinity {k : Type u} [Field k] (C : LineCharts k)
    (a : Endpoint k) :
    a.point = (infinityEndpoint C).point ∨ ∃ c : k, a.point = (finiteEndpoint C c).point := by
  by_cases ha : a.point ∈ C.U false
  · right
    have h : Set.range a.sectionMap ⊆ Set.range (C.j false) := by
      rw [lineChart_range]
      rintro _ ⟨z, rfl⟩
      rw [Subsingleton.elim z (closedPoint k)]
      exact ha
    let f := IsOpenImmersion.lift (C.j false) a.sectionMap h
    have hf : f ≫ C.j false = a.sectionMap := IsOpenImmersion.lift_fac _ _ _
    let e := Spec.preimage f
    have he : Spec.map e = f := Spec.map_preimage f
    have hC : CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k) ≫ e = 𝟙 _ := by
      apply Spec.map_inj.mp
      have hbase : C.j false ≫ lineMap k =
          Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k)) := by
        simpa only [LineCharts.j, Category.assoc] using C.over_base false
      rw [Spec.map_comp, he, ← hbase, ← Category.assoc, hf, a.overBase, Spec.map_id]
    let c := e Polynomial.X
    have hEval : e = CommRingCat.ofHom (Polynomial.evalRingHom c) := by
      ext : 1
      apply Polynomial.ringHom_ext
      · intro d
        exact (congrArg (fun m : CommRingCat.of k ⟶ CommRingCat.of k ↦ m d) hC).trans
          Polynomial.eval_C.symm
      · exact (Polynomial.eval_X (x := c)).symm
    use c
    change a.sectionMap (closedPoint k) =
      (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom c)) ≫ C.j false) (closedPoint k)
    rw [← hEval, he, hf]
  · exact Or.inl ((not_leftChart_iff C _).mp ha)

private theorem finiteParameter_equations {k : Type u} [Field k] (C : LineCharts k) (c : k) :
    letI := functionFieldAlgebra (lineMap k)
    HasFibreEquations (C.t false - algebraMap k (Line k).functionField c)
      (finiteEndpoint C c).point (infinityEndpoint C).point := by
  classical
  let X := Line k
  letI := functionFieldAlgebra (lineMap k)
  intro y
  by_cases hy : y ∈ C.U false
  · have hr : y ∈ Set.range (C.j false) := by rw [lineChart_range]; exact hy
    obtain ⟨z, rfl⟩ := hr
    let n := chartCoordinateAt C false z - scalarAt (lineMap k) (C.j false z) c
    have hne : n ≠ 0 := by
      have hmap : (C.j false).stalkMap z n =
          StructureSheaf.toStalk (Polynomial k) z (Polynomial.X - Polynomial.C c) := by
        simp only [n, map_sub, chartCoordinateAt_map, scalarAt_chart]
      let R := (affineLine k).presheaf.stalk z
      letI : Algebra (Polynomial k) R := (StructureSheaf.toStalk (Polynomial k) z).hom.toAlgebra
      letI : IsLocalization.AtPrime R z.asIdeal := StructureSheaf.IsLocalization.to_stalk _ _
      have hdom : z.asIdeal.primeCompl ≤ nonZeroDivisors (Polynomial k) :=
        fun a ha ↦ mem_nonZeroDivisors_of_ne_zero (fun he ↦ ha (he ▸ z.asIdeal.zero_mem))
      have hnon : algebraMap (Polynomial k) R (Polynomial.X - Polynomial.C c) ≠ 0 := by
        simpa only [map_zero] using (IsLocalization.injective R hdom).ne
          (Polynomial.X_sub_C_ne_zero c)
      intro h
      apply hnon
      change StructureSheaf.toStalk (Polynomial k) z (Polynomial.X - Polynomial.C c) = 0
      rw [← hmap, h, map_zero]
    refine ⟨n, 1, hne, one_ne_zero, ?_, ?_, ?_⟩
    · simp only [n, map_sub, map_one, div_one, algebraMap_chartCoordinateAt, algebraMap_scalarAt]
    · rw [show Ideal.span {n} = _ from chartCoordinate_span C false z c, endpoint_point]
      rw [((C.j false).isEmbedding.injective.eq_iff)]
    · have hn := mt ((not_leftChart_iff C _).mpr) (not_not_intro hy)
      rw [ite_eq_right hn, Ideal.span_singleton_one]
  · have hInf := (not_leftChart_iff C y).mp hy
    rw [hInf, endpoint_point]
    let z := affinePoint (0 : k)
    let s := chartCoordinateAt C true z
    let R := X.presheaf.stalk (C.j true z)
    let n : R := 1 - scalarAt (lineMap k) (C.j true z) c * s
    have hs : Ideal.span {s} = maximalIdeal R := by
      have H := chartCoordinate_span C true z (0 : k)
      rw [map_zero, sub_zero, ite_eq_left (show z = affinePoint 0 from rfl)] at H
      exact H
    have hmem : s ∈ maximalIdeal R := hs ▸ Ideal.subset_span (Set.mem_singleton s)
    have hu : IsUnit n := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _
      ((maximalIdeal R).mul_mem_left _ hmem)
    have hs0 : s ≠ 0 := by
      intro he
      have H : C.t true = 0 := by
        rw [← algebraMap_chartCoordinateAt C true z]
        change algebraMap R X.functionField s = 0
        rw [he, map_zero]
      simpa [H] using chartCoordinates_mul C
    refine ⟨n, s, hu.ne_zero, hs0, ?_, ?_, ?_⟩
    · rw [show n = _ from rfl, map_sub, map_one, map_mul, algebraMap_scalarAt,
        show s = _ from rfl, algebraMap_chartCoordinateAt]
      have H := chartCoordinates_mul C
      have Hne : C.t true ≠ 0 := left_ne_zero_of_mul (H.symm ▸ one_ne_zero)
      apply (eq_div_iff Hne).mpr
      rw [sub_mul, mul_comm (C.t false), H]
    · change Ideal.span {n} =
        if (infinityEndpoint C).point = (finiteEndpoint C c).point then maximalIdeal R else ⊤
      rw [ite_eq_right (finite_ne_infinity C c).symm]
      exact Ideal.span_singleton_eq_top.mpr hu
    · change Ideal.span {s} = if (infinityEndpoint C).point = (infinityEndpoint C).point
          then maximalIdeal R else ⊤
      rw [ite_eq_left rfl]
      exact hs

private theorem finiteParameter_ne_zero {k : Type u} [Field k] (C : LineCharts k) (c : k) :
    letI := functionFieldAlgebra (lineMap k)
    C.t false - algebraMap k (Line k).functionField c ≠ 0 := by
  letI := functionFieldAlgebra (lineMap k)
  obtain ⟨n, d, hn, hd, he, _, _⟩ := finiteParameter_equations C c
    (finiteEndpoint C c).point
  rw [he]
  exact div_ne_zero
    (by simpa only [map_zero] using (IsFractionRing.injective _ (Line k).functionField).ne hn)
    (by simpa only [map_zero] using (IsFractionRing.injective _ (Line k).functionField).ne hd)

open private flat_fromSpecStalk from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves
open private fromSpecStalk_dominant genericStalkMap_isIso_of_flat_preimmersion
  integral_image genericStalkMap_congr principalImage_eq_properPush properPush_cutWeil
  properPush_congr from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow
open private genericRestriction genericRestriction_hom
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.NormalCurveExtension
open Specs.IntegralSchemeDimension (functionFieldAlgebra)

private theorem fibreDifference_eq_cut {k : Type u} [Field k] {A T : Scheme.{u}}
    [IsIntegral A] [IsIntegral T] [IsNoetherian A]
    (s : A ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
    (q : A ⟶ T) [IsDominant q] (a b : T)
    (ha : genericPoint T ≠ a) (hb : genericPoint T ≠ b)
    (r : ℤ) (hA : HasDimension (topologicalKrullDim A) (r + 1))
    {t : T.functionField} (ht : HasFibreEquations t a b) (ht0 : t ≠ 0) :
    fibreCycle q a r - fibreCycle q b r =
      cutCycle r ((principalWeilOf A (CartierAndWeilDivisors.principalWeilLocallyFinite A))
        (Additive.ofMul (Units.mk0 (genericStalkMap q t)
          (by simpa only [map_zero] using (genericStalkMap q).hom.injective.ne ht0)))).val := by
  ext x
  exact fibreDifference_eq_order s q a b ha hb r hA ht x

private theorem principalImage_id_eq_cut {k : Type u} [Field k] {A : Scheme.{u}}
    (s : A ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
    [IsIntegral A] {r : ℤ} (hd : HasDimension (topologicalKrullDim A) (r + 1)) :
    letI := noetherianOfFiniteType s
    ∀ D : WeilDiv A, principalImage r (𝟙 A) D = cutCycle r D.val := by
  letI := noetherianOfFiniteType s
  intro D
  rw [principalImage_eq_properPush s (𝟙 A) r hd D, ProperPushforwardOnChow.properPushId]
  rfl

private theorem finite_difference_is_principal {k : Type u} [Field k] {P : Scheme.{u}}
    (p : P ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (r : ℤ) (C : LineCharts k) (A : HorizontalComponent p r) (a : Endpoint k) :
    letI := A.integral
    letI := A.closed
    letI := proper_projection A
    letI : IsNoetherian A.scheme := noetherianOfFiniteType (A.projection ≫ p)
    ∃ D ∈ PrincipalWeil A.scheme,
      fibreCycle A.parameter a.point r - fibreCycle A.parameter (infinityEndpoint C).point r =
        principalImage r (𝟙 A.scheme) D := by
  letI := A.integral
  letI := A.closed
  letI := proper_projection A
  letI := A.dominant
  let s := A.projection ≫ p
  letI : IsNoetherian A.scheme := noetherianOfFiniteType s
  rcases endpoint_eq_finite_or_infinity C a with he | ⟨c, he⟩
  · use 0, (PrincipalWeil A.scheme).zero_mem
    rw [he, sub_self, principalImage_id_eq_cut s A.dimension]
    ext x
    rfl
  · letI := functionFieldAlgebra (lineMap k)
    let t := C.t false - algebraMap k (Line k).functionField c
    let u := Units.mk0 (genericStalkMap A.parameter t)
      (by simpa only [map_zero] using
        (genericStalkMap A.parameter).hom.injective.ne (finiteParameter_ne_zero C c))
    let D := principalWeilOf A.scheme (CartierAndWeilDivisors.principalWeilLocallyFinite A.scheme)
      (Additive.ofMul u)
    refine ⟨D, ⟨u, fun _ ↦ rfl⟩, ?_⟩
    rw [he, principalImage_id_eq_cut s A.dimension]
    exact fibreDifference_eq_cut s A.parameter _ _
      (genericPoint_ne_endpoint C (finiteEndpoint C c))
      (genericPoint_ne_endpoint C (infinityEndpoint C))
      r A.dimension (finiteParameter_equations C c) (finiteParameter_ne_zero C c)

theorem horizontalDifferenceZero : horizontalDifferenceZeroType.{u} := by
  apply horizontalDifferenceZero_of_principal
  intro k _ P p _ _ r a b _ A
  letI := A.integral
  letI := A.closed
  letI := proper_projection A
  let s := A.projection ≫ p
  letI : IsNoetherian A.scheme := noetherianOfFiniteType s
  let C := lineCharts k
  obtain ⟨D, hD, hDa⟩ := finite_difference_is_principal p r C A a
  obtain ⟨E, hE, hEb⟩ := finite_difference_is_principal p r C A b
  refine ⟨D - E, (PrincipalWeil A.scheme).sub_mem hD hE, ?_⟩
  rw [← sub_sub_sub_cancel_right (fibreCycle A.parameter a.point r)
    (fibreCycle A.parameter b.point r) (fibreCycle A.parameter (infinityEndpoint C).point r),
    hDa, hEb, principalImage_id_eq_cut s A.dimension, principalImage_id_eq_cut s A.dimension,
    principalImage_id_eq_cut s A.dimension]
  ext x
  rfl

private theorem genericGraph {k : Type u} [Field k] {P Z : Scheme.{u}} [IsIntegral Z]
    (p : P ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (i : Z ⟶ P) [IsClosedImmersion i] (r : ℤ)
    (hd : HasDimension (topologicalKrullDim Z) (r + 1))
    (b : Spec Z.functionField ⟶ Line k) [IsDominant b]
    (hb : Z.fromSpecStalk (genericPoint Z) ≫ (i ≫ p) = b ≫ lineMap k) :
    ∃ A : HorizontalComponent p r,
      letI := A.integral
      ∃ (g : A.scheme ⟶ Z) (_ : IsProper g) (_ : IsDominant g)
        (_ : IsIso (genericStalkMap g))
        (l : Spec Z.functionField ⟶ A.scheme) (_ : IsDominant l),
        l ≫ g = Z.fromSpecStalk (genericPoint Z) ∧
          l ≫ A.parameter = b ∧ g ≫ i = A.projection := by
  letI : IsProper (lineMap k) := ProperProjectiveSpace.isProper (Spec (.of k)) 1
  let f := Z.fromSpecStalk (genericPoint Z)
  let Y := pullback (i ≫ p) (lineMap k)
  let e : Spec Z.functionField ⟶ Y := pullback.lift f b hb
  letI : QuasiCompact e := ⟨fun U _ _ ↦ Set.Finite.isCompact (Set.toFinite (e ⁻¹' U))⟩
  let G := e.image
  letI : IsIntegral G := integral_image e
  let l := e.toImage
  let g := e.imageι ≫ pullback.fst (i ≫ p) (lineMap k)
  let q := e.imageι ≫ pullback.snd (i ≫ p) (lineMap k)
  have hg : l ≫ g = f := by simp [l, g, ← Category.assoc, e]
  have hq : l ≫ q = b := by simp [l, q, ← Category.assoc, e]
  letI : IsDominant g := dominant_of_generic_in_range g ⟨l (closedPoint Z.functionField), by
    change (l ≫ g) (closedPoint Z.functionField) = genericPoint Z
    rw [hg, Scheme.fromSpecStalk_closedPoint]⟩
  letI : IsDominant q := ⟨(hq.symm ▸ b.denseRange).mono (Set.range_comp_subset_range l q)⟩
  letI : IsDominant f := fromSpecStalk_dominant Z _
  letI : Flat f := flat_fromSpecStalk Z _
  letI : IsIso (genericStalkMap f) := genericStalkMap_isIso_of_flat_preimmersion f
  have hcomp : genericStalkMap g ≫ genericStalkMap l = genericStalkMap f := by
    rw [← IntegralCurves.genericStalkMap_comp]
    exact genericStalkMap_congr hg
  letI : IsIso (genericStalkMap g) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    refine ⟨(genericStalkMap g).hom.injective, fun y ↦ ?_⟩
    obtain ⟨x, hx⟩ := (ConcreteCategory.bijective_of_isIso (genericStalkMap f)).2
      (genericStalkMap l y)
    exact ⟨x, (genericStalkMap l).hom.injective (by
      change (genericStalkMap g ≫ genericStalkMap l) x = _
      rw [hcomp, hx])⟩
  letI : IsProper g := by
    change IsProper (e.imageι ≫ pullback.fst _ _)
    infer_instance
  have hdim : topologicalKrullDim G = topologicalKrullDim Z := by
    letI := functionFieldAlgebra (i ≫ p)
    letI := functionFieldAlgebra (g ≫ (i ≫ p))
    obtain ⟨d, hd, hd'⟩ := IntegralSchemeDimension.dimension k Z (i ≫ p)
    obtain ⟨d', hg', hg''⟩ := IntegralSchemeDimension.dimension k G (g ≫ (i ≫ p))
    have h := (genericStalkAlgEquiv (i ≫ p) g).trdeg_eq
    rw [hd', hg''] at h
    have hdd : d = d' := by exact_mod_cast h
    rw [hg', hd, hdd]
  let j := (pullbackRightPullbackFstIso p (lineMap k) i).inv ≫
    pullback.snd i (pullback.fst p (lineMap k))
  let A : HorizontalComponent p r :=
    { scheme := G, ι := e.imageι ≫ j, closed := by dsimp [j]; infer_instance
      integral := inferInstance, dimension := ⟨hd.1, hdim.trans hd.2⟩
      dominant := by
        change IsDominant ((e.imageι ≫ j) ≫ pullback.snd _ _)
        simpa [j, Category.assoc, q] using (inferInstance : IsDominant q) }
  have hAq : A.parameter = q := by
    change (e.imageι ≫ j) ≫ pullback.snd _ _ = _
    simp [j, Category.assoc, q]
  have hAg : A.projection = g ≫ i := by
    change (e.imageι ≫ j) ≫ pullback.fst _ _ = _
    simp [j, Category.assoc, g]
  exact ⟨A, g, inferInstance, inferInstance, inferInstance, l, inferInstance,
    hg, hAq.symm ▸ hq, hAg.symm⟩

private theorem norm_genericMap_of_iso {A Z : Scheme.{u}} [IsIntegral A] [IsIntegral Z]
    (g : A ⟶ Z) [IsDominant g] [IsIso (genericStalkMap g)] (x : Z.functionField) :
    letI := (genericStalkMap g).hom.toAlgebra
    Algebra.norm Z.functionField (genericStalkMap g x) = x := by
  letI := (genericStalkMap g).hom.toAlgebra
  let e : Z.functionField ≃ₐ[Z.functionField] A.functionField :=
    { (asIso (genericStalkMap g)).commRingCatIsoToRingEquiv with commutes' := fun _ ↦ rfl }
  have hfr : Module.finrank Z.functionField A.functionField = 1 :=
    e.toLinearEquiv.finrank_eq.symm.trans (Module.finrank_self _)
  change Algebra.norm Z.functionField (algebraMap Z.functionField A.functionField x) = x
  rw [Algebra.norm_algebraMap, hfr, pow_one]

private theorem push_divisor_birational {k : Type u} [Field k] {A Z : Scheme.{u}}
    [IsIntegral A] [IsIntegral Z] (s : Z ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
    (g : A ⟶ Z) [IsProper g] [IsDominant g] [IsIso (genericStalkMap g)]
    (r : ℤ) (hA : HasDimension (topologicalKrullDim A) (r + 1))
    (hZ : HasDimension (topologicalKrullDim Z) (r + 1)) (u : Z.functionFieldˣ) :
    letI : IsNoetherian Z := noetherianOfFiniteType s
    letI : IsNoetherian A := noetherianOfFiniteType (g ≫ s)
    ∀ (D : WeilDiv Z) (E : WeilDiv A),
      (∀ z, D.val z = Scheme.ord u.val z) →
      (∀ a, E.val a = Scheme.ord (genericStalkMap g u.val) a) →
      properPush g r (cutCycle r E.val) = cutCycle r D.val := by
  letI : IsNoetherian Z := noetherianOfFiniteType s
  letI : IsNoetherian A := noetherianOfFiniteType (g ≫ s)
  intro D E hD hE
  have he : topologicalKrullDim A = topologicalKrullDim Z := hA.2.trans hZ.2.symm
  letI := (genericStalkMap g).hom.toAlgebra
  have H := (ProperPushforwardOnChow.pushPrincipalNorm s g he).2
    (Units.map (genericStalkMap g).hom.toMonoidHom u) E hE
  rw [properPush_cutWeil s g r hA E]
  apply congrArg (cutCycle r)
  ext z
  change AlgebraicCycle.map g pointDim pointDim E.val z = D.val z
  rw [H, hD]
  change Scheme.ord (Algebra.norm Z.functionField (genericStalkMap g u.val)) z = _
  rw [norm_genericMap_of_iso]

theorem principalIsFibreDifference : principalIsFibreDifferenceType.{u} := by
  classical
  intro k _ P Z p _ _ i _ _ r hd
  letI : IsNoetherian P := noetherianOfFiniteType p
  let s := i ≫ p
  letI : IsNoetherian Z := noetherianOfFiniteType s
  intro D hD
  obtain ⟨u, hu⟩ := hD
  letI := functionFieldAlgebra s
  by_cases h : IsAlgebraic k u.val
  · left
    have hzero : D = 0 := by
      apply Subtype.ext
      ext z
      exact (hu z).trans
        (PrincipalDivisorsOnProperIntegralCurves.order_eq_zero_of_isAlgebraic s u h z)
    rw [hzero, principalImage_eq_properPush p i r hd]
    have hz : cutCycle r (0 : AlgebraicCycle Z ℤ) = 0 := by ext x; rfl
    exact (congrArg (properPush i r) hz).trans (map_zero _)
  · right
    let C := lineCharts k
    let t := C.t false
    letI := functionFieldAlgebra (lineMap k)
    obtain ⟨e, he⟩ := coordinateFieldEmbedding (lineMap k) s (C.U false) (C.affineIso false)
      (C.coord false) (C.over_base false) (C.coordinate false) u.val h
    let b := Spec.map (CommRingCat.ofHom e.toRingHom) ≫ (Line k).fromSpecStalk (genericPoint (Line k))
    letI : IsDominant b := dominant_of_generic_in_range b ⟨closedPoint Z.functionField, by
      change (Line k).fromSpecStalk (genericPoint (Line k))
        (Spec.map (CommRingCat.ofHom e.toRingHom) (closedPoint Z.functionField)) = _
      rw [Spec_closedPoint, Scheme.fromSpecStalk_closedPoint]⟩
    have hb : Z.fromSpecStalk (genericPoint Z) ≫ (i ≫ p) = b ≫ lineMap k := by
      change Z.fromSpecStalk (genericPoint Z) ≫ s = b ≫ lineMap k
      rw [genericRestriction Z s, show b = _ from rfl, Category.assoc,
        genericRestriction (Line k) (lineMap k), ← Spec.map_comp]
      apply congrArg (fun m ↦ Spec.map m)
      ext c
      exact (e.commutes c).symm
    obtain ⟨A, g, hg, hgd, hgi, l, hld, hlg, hlq, hp⟩ :=
      genericGraph p i r hd b hb
    refine ⟨finiteEndpoint C 0, infinityEndpoint C, finite_ne_infinity C 0, A, ?_⟩
    letI := A.integral
    letI := A.closed
    letI := A.dominant
    letI := proper_projection A
    letI : IsNoetherian A.scheme := noetherianOfFiniteType (A.projection ≫ p)
    let Dη := (Spec Z.functionField).fromSpecStalk (genericPoint (Spec Z.functionField))
    have hfield : Spec.map (genericStalkMap g ≫ genericStalkMap l) = Dη := by
      apply (cancel_mono (Z.fromSpecStalk (genericPoint Z))).mp
      rw [Spec.map_comp_assoc, ← genericRestriction_hom g, ← Category.assoc,
        ← genericRestriction_hom l, Category.assoc, hlg]
    have hmap : genericStalkMap A.parameter ≫ genericStalkMap l =
        CommRingCat.ofHom e.toRingHom ≫ (genericStalkMap g ≫ genericStalkMap l) := by
      apply Spec.map_inj.mp
      apply (cancel_mono ((Line k).fromSpecStalk (genericPoint (Line k)))).mp
      calc
        _ = Dη ≫ l ≫ A.parameter := by
          rw [Spec.map_comp_assoc, ← genericRestriction_hom A.parameter, ← Category.assoc,
            ← genericRestriction_hom l, Category.assoc]
        _ = Dη ≫ b := by rw [hlq]
        _ = _ := by rw [Spec.map_comp_assoc, hfield]
    have ht : genericStalkMap A.parameter t = genericStalkMap g u.val := by
      apply (genericStalkMap l).hom.injective
      have hcomp := congrArg (fun m : (Line k).functionField ⟶ _ ↦ m t) hmap
      change (genericStalkMap l) (genericStalkMap A.parameter t) =
        (genericStalkMap l) (genericStalkMap g (e t)) at hcomp
      rw [show e t = u.val from he] at hcomp
      exact hcomp
    have hh : HasFibreEquations t (finiteEndpoint C 0).point (infinityEndpoint C).point := by
      simpa [t] using finiteParameter_equations C (0 : k)
    have hne : t ≠ 0 := by simpa [t] using finiteParameter_ne_zero C (0 : k)
    change principalImage r i D = projectedDifference p r (finiteEndpoint C 0) (infinityEndpoint C) A
    rw [projectedDifference_eq, properPush_congr hp.symm r, ProperPushforwardOnChow.properPushComp p g i r,
      AddMonoidHom.comp_apply, principalImage_eq_properPush p i r hd D]
    congr 1
    let E := (principalWeilOf A.scheme
      (CartierAndWeilDivisors.principalWeilLocallyFinite A.scheme))
      (Additive.ofMul (Units.mk0 (genericStalkMap A.parameter t)
        (by simpa only [map_zero] using (genericStalkMap A.parameter).hom.injective.ne hne)))
    rw [fibreDifference_eq_cut (A.projection ≫ p) A.parameter _ _
      (genericPoint_ne_endpoint C (finiteEndpoint C 0))
      (genericPoint_ne_endpoint C (infinityEndpoint C)) r A.dimension hh hne]
    exact (push_divisor_birational s g r A.dimension hd u D E hu (fun a ↦ by
      change Scheme.ord (genericStalkMap A.parameter t) a = _
      rw [ht])).symm

end

end SchemeFoundations.RationalEquivalenceByFibres
