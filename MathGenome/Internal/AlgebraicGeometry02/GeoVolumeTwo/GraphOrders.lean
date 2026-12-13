import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.GraphOrders
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RationalEquivalenceByFibres
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped AlgebraicGeometry nonZeroDivisors
open SchemeFoundations SchemeFoundations.ChowCycleSpecs SchemeFoundations.DivisorSpecs
open SchemeFoundations.Specs.IntegralCurves (genericStalkMap map_genericPoint)
open SchemeFoundations.Specs.IntegralSchemeDimension (functionFieldAlgebra)
open SchemeFoundations.Specs.ProperPushforwardOnChow (noetherianOfFiniteType)
open SchemeFoundations.Specs.RationalEquivalenceByFibres
open _root_.Specs.SchemeFoundations.IntegralSchemeNormalization (normalization fromNormalization)

open private finiteNormal_norm_fibre functionFieldTower dimension_normalization
  pushPrincipalNormalization map_apply_eq_finsum fibre_coheight_eq_one pointDim_eq_iff_coheight_eq
  dominant_of_generic_in_range principalImage_eq_properPush properPush_congr
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow
open private germToFunctionField_naturality
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteMapsOfNormalCurves

universe u
noncomputable section
namespace GeoVolumeTwo.GraphOrders
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
attribute [local instance] specializationOrder

theorem normalizationOrder : _root_.Specs.GeoVolumeTwo.GraphOrders.normalizationOrder.{u} :=
  DivisorOrdersAndNorms.normalizationOrder

theorem normalizationFibre : _root_.Specs.GeoVolumeTwo.GraphOrders.normalizationFibre.{u} := by
  classical
  intro k _ X _ p _ _
  let ν := fromNormalization X
  obtain ⟨_, hi, hf, hs, _⟩ := FiniteNormalizationTheorem.finiteNormalization k X p
  letI : IsFinite ν := hf
  letI : IsDominant ν := ⟨hs.denseRange⟩
  refine ⟨hi, hf, inferInstanceAs (IsDominant ν), ?_⟩
  letI := noetherianOfFiniteType p
  letI := noetherianOfFiniteType (ν ≫ p)
  intro y hy a
  have hd := dimension_normalization X p
  let D := principalWeilOf (normalization X)
    (CartierAndWeilDivisors.principalWeilLocallyFinite _)
    (Additive.ofMul (Units.map (genericStalkMap ν).hom.toMonoidHom a))
  rw [← pushPrincipalNormalization p hd a D (fun _ => rfl) y, map_apply_eq_finsum]
  apply finsum_congr
  intro x
  have h : Order.coheight (ν x.val) = 1 := x.property.symm ▸ hy
  have he := (pointDim_eq_iff_coheight_eq p ν hd x.val).2
    ((fibre_coheight_eq_one p ν hd x.val h).trans h.symm)
  change (AlgebraicCycle.mapCoeff ν pointDim pointDim x.val : ℤ) * D.val x.val = _
  simp only [AlgebraicCycle.mapCoeff, he, ite_eq_left]
  rfl

/-- Localize a finite affine chart at the generic point. -/
lemma finiteFunctionField {V W : Scheme.{u}} [IsIntegral V] [IsIntegral W]
    (f : V ⟶ W) [IsFinite f] [IsDominant f] :
    letI := (genericStalkMap f).hom.toAlgebra
    Module.Finite W.functionField V.functionField := by
  obtain ⟨_, ⟨U : W.Opens, hU, rfl⟩, hu, _⟩ :=
    W.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint W)) isOpen_univ
  let T := f ⁻¹ᵁ U
  letI : Nonempty U := ⟨⟨_, hu⟩⟩
  letI : Nonempty T := ⟨⟨genericPoint V, by change f (genericPoint V) ∈ U; rw [map_genericPoint]; exact hu⟩⟩
  let R := Γ(W,U)
  let S := Γ(V,T)
  letI : Algebra R S := (f.app U).hom.toAlgebra
  letI := (genericStalkMap f).hom.toAlgebra
  letI : Algebra R V.functionField := (f.app U ≫ V.germToFunctionField T).hom.toAlgebra
  have h := germToFunctionField_naturality f U
  letI : IsScalarTower R S V.functionField := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower R W.functionField V.functionField :=
    IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom h).symm
  letI : IsFractionRing R W.functionField := functionField_isFractionRing_of_isAffineOpen W U hU
  letI : IsFractionRing S V.functionField :=
    functionField_isFractionRing_of_isAffineOpen V T (hU.preimage f)
  letI : Module.Finite R S := f.finite_app U hU
  letI : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr (by
    intro x y hxy
    apply W.germToFunctionField_injective U
    apply (genericStalkMap f).hom.injective
    change (W.germToFunctionField U ≫ genericStalkMap f) x = _
    rw [h]
    exact (congrArg (V.germToFunctionField T) hxy).trans
      (congrArg (fun m => m y) h.symm))
  exact Module.Finite.of_isLocalization R S (nonZeroDivisors R)

theorem normFibre : _root_.Specs.GeoVolumeTwo.GraphOrders.normFibre.{u} := by
  intro k _ V W _ _ p _ _ f _ _ hV hW y hy a
  apply finiteNormal_norm_fibre p f hV hW _ y hy a
  letI := functionFieldAlgebra p
  letI := functionFieldAlgebra (f ≫ p)
  letI := (genericStalkMap f).hom.toAlgebra
  letI := functionFieldTower p f
  letI : Module.Finite W.functionField V.functionField := finiteFunctionField f
  obtain ⟨m, hm, htm⟩ := IntegralSchemeDimension.dimension k W p
  obtain ⟨n, hn, htn⟩ := IntegralSchemeDimension.dimension k V (f ≫ p)
  have h := trdeg_add_eq k W.functionField (A := V.functionField)
  rw [htm, htn, trdeg_eq_zero_iff.mpr inferInstance, add_zero] at h
  have e : m = n := by exact_mod_cast h
  rw [hm, hn, e]

open private lineIntegral lineCharts chartNonempty charts U coord t affineIso over_base coordinate
  finiteEndpoint infinityEndpoint finite_ne_infinity finiteParameter_equations finiteParameter_ne_zero
  HasFibreEquations genericGraph proper_projection genericPoint_ne_endpoint
  fibreDifference_eq_cut push_divisor_birational
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RationalEquivalenceByFibres
open private genericRestriction genericRestriction_hom
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.NormalCurveExtension
open private coordinateFieldEmbedding
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves

/-- Restrict a graph diagram to its generic point. -/
private lemma graphFieldMap {Z G L : Scheme.{u}} [IsIntegral Z] [IsIntegral G] [IsIntegral L]
    (g : G ⟶ Z) [IsDominant g] (q : G ⟶ L) [IsDominant q]
    (l : Spec Z.functionField ⟶ G) [IsDominant l] (e : L.functionField ⟶ Z.functionField)
    (hg : l ≫ g = Z.fromSpecStalk (genericPoint Z))
    (hq : l ≫ q = Spec.map e ≫ L.fromSpecStalk (genericPoint L)) :
    genericStalkMap q = e ≫ genericStalkMap g := by
  letI : Mono (genericStalkMap l) := ConcreteCategory.mono_of_injective _ (genericStalkMap l).hom.injective
  apply (cancel_mono (genericStalkMap l)).mp
  apply Spec.map_inj.mp
  apply (cancel_mono (L.fromSpecStalk (genericPoint L))).mp
  have h : Spec.map (genericStalkMap g ≫ genericStalkMap l) =
      (Spec Z.functionField).fromSpecStalk (genericPoint (Spec Z.functionField)) := by
    apply (cancel_mono (Z.fromSpecStalk (genericPoint Z))).mp
    rw [Spec.map_comp_assoc, ← genericRestriction_hom g, ← Category.assoc,
      ← genericRestriction_hom l, Category.assoc, hg]
  rw [Spec.map_comp_assoc, ← genericRestriction_hom q, ← Category.assoc,
    ← genericRestriction_hom l, Category.assoc, hq, Category.assoc,
    Spec.map_comp_assoc, h]

theorem graphOrder : _root_.Specs.GeoVolumeTwo.GraphOrders.graphOrder.{u} := by
  classical
  intro k _
  letI := lineIntegral k
  let C := lineCharts k
  letI := chartNonempty C false
  letI := functionFieldAlgebra (lineMap k)
  let z := t C false
  let a := finiteEndpoint C 0
  let b := infinityEndpoint C
  have hz : HasFibreEquations z a.point b.point := by
    simpa [z, a, b] using finiteParameter_equations C (0 : k)
  have hn : z ≠ 0 := by simpa [z] using finiteParameter_ne_zero C (0 : k)
  refine ⟨lineIntegral k, charts C, chartNonempty C false, a, b,
    finite_ne_infinity C 0, hz, ?_⟩
  intro P Z _ p _ _ i _ r hd
  let s := i ≫ p
  letI := functionFieldAlgebra s
  letI := noetherianOfFiniteType p
  letI := noetherianOfFiniteType s
  intro u hu
  obtain ⟨e, he⟩ := coordinateFieldEmbedding (lineMap k) s (U C false) (affineIso C false)
    (coord C false) (over_base C false) (coordinate C false) u.val hu
  let E := CommRingCat.ofHom e.toRingHom
  let m := Spec.map E ≫ (Line k).fromSpecStalk (genericPoint (Line k))
  letI : IsDominant m := dominant_of_generic_in_range m ⟨closedPoint Z.functionField, by
    change (Line k).fromSpecStalk _ (Spec.map E (closedPoint Z.functionField)) = _
    rw [Spec_closedPoint, Scheme.fromSpecStalk_closedPoint]⟩
  have hm : Z.fromSpecStalk (genericPoint Z) ≫ s = m ≫ lineMap k := by
    unfold m
    rw [genericRestriction Z s, Category.assoc, genericRestriction (Line k) (lineMap k),
      ← Spec.map_comp]
    apply congrArg (fun φ => Spec.map φ)
    ext c
    exact (e.commutes c).symm
  obtain ⟨A, g, hg, hgd, hgi, l, hld, hlg, hlq, hp⟩ := genericGraph p i r hd m hm
  letI := A.integral
  letI := A.dominant
  letI := proper_projection A
  letI := noetherianOfFiniteType (A.projection ≫ p)
  have heq : genericStalkMap A.parameter z = genericStalkMap g u.val := by
    rw [graphFieldMap g A.parameter l E hlg hlq]
    exact congrArg (genericStalkMap g) he
  let D := principalWeilOf Z (CartierAndWeilDivisors.principalWeilLocallyFinite Z)
    (Additive.ofMul u)
  refine ⟨A, g, hg, hgd, hgi, hp, heq, D, fun _ => rfl, ?_⟩
  change principalImage r i D = properPush A.projection r
    (fibreCycle A.parameter a.point r - fibreCycle A.parameter b.point r)
  rw [properPush_congr hp.symm r, ProperPushforwardOnChow.properPushComp p g i r,
    AddMonoidHom.comp_apply, principalImage_eq_properPush p i r hd D]
  apply congrArg (properPush i r)
  rw [fibreDifference_eq_cut (A.projection ≫ p) A.parameter _ _
    (genericPoint_ne_endpoint C a) (genericPoint_ne_endpoint C b) r A.dimension hz hn]
  symm
  apply push_divisor_birational s g r A.dimension hd u D _ (fun _ => rfl)
  intro x
  change Scheme.ord (genericStalkMap A.parameter z) x = _
  rw [heq]

end GeoVolumeTwo.GraphOrders
