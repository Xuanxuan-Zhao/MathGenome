import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_A01_Degree
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_A01_Cubic
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DegreeOfCurvePullback
import Batteries.Tactic.OpenPrivate
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.Tactic.Algebraize

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open SchemeFoundations.Specs.IntegralCurves
open Specs.JointGeometry.ShortWeierstrass.CurveDegree
open scoped WeierstrassCurve.Affine

universe u

set_option linter.style.haveILetI false

namespace JointGeometry.ShortWeierstrass.CurveDegree

abbrev morphismDegree :=
  @Specs.JointGeometry.ShortWeierstrass.CurveDegree.morphismDegree.{u}

private def fieldDegree {F L : Type u} [Field F] [Field L] (f : F →+* L) : ℕ :=
  @Module.finrank F L _ _ f.toAlgebra.toModule
abbrev compEndomorphism :=
  @Specs.JointGeometry.ShortWeierstrass.CurveDegree.compEndomorphism.{u}
abbrev idEndomorphism :=
  @Specs.JointGeometry.ShortWeierstrass.CurveDegree.idEndomorphism.{u}

variable {k : Type u} [Field k]

private instance proper (E : Data k) : IsProper (structureMap E) :=
  PlaneCurveCharts.proper (planeCurve E)

private abbrev normalCurve (E : Data k) : NormalProperCurve k where
  scheme := scheme E
  structureMap := structureMap E
  isCurve := ⟨inferInstance, inferInstance, inferInstance,
    PlaneCurveCharts.dimension (planeCurve E) (Cubic.geometricallyIntegral E)⟩
  normal := PlaneCurveCharts.normal (planeCurve E) (Cubic.smooth E)
    (Cubic.geometricallyIntegral E)

private theorem dominant_iff {E : Data k} (f : scheme E ⟶ scheme E)
    (hf : f ≫ structureMap E = structureMap E) :
    IsDominant f ↔ nonconstant f :=
  SchemeFoundations.IntegralCurves.dominant_iff_nonconstant (normalCurve E) (normalCurve E) f hf

private theorem morphismDegree_of_dominant {E : Data k} (f : scheme E ⟶ scheme E) [IsDominant f] :
    Specs.JointGeometry.ShortWeierstrass.CurveDegree.morphismDegree E f =
      fieldDegree (genericStalkMap f).hom := by
  unfold Specs.JointGeometry.ShortWeierstrass.CurveDegree.morphismDegree
  rw [dite_eq_left ‹IsDominant f›]
  rfl

@[simp] theorem morphismDegree_of_not_dominant {E : Data k}
    (f : scheme E ⟶ scheme E) (h : ¬ IsDominant f) :
    Specs.JointGeometry.ShortWeierstrass.CurveDegree.morphismDegree E f = 0 := by
  unfold Specs.JointGeometry.ShortWeierstrass.CurveDegree.morphismDegree
  rw [dite_eq_right h]

theorem positive : Positive.{u} := by
  intro k _ E _ f hf hn
  obtain ⟨hd, _, _, _, hfin, _⟩ :=
    SchemeFoundations.DegreeOfCurvePullback.finiteLocallyFreeDegree
      (normalCurve E) (normalCurve E) f hf hn
  letI : IsDominant f := hd
  rw [morphismDegree_of_dominant]
  letI a := (genericStalkMap f).hom.toAlgebra
  letI : Module (scheme E).functionField (scheme E).functionField := a.toModule
  letI : Module.Finite (scheme E).functionField (scheme E).functionField := hfin
  exact Module.finrank_pos

theorem finiteLocallyFreeRank : FiniteLocallyFreeRank.{u} := by
  intro k _ E _ f hf hn
  obtain ⟨hd, hfinite, hflat, hpres, _, hrank⟩ :=
    SchemeFoundations.DegreeOfCurvePullback.finiteLocallyFreeDegree
      (normalCurve E) (normalCurve E) f hf hn
  letI : IsDominant f := hd
  exact ⟨hfinite, hflat, hpres, fun y ↦ (hrank y).trans (morphismDegree_of_dominant f).symm⟩

private theorem fieldDegree_mul {F M L : Type u} [Field F] [Field M] [Field L]
    (g : F →+* M) (f : M →+* L) :
    (letI := g.toAlgebra; Module.finrank F M) *
      (letI := f.toAlgebra; Module.finrank M L) =
      (letI := (f.comp g).toAlgebra; Module.finrank F L) := by
  algebraize [g, f, f.comp g]
  exact Module.finrank_mul_finrank F M L

private theorem nonconstant_left_of_comp {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : nonconstant (f ≫ g)) : nonconstant f := by
  obtain ⟨x, y, hxy⟩ := h
  exact ⟨x, y, fun e ↦ hxy (congrArg g e)⟩

private theorem nonconstant_right_of_comp {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : nonconstant (f ≫ g)) : nonconstant g := by
  obtain ⟨x, y, hxy⟩ := h
  exact ⟨f x, f y, hxy⟩

theorem morphismDegreeComp : MorphismDegreeComp.{u} := by
  intro k _ E _ f g hf hg
  have hfg : (f ≫ g) ≫ structureMap E = structureMap E := by
    rw [Category.assoc, hg, hf]
  by_cases hfd : IsDominant f
  · by_cases hgd : IsDominant g
    · rw [morphismDegree_of_dominant, morphismDegree_of_dominant, morphismDegree_of_dominant]
      calc
        _ = fieldDegree ((genericStalkMap g ≫ genericStalkMap f).hom) :=
          congrArg (fun m : (scheme E).functionField ⟶ (scheme E).functionField ↦ fieldDegree m.hom)
            (SchemeFoundations.IntegralCurves.genericStalkMap_comp f g)
        _ = _ := ((fieldDegree_mul (genericStalkMap g).hom (genericStalkMap f).hom).symm).trans
          (Nat.mul_comm _ _)
    · have hfgd : ¬ IsDominant (f ≫ g) := fun hd ↦
        hgd ((dominant_iff g hg).mpr (nonconstant_right_of_comp ((dominant_iff _ hfg).mp hd)))
      simp [morphismDegree_of_not_dominant, hgd, hfgd]
  · have hfgd : ¬ IsDominant (f ≫ g) := fun hd ↦
      hfd ((dominant_iff f hf).mpr (nonconstant_left_of_comp ((dominant_iff _ hfg).mp hd)))
    simp [morphismDegree_of_not_dominant, hfd, hfgd]

private theorem zeroMorphism_constant (E : Data k) : ¬ nonconstant (zeroMorphism E) := by
  rintro ⟨x, y, h⟩
  apply h
  exact congrArg (origin E) (Subsingleton.elim (structureMap E x) (structureMap E y))

private theorem endomorphism_nonconstant_iff [IsAlgClosed k] {E : Data k}
    (f : Endomorphism E) : nonconstant f.hom ↔ f.hom ≠ zeroMorphism E := by
  refine ⟨fun h he ↦ zeroMorphism_constant E (he ▸ h), ?_⟩
  intro h
  by_contra hn
  apply h
  have hz : zeroMorphism E ≫ structureMap E = structureMap E := by
    change (structureMap E ≫ origin E) ≫ structureMap E = _
    simp
  haveI : LocallyOfFiniteType (f.hom ≫ structureMap E) := by
    rw [f.over_base]
    infer_instance
  apply ext_of_apply_eq (structureMap E) Set.univ isClosed_univ.isLocallyClosed dense_univ _ (f.over_base.trans hz.symm)
  intro x _ _
  let o := IsLocalRing.closedPoint k
  have hx : f.hom x = f.hom (origin E o) := by
    by_contra hne
    exact hn ⟨x, origin E o, hne⟩
  have ho := congrArg (fun a : Spec (.of k) ⟶ scheme E ↦ a o) f.fixes_origin
  exact hx.trans (ho.trans (congrArg (origin E) (Subsingleton.elim o (structureMap E x))))

private theorem stalkCongr_eq_transport (X : Scheme.{u}) {x y : X} (e : x = y) :
    (X.presheaf.stalkCongr (Inseparable.of_eq e)).hom =
      eqToHom (congrArg X.presheaf.stalk e) := by
  cases e
  simp [TopCat.Presheaf.stalkCongr]

private theorem genericStalkMap_eq_transport {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f] :
    genericStalkMap f =
      eqToHom (congrArg Y.presheaf.stalk (map_genericPoint f).symm) ≫
        f.stalkMap (genericPoint X) := by
  unfold genericStalkMap
  rw [stalkCongr_eq_transport Y (map_genericPoint f).symm]

theorem endomorphismDegreeEq : EndomorphismDegreeEq.{u} := by
  classical
  intro k _ _ E _ f
  unfold Specs.JointGeometry.ShortWeierstrass.degree
  split_ifs with hz hη
  · have hn : ¬ IsDominant f.hom := by
      intro hd
      have hc := (dominant_iff f.hom f.over_base).mp hd
      rw [hz] at hc
      exact zeroMorphism_constant E hc
    exact (morphismDegree_of_not_dominant f.hom hn).symm
  · letI : IsDominant f.hom :=
      (dominant_iff f.hom f.over_base).mpr ((endomorphism_nonconstant_iff f).mpr hz)
    rw [morphismDegree_of_dominant]
    change fieldDegree (pullbackFunctionField f hη) = fieldDegree (genericStalkMap f.hom).hom
    exact (congrArg (fun m : (scheme E).functionField ⟶ (scheme E).functionField ↦ fieldDegree m.hom)
      (genericStalkMap_eq_transport f.hom)).symm
  · letI : IsDominant f.hom :=
      (dominant_iff f.hom f.over_base).mpr ((endomorphism_nonconstant_iff f).mpr hz)
    exact (hη (map_genericPoint f.hom)).elim

theorem endomorphismPositive : EndomorphismPositive.{u} := by
  intro k _ _ E _ f hf
  rw [endomorphismDegreeEq E f]
  exact positive E f.hom f.over_base ((endomorphism_nonconstant_iff f).mpr hf)

theorem endomorphismDegreeComp : EndomorphismDegreeComp.{u} := by
  intro k _ _ E _ f g
  rw [endomorphismDegreeEq, endomorphismDegreeEq E f, endomorphismDegreeEq E g]
  exact morphismDegreeComp E f.hom g.hom f.over_base g.over_base

theorem endomorphismDegreeId : EndomorphismDegreeId.{u} := by
  intro k _ _ E _
  rw [endomorphismDegreeEq]
  change morphismDegree E (𝟙 (scheme E)) = 1
  calc
    _ = fieldDegree (genericStalkMap (𝟙 (scheme E))).hom :=
      morphismDegree_of_dominant (𝟙 (scheme E))
    _ = fieldDegree (RingHom.id (scheme E).functionField) :=
      congrArg (fun m : (scheme E).functionField ⟶ (scheme E).functionField ↦ fieldDegree m.hom)
        SchemeFoundations.IntegralCurves.genericStalkMap_id
    _ = 1 := Module.finrank_self _

open private closed_ne_generic from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DegreeOfCurvePullback

private theorem residueDegree_one [IsAlgClosed k] (C : NormalProperCurve k)
    (f : C.scheme ⟶ C.scheme) (hf : f ≫ C.structureMap = C.structureMap)
    (x : C.scheme) (hx : IsClosed ({x} : Set C.scheme)) : f.residueDegree x = 1 := by
  let p := C.structureMap
  letI := Specs.SchemeFoundations.CurveDivisorDegree.residueAlgebra C x
  letI := SchemeFoundations.CurveDivisorDegree.residueFieldFinite C x hx
  have hsurj : Function.Surjective (algebraMap k (C.scheme.residueField x)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral.2
  have he := p.residueFieldIsoOfField_inv_residueFieldMap x
  have hp : Function.Surjective (p.residueFieldMap x) := by
    intro z
    obtain ⟨a, ha⟩ := hsurj z
    refine ⟨(Scheme.Spec.residueFieldIsoOfField (p x)).inv a, ?_⟩
    exact (congrArg (fun m : CommRingCat.of k ⟶ C.scheme.residueField x ↦ m a) he).trans ha
  have he' := (f ≫ p).residueFieldMap_congr hf x
  rw [Scheme.residueFieldMap_comp] at he'
  have hsurj' : Function.Surjective (f.residueFieldMap x) := by
    intro z
    obtain ⟨a, ha⟩ := hp z
    let i := (Spec (.of k)).residueFieldCongr
      (show (f ≫ p) x = p x from congrArg (fun m : C.scheme ⟶ Spec (.of k) ↦ m x) hf)
    refine ⟨p.residueFieldMap (f x) (i.inv a), ?_⟩
    change (p.residueFieldMap (f x) ≫ f.residueFieldMap x) (i.inv a) = z
    rw [he']
    change (p.residueFieldMap x) (i.hom (i.inv a)) = z
    have hi : i.hom (i.inv a) = a :=
      congrArg (fun m : (Spec (.of k)).residueField (p x) ⟶ _ ↦ m a) i.inv_hom_id
    rw [hi, ha]
  change letI := (f.residueFieldMap x).hom.toAlgebra
    Module.finrank (C.scheme.residueField (f x)) (C.scheme.residueField x) = 1
  letI := (f.residueFieldMap x).hom.toAlgebra
  exact Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
    ⟨(f.residueFieldMap x).hom.injective, hsurj'⟩

private theorem order_of_pullback {E : Data k} [IsLocallyNoetherian (scheme E)]
    (f : scheme E ⟶ scheme E) (hf : f ≫ structureMap E = structureMap E) (hn : nonconstant f)
    (x y : scheme E) (hxy : f x = y) (hy : IsClosed ({y} : Set (scheme E)))
    (t : (scheme E).presheaf.stalk y)
    (ht : Ideal.span {t} = IsLocalRing.maximalIdeal ((scheme E).presheaf.stalk y)) :
    Scheme.ord (algebraMap ((scheme E).presheaf.stalk x) (scheme E).functionField
      (f.stalkMap x ((eqToHom (congrArg (scheme E).presheaf.stalk hxy.symm)).hom t))) x =
      (Specs.SchemeFoundations.DegreeOfCurvePullback.ramificationIndexValue f x : ℤ) := by
  subst y
  simp only [eqToHom_refl, CommRingCat.hom_id, RingHom.id_apply]
  exact SchemeFoundations.DegreeOfCurvePullback.uniformizerOrder
    (normalCurve E) (normalCurve E) f hf hn x hy t ht

theorem fibreOrders : FibreOrders.{u} := by
  intro k _ _ E _ f hf hn
  letI hN := LocallyOfFiniteType.isLocallyNoetherian (structureMap E)
  refine ⟨hN, ?_⟩
  intro y hy
  obtain ⟨hd, hh⟩ :=
    SchemeFoundations.DegreeOfCurvePullback.fibreDegree
      (normalCurve E) (normalCurve E) f hf hn
  letI : IsDominant f := hd
  obtain ⟨hfinite, hsum⟩ := hh y hy
  refine ⟨hfinite, ?_⟩
  intro t ht
  letI : Finite {x : scheme E // f x = y} := hfinite
  have hsum' : _ = fieldDegree (genericStalkMap f).hom := hsum
  rw [morphismDegree_of_dominant, ← hsum', Nat.cast_finsum]
  apply finsum_congr
  intro x
  have hx : IsClosed ({x.val} : Set (scheme E)) :=
    SchemeFoundations.IntegralCurves.isClosed_singleton_of_ne_genericPoint
      (normalCurve E).isCurve.2.2.2 (fun h ↦ closed_ne_generic (normalCurve E) hy
        (x.property.symm.trans ((congrArg f h).trans (map_genericPoint f))))
  rw [residueDegree_one (normalCurve E) f hf x.val hx, mul_one]
  exact order_of_pullback f hf hn x.val y x.property hy t ht

end JointGeometry.ShortWeierstrass.CurveDegree
