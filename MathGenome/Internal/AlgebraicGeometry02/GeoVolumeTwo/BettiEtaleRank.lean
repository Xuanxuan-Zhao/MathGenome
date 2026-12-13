import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiEtaleRank
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.AlgebraicGeometry.PullbackCarrier

noncomputable section
open CategoryTheory AlgebraicGeometry GeoVolumeTwo.Analytification
namespace GeoVolumeTwo.BettiEtaleRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private theorem rankComparison {R S K L : Type} [CommRing R] [CommRing S]
    [IsDomain R] [IsDomain S] [Field K] [Field L]
    (g : R →+* S) (u : R →+* K) (v : S →+* L) (φ : K →+* L)
    (w : v.comp g = φ.comp u)
    (hu : letI := u.toAlgebra; IsFractionRing R K)
    (hv : letI := v.toAlgebra; IsFractionRing S L)
    (hf : g.Finite) (ht : g.Flat) :
    letI := g.toAlgebra
    letI := φ.toAlgebra
    ∀ a : PrimeSpectrum R, Module.rankAtStalk (R := R) S a = Module.finrank K L := by
  let := g.toAlgebra
  let := φ.toAlgebra
  let := u.toAlgebra
  let := v.toAlgebra
  let := (φ.comp u).toAlgebra
  have : IsFractionRing R K := hu
  have : IsFractionRing S L := hv
  have : Module.Finite R S := hf
  have : Module.Flat R S := ht
  have : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower R S L := IsScalarTower.of_algebraMap_eq fun r =>
    DFunLike.congr_fun w.symm r
  have : FaithfulSMul R S := by
    apply (faithfulSMul_iff_algebraMap_injective R S).mpr
    intro x y h
    apply IsFractionRing.injective R K
    apply (algebraMap K L).injective
    rw [← IsScalarTower.algebraMap_apply R K L, ← IsScalarTower.algebraMap_apply R K L,
      IsScalarTower.algebraMap_apply R S L, IsScalarTower.algebraMap_apply R S L, h]
  intro a
  let b : PrimeSpectrum K := ⊥
  have hb : b.comap (algebraMap R K) ≤ a := by
    intro x hx
    have hx' : algebraMap R K x = 0 := hx
    have : x = 0 := IsFractionRing.injective R K (hx'.trans (map_zero _).symm)
    exact this.symm ▸ a.asIdeal.zero_mem
  rw [← Module.rankAtStalk_eq_of_le_of_finite_of_flat S hb,
    ← Module.rankAtStalk_isBaseChange
      (Algebra.IsAlgebraic.isBaseChange_of_isFractionRing R S K L) b,
    Module.rankAtStalk_eq_finrank_of_free]
  rfl

private def atPoint {X Y : Scheme.{0}} (f : X ⟶ Y) {x : X} {y : Y} (h : f x = y) :
    Y.presheaf.stalk y ⟶ X.presheaf.stalk x :=
  eqToHom (congrArg Y.presheaf.stalk h.symm) ≫ f.stalkMap x

private lemma atPoint_comp {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {x : X} {y : Y} {z : Z} (h : f x = y) (k : g y = z) :
    atPoint g k ≫ atPoint f h = atPoint (f ≫ g) (show (f ≫ g) x = z from
      (congrArg g h).trans k) := by
  subst y z
  simp [atPoint, Scheme.Hom.stalkMap_comp]

private lemma atPoint_congr {X Y : Scheme.{0}} {f g : X ⟶ Y} (e : f = g)
    {x : X} {y : Y} (h : f x = y) (k : g x = y) : atPoint f h = atPoint g k := by
  subst g
  rfl

private lemma germ_atPoint {X Y : Scheme.{0}} (f : X ⟶ Y)
    {x : X} {y : Y} (h : f x = y) :
    Y.presheaf.germ ⊤ y trivial ≫ atPoint f h =
      f.appTop ≫ X.presheaf.germ ⊤ x trivial := by
  subst y
  unfold atPoint
  rw [eqToHom_refl, Category.id_comp]
  exact f.germ_stalkMap ⊤ x trivial

local instance isoAtPoint {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion f]
    {x : X} {y : Y} (h : f x = y) : IsIso (atPoint f h) := by
  unfold atPoint
  infer_instance

local instance topInhabited (V : Scheme.{0}) [IsIntegral V] : Nonempty (⊤ : V.Opens) :=
  ⟨⟨genericPoint V, trivial⟩⟩

private lemma fractionOnOpen {V X : Scheme.{0}} [IsIntegral V] [IsIntegral X]
    [IsAffine V] (i : V ⟶ X) [IsOpenImmersion i]
    (hi : i (genericPoint V) = genericPoint X) :
    let := (V.germToFunctionField ⊤ ≫ inv (atPoint i hi)).hom.toAlgebra
    IsFractionRing Γ(V,⊤) X.functionField := by
  let := (V.germToFunctionField ⊤ ≫ inv (atPoint i hi)).hom.toAlgebra
  have := functionField_isFractionRing_of_isAffineOpen V ⊤ (isAffineOpen_top V)
  apply IsFractionRing.of_algEquiv (K := V.functionField)
  exact { (asIso (atPoint i hi)).symm.commRingCatIsoToRingEquiv with
    commutes' := fun _ => rfl }

private lemma square {X Y V U : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    [IsIntegral V] [IsIntegral U] (f : X ⟶ Y) (i : V ⟶ X) (j : U ⟶ Y)
    (p : V ⟶ U) [IsOpenImmersion i] [IsOpenImmersion j]
    (w : i ≫ f = p ≫ j) (h : f (genericPoint X) = genericPoint Y)
    (hi : i (genericPoint V) = genericPoint X) (hj : j (genericPoint U) = genericPoint Y) :
    p.appTop ≫ V.germToFunctionField ⊤ ≫ inv (atPoint i hi) =
    (U.germToFunctionField ⊤ ≫ inv (atPoint j hj)) ≫ atPoint f h := by
  have hp : p (genericPoint V) = genericPoint U := by
    apply j.isOpenEmbedding.injective
    change (p ≫ j : V ⟶ Y) (genericPoint V) = _
    rw [← w, Scheme.Hom.comp_apply, hi, h, hj]
  have hw : atPoint f h ≫ atPoint i hi = atPoint j hj ≫ atPoint p hp := by
    rw [atPoint_comp, atPoint_comp]
    exact atPoint_congr w _ _
  apply (cancel_mono (atPoint i hi)).mp
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, hw, IsIso.inv_hom_id_assoc]
  exact (germ_atPoint p hp).symm

theorem genericRank : Specs.GeoVolumeTwo.BettiEtaleRank.genericRank := by
  intro X Y V U f n i j p hx hy h hd hi hj dense pb hu hf ht
  have : Nonempty U.left := dense.nonempty
  have : IsIntegral U.left := isIntegral_of_isOpenImmersion j.left
  have ej := genericPoint_eq_of_isOpenImmersion j.left
  obtain ⟨z, _, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := f.left) (g := j.left)
    (genericPoint X.left) (genericPoint U.left) (h.trans ej.symm)
  have : Nonempty V.left := ⟨pb.isoPullback.inv z⟩
  have : IsIntegral V.left := isIntegral_of_isOpenImmersion i.left
  have : IsAffine V.left := isAffine_of_isAffineHom p.left
  have : Flat p.left := (Etale.iff_flat_and_formallyUnramified.mp ht).1
  have ei := genericPoint_eq_of_isOpenImmersion i.left
  have hw := square f.left i.left j.left p.left pb.w h ei ej
  have hr := rankComparison (K := Y.left.functionField) (L := X.left.functionField)
    p.left.appTop.hom
    (U.left.germToFunctionField ⊤ ≫ inv (atPoint j.left ej)).hom
    (V.left.germToFunctionField ⊤ ≫ inv (atPoint i.left ei)).hom
    (atPoint f.left h).hom (congrArg CommRingCat.Hom.hom hw)
    (fractionOnOpen j.left ej) (fractionOnOpen i.left ei)
    p.left.finite_appTop p.left.flat_appTop
  intro _ a
  exact (hr a).trans hd.2

end GeoVolumeTwo.BettiEtaleRank
