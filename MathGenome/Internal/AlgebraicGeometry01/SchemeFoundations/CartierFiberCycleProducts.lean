import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SpecializationTorAlgebra
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SpecializationCycleTransport
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CartierFiberCycleProducts
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.CartierFiberCycleProducts

open ChowCycleSpecs
open Specs.SchemeFoundations.ProperIntersectionTorCycle
open Specs.SchemeFoundations.CartierFiberCycleProducts
open Specs.SchemeFoundations.SpecializationCycleTransport (closedCyclePoint)
open SpecializationCycleTransport
open CommutativeAlgebraNotes.Intersection.IsolatedTorSupport.Specs (Tor)
open CommutativeAlgebraNotes.Intersection.IsolatedTorSupport (torSymmetryEquiv)
open CommutativeAlgebraNotes.Intersection.IsolatedIntersectionEuler
  (cutoffEuler cutoffEuler_eq_of_vanishes_above)

open private closedModuleStalkQuotientAt closedModuleStalkQuotient
  intersectionCycle_apply_eq_torCoefficient from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperIntersectionTorCycle
open private pointDim_closedImmersion from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups
open private torCongr from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SpecializationTorAlgebra

noncomputable section

private lemma range_pullback_comp {X D Z B : Scheme.{u}}
    {i : Z ⟶ X} {j : D ⟶ X} {a : B ⟶ Z} {b : B ⟶ D} (h : IsPullback a b i j) :
    Set.range (b ≫ j) = IntersectionSupport i j := by
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨⟨a q, congrArg (fun f : B ⟶ X ↦ f q) h.w⟩, ⟨b q, rfl⟩⟩
  · rintro ⟨⟨z, hz⟩, ⟨y, hy⟩⟩
    obtain ⟨q, _, hq⟩ := Scheme.exists_preimage_of_isPullback h z y (hz.trans hy.symm)
    exact ⟨q, (congrArg j hq).trans hy⟩

private lemma dim_range_closed {X D : Scheme.{u}} (j : D ⟶ X) [IsClosedImmersion j] :
    topologicalKrullDim ↥(Set.range j) = topologicalKrullDim D :=
  (j.isClosedEmbedding.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq _).symm

private lemma dim_image_closed {X D : Scheme.{u}} (j : D ⟶ X) [IsClosedImmersion j]
    (S : Set D) : topologicalKrullDim ↥(j '' S) = topologicalKrullDim S :=
  ((j.isClosedEmbedding.isEmbedding.homeomorphImage S).isHomeomorph.topologicalKrullDim_eq _).symm

private lemma quotient_parameter_regular {R S : Type u} [CommRing R] [CommRing S] [IsDomain S]
    (f : R →+* S) (hf : Function.Surjective f) (t : R) (ht : f t ≠ 0) :
    IsSMulRegular (R ⧸ RingHom.ker f) t := by
  let e := RingHom.quotientKerEquivOfSurjective hf
  intro x y h
  apply e.injective
  have hh : f t * e x = f t * e y := by
    rw [← show e (Ideal.Quotient.mk (RingHom.ker f) t) = f t from rfl, ← map_mul, ← map_mul]
    exact congrArg e h
  exact mul_left_cancel₀ ht hh

/-- A nonzero fibre ideal in the integral family's stalk detects the parameter
as a nonzero element of that stalk. -/
private lemma pullback_parameter_nonzero {X D Z B : Scheme.{u}}
    {i : Z ⟶ X} {j : D ⟶ X} [IsClosedImmersion j] {a : B ⟶ Z} {b : B ⟶ D}
    (h : IsPullback a b i j) (q : B) (e : j (b q) = i (a q))
    (t : X.presheaf.stalk (j (b q)))
    (ht : RingHom.ker (j.stalkMap (b q)).hom = Ideal.span {t})
    (ha : RingHom.ker (a.stalkMap q).hom ≠ ⊥) :
    (((X.presheaf.stalkCongr (Inseparable.of_eq e)).hom ≫ i.stalkMap (a q)).hom) t ≠ 0 := by
  let C := X.presheaf.stalkCongr (Inseparable.of_eq e)
  let E := C.commRingCatIsoToRingEquiv
  have hker := ProperIntersectionTorCycle.ker_stalkMap_of_isPullback h q e.symm
  change _ = (RingHom.ker (C.inv ≫ j.stalkMap (b q)).hom).map (i.stalkMap (a q)).hom at hker
  rw [CommRingCat.hom_comp, ← RingHom.comap_ker] at hker
  change _ = ((RingHom.ker (j.stalkMap (b q)).hom).comap E.symm.toRingHom).map _ at hker
  have hc : (RingHom.ker (j.stalkMap (b q)).hom).comap E.symm.toRingHom =
      (RingHom.ker (j.stalkMap (b q)).hom).map E.toRingHom :=
    (Ideal.map_symm E.symm).symm
  rw [hc, ht, Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton] at hker
  intro hz
  apply ha
  rw [hker, Ideal.span_singleton_eq_bot]
  exact hz

private lemma cut_tor_vanishes {X D Z B : Scheme.{u}}
    {i : Z ⟶ X} [IsClosedImmersion i] [IsIntegral Z] {j : D ⟶ X} [IsClosedImmersion j]
    {a : B ⟶ Z} {b : B ⟶ D} (h : IsPullback a b i j) (q : B)
    (t : X.presheaf.stalk (j (b q)))
    (hm : t ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk (j (b q))))
    (ht : IsSMulRegular (X.presheaf.stalk (j (b q))) t)
    (hj : RingHom.ker (j.stalkMap (b q)).hom = Ideal.span {t})
    (ha : RingHom.ker (a.stalkMap q).hom ≠ ⊥) (m : ℕ) (hmpos : 0 < m) :
    Subsingleton (stalkTor (closedModule i) (closedModule j) (j (b q)) m) := by
  let x := j (b q)
  let R := X.presheaf.stalk x
  have e : x = i (a q) := congrArg (fun f : B ⟶ X ↦ f q) h.w.symm
  let C := X.presheaf.stalkCongr (Inseparable.of_eq e)
  let ψ := (C.hom ≫ i.stalkMap (a q)).hom
  have hψ : Function.Surjective ψ :=
    (i.stalkMap_surjective (a q)).comp C.commRingCatIsoToRingEquiv.surjective
  have hreg := quotient_parameter_regular ψ hψ t (pullback_parameter_nonzero h q e t hj ha)
  obtain ⟨ei⟩ := closedModuleStalkQuotient i (a q) x e
  obtain ⟨ej⟩ := closedModuleStalkQuotientAt j (b q)
  let ej' : ModuleStalk (closedModule j) x ≃ₗ[R] R ⧸ Ideal.span {t} :=
    ej.trans (Submodule.quotEquivOfEq _ _ hj)
  have hv := SpecializationTorAlgebra.torParameterVanishes t ht hm
    (ModuleCat.of R (R ⧸ RingHom.ker ψ)) hreg m hmpos
  let := hv
  exact ((torSymmetryEquiv (stalkModule (closedModule i) x) (stalkModule (closedModule j) x) m).trans
    (torCongr ej'.toModuleIso ei.toModuleIso m)).injective.subsingleton

private lemma closed_product_toCycle {k : Type u} [Field k] [IsAlgClosed k]
    {X A B : Scheme.{u}} [IsIntegral X] [IsNoetherian X] (p : X ⟶ Spec (.of k))
    [Smooth p] [QuasiCompact p] [IsSeparated p] (n : ℕ)
    (hn : topologicalKrullDim X = (n : WithBot ℕ∞))
    (r s d : ℤ) (hd : r + s - n = d)
    (i : A ⟶ X) [IsClosedImmersion i] (j : B ⟶ X) [IsClosedImmersion j]
    (hi : topologicalKrullDim ↥(Set.range i) ≤ dimBound r)
    (hj : topologicalKrullDim ↥(Set.range j) ≤ dimBound s)
    (hij : topologicalKrullDim (IntersectionSupport i j) ≤ dimBound d) :
    toCycle (cycleProduct n (closedCycle r i) (closedCycle s j)) =
      toCycle (intersectionCycle d i j) :=
  (congrArg (fun c ↦ toCycle c)
    (closedProduct_eq_intersection p n hn r s i j hi hj (by rwa [hd]))).trans
    (congrArg (fun e ↦ toCycle (intersectionCycle e i j)) hd)

/-- Intersecting with the Cartier fibre computes the cycle of the actual inverse image. -/
theorem cut_closedCycle : cutClosedCycleType.{u} := by
  intro k _ _ X D Z ZD _ _ _ _ _ p pD _ _ _ _ _ _ n r hX hD j _ _ i _ a b _ h hi hij hparam
  let d := r - 1
  have hj : topologicalKrullDim ↥(Set.range j) ≤ dimBound (n : ℤ) := by
    rw [dim_range_closed j, hD]
    simp [dimBound]
  have hb : topologicalKrullDim ↥(Set.range b) ≤ dimBound d := by
    rw [← dim_image_closed j (Set.range b), ← Set.range_comp (f := b) (g := j)]
    change topologicalKrullDim ↥(Set.range (b ≫ j)) ≤ dimBound d
    rwa [range_pullback_comp h]
  rw [closed_product_toCycle p (n + 1) hX r n d (by push_cast; omega) i j hi hj hij,
    closedCycle_comp d b j hb]
  congr 1
  have hTor : intersectionCycle d i j = closedCycle d (intersectionι i j) := by
    apply ProperIntersectionTorCycle.torIndependent d i j
    intro x hx m hm
    obtain ⟨η, _, hη⟩ := hx
    have hx' : x ∈ Set.range (b ≫ j) := by
      rw [range_pullback_comp h, ← hη]
      exact η.property
    obtain ⟨q, rfl⟩ := hx'
    obtain ⟨t, ht, hreg, hker, hne⟩ := hparam q
    exact cut_tor_vanishes h q t ht hreg hker hne m hm
  rw [hTor]
  exact (closedCycle_iso d (b ≫ j) (intersectionι i j) h.isoPullback
    (by
      change h.isoPullback.hom ≫ (pullback.fst i j ≫ i) = _
      rw [← Category.assoc, h.isoPullback_hom_fst, h.w])).symm

private lemma fiber_tor_lengths {k : Type u} [Field k] {X D W V F : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [Smooth p]
    {j : D ⟶ X} [IsClosedImmersion j] {w : W ⟶ X} [IsClosedImmersion w] [IsIntegral W]
    {a : V ⟶ W} {v : V ⟶ D} [IsClosedImmersion v] (h : IsPullback a v w j)
    (l : F ⟶ D) [IsClosedImmersion l] (q : V) (z : F) (hz : v q = l z)
    (t : X.presheaf.stalk (j (v q))) (ht : IsSMulRegular (X.presheaf.stalk (j (v q))) t)
    (hker : RingHom.ker (j.stalkMap (v q)).hom = Ideal.span {t})
    (hne : RingHom.ker (a.stalkMap q).hom ≠ ⊥) (m : ℕ) :
    Module.length (X.presheaf.stalk (j (v q)))
      (stalkTor (closedModule w) (closedModule (l ≫ j)) (j (v q)) m) =
    Module.length (D.presheaf.stalk (v q)) (stalkTor (closedModule v) (closedModule l) (v q) m) := by
  let y := v q
  let x := j y
  let R := X.presheaf.stalk x
  let S := D.presheaf.stalk y
  let : IsRegularLocalRing R := ProperIntersectionTorCycle.smoothStalks p x
  have e : x = w (a q) := congrArg (fun f : V ⟶ X ↦ f q) h.w.symm
  have ex : x = (l ≫ j) z := congrArg j hz
  let ψ := ((X.presheaf.stalkCongr (Inseparable.of_eq e)).hom ≫ w.stalkMap (a q)).hom
  let θ := (D.presheaf.stalkCongr (Inseparable.of_eq hz)).hom ≫ l.stalkMap z
  let φ := (j.stalkMap y).hom
  let : Algebra R S := φ.toAlgebra
  let I := RingHom.ker (θ.hom.comp φ)
  let J := RingHom.ker ψ
  have hφ : Function.Surjective φ := j.stalkMap_surjective y
  have hψ : Function.Surjective ψ := (w.stalkMap_surjective (a q)).comp
    (X.presheaf.stalkCongr (Inseparable.of_eq e)).commRingCatIsoToRingEquiv.surjective
  have hI : t ∈ I := by
    have ht0 : φ t = 0 := RingHom.mem_ker.mp
      (hker.symm ▸ Ideal.subset_span (Set.mem_singleton t))
    change θ.hom (φ t) = 0
    rw [ht0, map_zero]
  have hJ : IsSMulRegular (R ⧸ J) t :=
    quotient_parameter_regular ψ hψ t (pullback_parameter_nonzero h q e t hker hne)
  have hImap : I.map φ = RingHom.ker θ.hom := by
    change (RingHom.ker (θ.hom.comp φ)).map φ = _
    rw [← RingHom.comap_ker, Ideal.map_comap_of_surjective φ hφ]
  have hJmap : J.map φ = RingHom.ker (v.stalkMap q).hom :=
    (ProperIntersectionTorCycle.ker_stalkMap_of_isPullback h.flip q e).symm
  have hcomp : j.stalkMap y ≫ θ =
      (X.presheaf.stalkCongr (Inseparable.of_eq ex)).hom ≫ (l ≫ j).stalkMap z := by
    dsimp only [θ]
    rw [← Category.assoc, j.stalkMap_congr_point y (l z) hz,
      Scheme.Hom.stalkMap_comp, Category.assoc]
    rfl
  obtain ⟨ew⟩ := closedModuleStalkQuotient w (a q) x e
  obtain ⟨elX⟩ := closedModuleStalkQuotient (l ≫ j) z x ex
  obtain ⟨ev⟩ := closedModuleStalkQuotientAt v q
  obtain ⟨elD⟩ := closedModuleStalkQuotient l z y hz
  have hel : RingHom.ker ((X.presheaf.stalkCongr (Inseparable.of_eq ex)).hom ≫
      (l ≫ j).stalkMap z).hom = I := by
    rw [← hcomp]
    rfl
  let elX' := elX.trans (Submodule.quotEquivOfEq _ _ hel)
  let ev' := ev.trans (Submodule.quotEquivOfEq _ _ hJmap.symm)
  let elD' := elD.trans (Submodule.quotEquivOfEq _ _ hImap.symm)
  calc
    _ = Module.length R (Tor (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R (R ⧸ J)) m) :=
      ((torSymmetryEquiv _ _ m).trans (torCongr elX'.toModuleIso ew.toModuleIso m)).length_eq
    _ = Module.length S (Tor (ModuleCat.of S (S ⧸ I.map φ)) (ModuleCat.of S (S ⧸ J.map φ)) m) :=
      SpecializationTorAlgebra.torLength_quotient_parameter t ht hφ hker I J hI hJ m
    _ = _ :=
      ((torSymmetryEquiv _ _ m).trans (torCongr ev'.symm.toModuleIso elD'.symm.toModuleIso m)).length_eq

private lemma torCoefficient_eq_of_lengths {k : Type u} [Field k] {X D : Scheme.{u}}
    [IsNoetherian X] [IsNoetherian D]
    (p : X ⟶ Spec (.of k)) (pD : D ⟶ Spec (.of k)) [Smooth p] [Smooth pD]
    (M N : X.Modules) (M' N' : D.Modules) (hM : IsCoherent M) (hM' : IsCoherent M')
    (x : X) (y : D)
    (h : ∀ m, Module.length (X.presheaf.stalk x) (stalkTor M N x m) =
      Module.length (D.presheaf.stalk y) (stalkTor M' N' y m)) :
    torCoefficient M N x = torCoefficient M' N' y := by
  let dX := (IsLocalRing.maximalIdeal (X.presheaf.stalk x)).spanFinrank
  let dD := (IsLocalRing.maximalIdeal (D.presheaf.stalk y)).spanFinrank
  let d := max dX dD
  change cutoffEuler _ _ dX = cutoffEuler _ _ dD
  rw [← cutoffEuler_eq_of_vanishes_above _ _ dX d (le_max_left _ _)
      (ProperIntersectionTorCycle.stalkTorVanishes p M N x hM),
    ← cutoffEuler_eq_of_vanishes_above _ _ dD d (le_max_right _ _)
      (ProperIntersectionTorCycle.stalkTorVanishes pD M' N' y hM')]
  apply Finset.sum_congr rfl
  intro m _
  rw [h m]

private lemma fiber_intersection_support {X D W V F : Scheme.{u}}
    {j : D ⟶ X} [IsClosedImmersion j] {w : W ⟶ X}
    {a : V ⟶ W} {v : V ⟶ D} (h : IsPullback a v w j) (l : F ⟶ D) :
    j '' IntersectionSupport v l = IntersectionSupport w (l ≫ j) := by
  have hr := range_pullback_comp h
  ext x
  constructor
  · rintro ⟨y, ⟨⟨q, rfl⟩, ⟨z, hz⟩⟩, rfl⟩
    have hx : j (v q) ∈ Set.range (v ≫ j) := ⟨q, rfl⟩
    rw [hr] at hx
    exact ⟨hx.1, ⟨z, congrArg j hz⟩⟩
  · rintro ⟨hx, ⟨z, rfl⟩⟩
    have hq : j (l z) ∈ Set.range (v ≫ j) := by
      rw [hr]
      exact ⟨hx, ⟨l z, rfl⟩⟩
    obtain ⟨q, hq⟩ := hq
    have e : v q = l z := j.isClosedEmbedding.injective hq
    exact ⟨l z, ⟨⟨q, e⟩, ⟨z, rfl⟩⟩, rfl⟩

private lemma intersection_apply_zero_off_support {X A B : Scheme.{u}} [IsNoetherian X]
    (d : ℤ) (i : A ⟶ X) (j : B ⟶ X) (x : CyclePoint X d)
    (hx : x.1 ∉ IntersectionSupport i j) : intersectionCycle d i j x = 0 := by
  classical
  change (if x.1 ∈ genericPointsIn (IntersectionSupport i j) then _ else 0) = 0
  refine ite_eq_right ?_
  rintro ⟨z, _, hz⟩
  exact hx (hz ▸ z.property)

/-- The ambient product with a subscheme of the fibre is the pushed-forward fibre product of cycles. -/
theorem fiber_product_eq : fiberProductEqType.{u} := by
  classical
  intro k _ _ X D W V F _ _ _ _ _ p pD _ _ _ _ _ _ n r s hX hD j _ _ w _ a v _ l _ h hw hv hl hvl hparam
  let d := r + s - n
  have hS := fiber_intersection_support h l
  have hwl : topologicalKrullDim (IntersectionSupport w (l ≫ j)) ≤ dimBound d := by
    rw [← hS, dim_image_closed j]
    exact hvl
  have hlX : topologicalKrullDim ↥(Set.range (l ≫ j)) ≤ dimBound s := by
    change topologicalKrullDim ↥(Set.range (j ∘ l)) ≤ _
    rw [Set.range_comp, dim_image_closed j]
    exact hl
  rw [closed_product_toCycle p (n + 1) hX (r + 1) s d (by dsimp [d]; omega)
    w (l ≫ j) hw hlX hwl, closedProduct_eq_intersection pD n hD r s v l hv hl hvl]
  congr 1
  ext x
  change intersectionCycle d w (l ≫ j) x =
    Finsupp.mapDomain (closedCyclePoint j d) (intersectionCycle d v l) x
  by_cases hx : x.1 ∈ IntersectionSupport w (l ≫ j)
  · obtain ⟨y, hy, hyx⟩ := hS.symm ▸ hx
    have hyd : HasDimension (pointDim y) d := by
      have hdj : pointDim (j y) = pointDim y := pointDim_closedImmersion j y
      rw [← hdj, hyx]
      exact x.2
    let cy : CyclePoint D d := ⟨y, hyd⟩
    have hcx : closedCyclePoint j d cy = x := Subtype.ext hyx
    rw [← hcx, Finsupp.mapDomain_apply_of_injective (closedCyclePoint j d).injective,
      intersectionCycle_apply_eq_torCoefficient p _ _ _ hwl,
      intersectionCycle_apply_eq_torCoefficient pD _ _ _ hvl]
    obtain ⟨⟨q, hq⟩, ⟨z, hz⟩⟩ := hy
    have hz' : v q = l z := hq.trans hz.symm
    obtain ⟨t, _, ht, hker, hne⟩ := hparam q ⟨z, hz'.symm⟩
    apply torCoefficient_eq_of_lengths p pD _ _ _ _
      (ChowCycleGroups.closedModuleCoherent w) (ChowCycleGroups.closedModuleCoherent v)
    change ∀ m, Module.length (X.presheaf.stalk (j y))
        (stalkTor (closedModule w) (closedModule (l ≫ j)) (j y) m) =
      Module.length (D.presheaf.stalk y) (stalkTor (closedModule v) (closedModule l) y m)
    rw [← hq]
    exact fiber_tor_lengths p h l q z hz' t ht hker hne
  · rw [intersection_apply_zero_off_support d w (l ≫ j) x hx]
    symm
    apply Finsupp.mapDomain_of_notMem_image_support
    rintro ⟨y, hy, hyx⟩
    have hy' : y.1 ∈ IntersectionSupport v l := by
      by_contra hy'
      exact (Finsupp.mem_support_iff.mp hy) (intersection_apply_zero_off_support d v l y hy')
    apply hx
    rw [← hS]
    exact ⟨y.1, hy', congrArg Subtype.val hyx⟩

end
end SchemeFoundations.CartierFiberCycleProducts
