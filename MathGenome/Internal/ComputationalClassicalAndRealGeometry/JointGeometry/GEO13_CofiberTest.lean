import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CofiberTest
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableCoefficients
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableHurewicz
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EM
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EM_SuspensionPinch
import Mathlib.Algebra.Module.ULift
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.UniversalCoefficients
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellularSpectrum_CoefficientChange
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellularSpectrum_Suspension
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellularSpectrum_SphereWedges
import Mathlib.LinearAlgebra.Dual.Lemmas

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableHurewicz
noncomputable section

open CategoryTheory CategoryTheory.Limits Function HomologicalComplex
open JointGeometry.Spectra.Specs
open JointGeometry.CWReplacement.Specs (HasCWStructure IsOmegaSpectrum)
open JointGeometry.StableChains.Specs (FilteredCW integralHomology modTwoHomology)
open JointGeometry.CellularSpectrum.Specs (CellBoundedBelow cellularComplex)
open JointGeometry.StableCoefficients.Specs (convenient ModTwoCochains)
open JointGeometry.StableExact.Specs (Cohomology restriction convenientBoundary)

universe u

namespace JointGeometry.CofiberTest

private theorem exact_middle_annihilated
    {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {i : A →+ B} {δ : B →+ C} (hex : Exact i δ)
    {m n : ℕ} (hA : ∀ a : A, m • a = 0) (hC : ∀ c : C, n • c = 0)
    (b : B) : (m * n) • b = 0 := by
  have hz : δ (n • b) = 0 := (map_nsmul δ n b).trans (hC _)
  obtain ⟨a, ha⟩ := (hex _).mp hz
  rw [mul_smul, ← ha, ← map_nsmul, hA, map_zero]

private theorem subsingleton_of_modTwoQuotient
    {A : Type*} [AddCommGroup A] (h4 : ∀ a : A, (4 : ℕ) • a = 0)
    (hQ : Subsingleton (ModN A 2)) : Subsingleton A := by
  have divisible (a : A) : ∃ b : A, (2 : ℕ) • b = a := by
    have h : ModN.mkQ 2 a = 0 := hQ.elim _ _
    change (Submodule.Quotient.mk a : ModN A 2) = 0 at h
    rw [Submodule.Quotient.mk_eq_zero] at h
    obtain ⟨b, hb⟩ := h
    refine ⟨b, ?_⟩
    rw [two_nsmul, ← two_zsmul]
    exact hb
  refine ⟨fun a b => ?_⟩
  have zero (x : A) : x = 0 := by
    obtain ⟨y, rfl⟩ := divisible x
    obtain ⟨z, rfl⟩ := divisible y
    rw [← mul_smul]
    exact h4 z
  exact (zero a).trans (zero b).symm

private theorem least_nontrivial_degree {A : ℤ → Type*}
    (hconn : ∀ j < 0, Subsingleton (A j)) (h : ∃ j, ¬ Subsingleton (A j)) :
    ∃ k : ℤ, (¬ Subsingleton (A k)) ∧ ∀ j < k, Subsingleton (A j) := by
  classical
  have hex : ∃ n : ℕ, ¬ Subsingleton (A (n : ℤ)) := by
    obtain ⟨j, hj⟩ := h
    have hj0 : 0 ≤ j := le_of_not_gt (fun hn => hj (hconn j hn))
    exact ⟨j.toNat, by simpa only [Int.toNat_of_nonneg hj0] using hj⟩
  refine ⟨(Nat.find hex : ℤ), Nat.find_spec hex, ?_⟩
  intro j hj
  by_cases hj0 : j < 0
  · exact hconn j hj0
  · have hcast := Int.toNat_of_nonneg (le_of_not_gt hj0)
    have hj' : j.toNat < Nat.find hex := by omega
    simpa only [hcast, not_not] using Nat.find_min hex hj'

/-- The first-degree argument on a bounded-below cellular model whose stable
homotopy and represented cohomology satisfy the cone vanishing hypotheses. -/
theorem homotopyVanishes_of_cohomologyVanishes
    (coeff : StableCoefficients.Specs.Expected.coefficientSequence.{u})
    (dual : StableCoefficients.Specs.Expected.fieldDuality.{u})
    (represented : StableCoefficients.Specs.Expected.representedComparison.{u})
    (hur : StableHurewicz.Specs.Expected.stableHurewicz.{u})
    (D : EM.Specs.Family.{u}) (C : FilteredCW.{u})
    (hCW : HasCWStructure C.spectrum) (hb : CellBoundedBelow C)
    (hCG : ∀ n, IsCGWH (C.spectrum.stage n))
    (hconn : ∀ j < 0, Subsingleton (stablePi C.spectrum j))
    (h4 : ∀ (j : ℤ) (x : stablePi C.spectrum j), (4 : ℕ) • x = 0)
    (hcoh : ∀ q : ℤ, Subsingleton (Cohomology (convenient C.spectrum hCG) (EM.Specs.spectrum D) q)) :
    ∀ j : ℤ, Subsingleton (stablePi C.spectrum j) := by
  classical
  by_contra hAll
  obtain ⟨k, hk, hbelow⟩ := least_nontrivial_degree hconn (not_forall.mp hAll)
  obtain ⟨_, ⟨e⟩⟩ := hur C.spectrum hCW hconn k hbelow
  obtain ⟨p, hr⟩ := represented
  let := p
  obtain ⟨r⟩ := hr D C hb hCG k
  have : Subsingleton ((ModTwoCochains C).homology k) :=
    ⟨fun a b => r.symm.injective ((hcoh k).elim _ _)⟩
  obtain ⟨comparison, _, hsurj⟩ := dual C hb k
  have hdual : Subsingleton (Module.Dual (ZMod 2) (modTwoHomology C.spectrum k)) :=
    hsurj.subsingleton
  have hmod : Subsingleton (modTwoHomology C.spectrum k) := by
    rwa [Module.subsingleton_dual_iff] at hdual
  obtain ⟨_, _, _, hcoeff⟩ := coeff C hb
  obtain ⟨j, hj, _, _, _⟩ := hcoeff k
  have hQ : Subsingleton (ModN (integralHomology C.spectrum k) 2) :=
    ⟨fun a b => hj (hmod.elim _ _)⟩
  have h4H (a : integralHomology C.spectrum k) : (4 : ℕ) • a = 0 := by
    obtain ⟨x, rfl⟩ := e.surjective a
    rw [← map_nsmul, h4, map_zero]
  have hH := subsingleton_of_modTwoQuotient h4H hQ
  exact hk ⟨fun a b => e.injective (hH.elim _ _)⟩

private theorem cofiberHomotopy
    {E F : ConvenientSpectrum.{u}} (f : E ⟶ F)
    (hE : HasCWStructure E.obj) (hF : HasCWStructure F.obj)
    (cE : ∀ j < 0, Subsingleton (stablePi E.obj j))
    (cF : ∀ j < 0, Subsingleton (stablePi F.obj j))
    (eE : ∀ (j : ℤ) (x : stablePi E.obj j), (2 : ℕ) • x = 0)
    (eF : ∀ (j : ℤ) (x : stablePi F.obj j), (2 : ℕ) • x = 0) :
    let C := (convenientMappingCofiber f).obj
    (∀ j < 0, Subsingleton (stablePi C j)) ∧
    (∀ (j : ℤ) (x : stablePi C j), (4 : ℕ) • x = 0) ∧
    ((∀ j : ℤ, Subsingleton (stablePi C j)) → convenientStableEquivalence f) := by
  obtain ⟨comp, h⟩ := StableExact.homotopyCofiberExact.{u}
  let s := Classical.choose comp
  have hex := h f hE hF ⟨0, cE⟩ ⟨0, cF⟩
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨d, rfl⟩ : ∃ d : ℤ, d + 1 = j := ⟨j - 1, sub_add_cancel j 1⟩
    have i := (hex d).2.1
    refine ⟨fun x y => ?_⟩
    have zero (a : stablePi (convenientMappingCofiber f).obj (d + 1)) : a = 0 := by
      have hEd := cE d (by omega)
      obtain ⟨b, rfl⟩ := (i a).mp (hEd.elim _ _)
      rw [(cF (d + 1) hj).elim b 0, map_zero]
    exact (zero x).trans (zero y).symm
  · intro j x
    obtain ⟨d, rfl⟩ : ∃ d : ℤ, d + 1 = j := ⟨j - 1, sub_add_cancel j 1⟩
    exact exact_middle_annihilated
      (i := (stablePiMap (convenientCofiberInclusion f).hom (d + 1)).hom)
      (δ := (stablePiMap (convenientBoundary f).hom (d + 1) ≫ (s E.obj d).inv).hom)
      (hex d).2.1 (eF (d + 1)) (eE d) x
  · intro hC j
    have hinj := (hex j).2.2
    have hsurj := (hex (j - 1)).1
    rw [sub_add_cancel] at hsurj
    apply (ConcreteCategory.isIso_iff_bijective _).2
    change Bijective (stablePiMap f.hom j).hom
    refine ⟨(injective_iff_map_eq_zero _).2 ?_, ?_⟩
    · intro x hx
      obtain ⟨a, rfl⟩ := (hinj x).mp hx
      rw [(hC (j + 1)).elim a 0, map_zero]
    · intro x
      exact (hsurj x).mp ((hC j).elim _ _)

private theorem cofiberCohomology
    {E F H : ConvenientSpectrum.{u}} (f : E ⟶ F)
    (hE : HasCWStructure E.obj) (hF : HasCWStructure F.obj)
    (cE : ∀ j < 0, Subsingleton (stablePi E.obj j))
    (cF : ∀ j < 0, Subsingleton (stablePi F.obj j))
    (hf : ∀ q : ℤ, Bijective (restriction f H q)) :
    ∀ q : ℤ, Subsingleton (Cohomology (convenientMappingCofiber f) H q) := by
  obtain ⟨p, hs⟩ := StableExact.representedCofiberExact.{u}
  let := p
  obtain ⟨s, _, h⟩ := hs
  have hex := h f hE hF ⟨0, cE⟩ ⟨0, cF⟩ H
  intro q
  obtain ⟨d, rfl⟩ : ∃ d : ℤ, d + 1 = q := ⟨q - 1, sub_add_cancel q 1⟩
  refine ⟨fun x y => ?_⟩
  have zero (a : Cohomology (convenientMappingCofiber f) H (d + 1)) : a = 0 := by
    have ha : restriction (convenientCofiberInclusion f) H (d + 1) a = 0 := by
      apply (hf (d + 1)).1
      rw [(hex (d + 1)).1.apply_apply_eq_zero]
      simp [StableExact.Specs.restriction]
    obtain ⟨b, rfl⟩ := ((hex d).2.2 a).mp ha
    obtain ⟨c, rfl⟩ := (hf d).2 b
    exact (hex d).2.1.apply_apply_eq_zero c
  exact (zero x).trans (zero y).symm

open private cwAdmitsSpectrumLifts mappingPathLiftMap
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels

/-- It is enough to detect stable homotopy on connective CW models whose
mod-two represented cohomology vanishes and whose homotopy is killed by four. -/
theorem cofiberTest_of_detection
    (detect : ∀ (D : EM.Specs.Family.{u}) (C : ConvenientSpectrum.{u}), HasCWStructure C.obj →
      (∀ j < 0, Subsingleton (stablePi C.obj j)) →
      (∀ (j : ℤ) (x : stablePi C.obj j), (4 : ℕ) • x = 0) →
      (∀ q : ℤ, Subsingleton (Cohomology C (EM.Specs.spectrum D) q)) →
      ∀ j : ℤ, Subsingleton (stablePi C.obj j)) :
    Specs.Expected.cofiberTest.{u} := by
  intro D E F f cE cF eE eF hf
  obtain ⟨E', a, hE', _, ha⟩ := CWReplacement.cwReplacement E
  obtain ⟨F', b, hF', hbₗ, hb⟩ := CWReplacement.cwReplacement F
  obtain ⟨w, ⟨hw⟩⟩ := mappingPathLiftMap b.hom (cwAdmitsSpectrumLifts hE') hbₗ
    (a.hom ≫ f.hom)
  let f' : E' ⟶ F' := ⟨w⟩
  have liftHypothesesGeneral {m : ℕ} {X Y : ConvenientSpectrum.{u}} (g : X ⟶ Y)
      (hg : convenientStableEquivalence g)
      (cY : ∀ j < 0, Subsingleton (stablePi Y.obj j))
      (eY : ∀ (j : ℤ) (x : stablePi Y.obj j), m • x = 0) :
      (∀ j < 0, Subsingleton (stablePi X.obj j)) ∧
      (∀ (j : ℤ) (x : stablePi X.obj j), m • x = 0) := by
    let e (j : ℤ) := by
      letI : IsIso (stablePiMap g.hom j) := hg j
      exact (asIso (stablePiMap g.hom j)).addCommGroupIsoToAddEquiv
    refine ⟨fun j hj => ⟨fun x y => (e j).injective ((cY j hj).elim _ _)⟩, ?_⟩
    intro j x
    apply (e j).injective
    rw [map_nsmul, map_zero, eY]
  obtain ⟨cE', eE'⟩ := liftHypothesesGeneral a ha cE eE
  obtain ⟨cF', eF'⟩ := liftHypothesesGeneral b hb cF eF
  have square : stableLocalization.map f' ≫ stableLocalization.map b =
      stableLocalization.map a ≫ stableLocalization.map f := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact StableModels.localized_maps_eq_of_homotopy (f := f' ≫ b) (g := a ≫ f) hw
  have hf' (q : ℤ) : Bijective (restriction f' (EM.Specs.spectrum D) q) := by
    let H := EM.Specs.spectrum D
    have : IsIso (stableLocalization.map a) := convenientStableEquivalence.Q_inverts a ha
    have : IsIso (stableLocalization.map b) := convenientStableEquivalence.Q_inverts b hb
    have ha' : Bijective (restriction a H q) :=
      (asIso (stableLocalization.map a)).homFromEquiv.symm.bijective
    have hb' : Bijective (restriction b H q) :=
      (asIso (stableLocalization.map b)).homFromEquiv.symm.bijective
    have eq : restriction f' H q ∘ restriction b H q =
        restriction a H q ∘ restriction f H q := by
      funext x
      simp only [Function.comp_apply, StableExact.Specs.restriction, ← Category.assoc, square]
    apply (Bijective.of_comp_iff _ hb').mp
    rw [eq]
    exact ha'.comp (hf q)
  obtain ⟨cC, eC, conclude⟩ := cofiberHomotopy f' hE' hF' cE' cF' eE' eF'
  have cohC := cofiberCohomology f' hE' hF' cE' cF' hf'
  let X := convenientMappingCofiber f'
  obtain ⟨C, g, hC, _, hg⟩ := CWReplacement.cwReplacement X
  obtain ⟨cModel, eModel⟩ := liftHypothesesGeneral g hg cC eC
  have hcoh (q : ℤ) : Subsingleton (Cohomology C (EM.Specs.spectrum D) q) := by
    have : IsIso (stableLocalization.map g) := convenientStableEquivalence.Q_inverts g hg
    let z := stableLocalization.obj (convenientShift q (EM.Specs.spectrum D))
    let e := (asIso (stableLocalization.map g)).homFromEquiv (Z := z)
    exact ⟨fun a b => e.injective ((cohC q).elim _ _)⟩
  have hModel := detect D C hC cModel eModel hcoh
  have hfIso := conclude fun j => by
    have : IsIso (stablePiMap g.hom j) := hg j
    let e := (asIso (stablePiMap g.hom j)).addCommGroupIsoToAddEquiv
    exact ⟨fun a b => e.symm.injective ((hModel j).elim _ _)⟩
  intro j
  let P := stablePiFunctor j
  change IsIso (P.map f.hom)
  have : IsIso (P.map a.hom) := ha j
  have : IsIso (P.map b.hom) := hb j
  have : IsIso (P.map f'.hom) := hfIso j
  have hs : P.map f'.hom ≫ P.map b.hom = P.map a.hom ≫ P.map f.hom := by
    rw [← P.map_comp, ← P.map_comp]
    exact StableModels.stablePiMap_eq_of_homotopy hw j
  have : IsIso (P.map a.hom ≫ P.map f.hom) := hs ▸ inferInstance
  exact IsIso.of_isIso_comp_left (P.map a.hom) (P.map f.hom)

/-- The cellular proof follows if the connective CW models can be chosen
with a stable lower bound on cell degrees. -/
theorem cofiberTest_of_connectiveModels
    (coeff : StableCoefficients.Specs.Expected.coefficientSequence.{u})
    (dual : StableCoefficients.Specs.Expected.fieldDuality.{u})
    (represented : StableCoefficients.Specs.Expected.representedComparison.{u})
    (hur : StableHurewicz.Specs.Expected.stableHurewicz.{u})
    (model : ∀ (X : ConvenientSpectrum.{u}), (∀ j < 0, Subsingleton (stablePi X.obj j)) →
      ∃ (C : FilteredCW.{u}) (hCG : ∀ n, IsCGWH (C.spectrum.stage n)),
        HasCWStructure C.spectrum ∧ CellBoundedBelow C ∧
        ∃ g : convenient C.spectrum hCG ⟶ X, convenientStableEquivalence g) :
    Specs.Expected.cofiberTest.{u} := by
  apply cofiberTest_of_detection
  intro D X _ cX eX cohX
  obtain ⟨C, hCG, hCW, hBound, g, hg⟩ := model X cX
  let e (j : ℤ) := by
    letI : IsIso (stablePiMap g.hom j) := hg j
    exact (asIso (stablePiMap g.hom j)).addCommGroupIsoToAddEquiv
  have cModel (j : ℤ) (hj : j < 0) : Subsingleton (stablePi C.spectrum j) :=
    ⟨fun x y => (e j).injective ((cX j hj).elim _ _)⟩
  have eModel (j : ℤ) (x : stablePi C.spectrum j) : (4 : ℕ) • x = 0 := by
    apply (e j).injective
    rw [map_nsmul, map_zero, eX]
  have hcoh (q : ℤ) : Subsingleton
      (Cohomology (convenient C.spectrum hCG) (EM.Specs.spectrum D) q) := by
    have : IsIso (stableLocalization.map g) := convenientStableEquivalence.Q_inverts g hg
    let z := stableLocalization.obj (convenientShift q (EM.Specs.spectrum D))
    let e := (asIso (stableLocalization.map g)).homFromEquiv (Z := z)
    exact ⟨fun a b => e.injective ((cohX q).elim _ _)⟩
  have hModel := homotopyVanishes_of_cohomologyVanishes
    coeff dual represented hur D C hCW hBound hCG cModel eModel hcoh
  exact fun j => ⟨fun a b => (e j).symm.injective ((hModel j).elim _ _)⟩

section SingularCoefficients

open JointGeometry.StableChains (assembledHomologyIso reducedHomologyColimitIso reducedHomologyDiagram)
open JointGeometry.StableChains.Specs (assembledChains)
open private assembledReduction assembledReduction_shortExact homologyMap_two restrictedHomology
  complexReductionSequence
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellularSpectrum_CoefficientChange

/-- The singular chain coefficient sequence works at the spectrum level
without restrictions on the cell dimensions. -/
theorem integralHomology_two_surjective
    (E : Spectrum.{u}) (k : ℤ) (h : Subsingleton (modTwoHomology E k)) :
    Function.Surjective (fun x : integralHomology E k => (2 : ℕ) • x) := by
  have hs := assembledReduction_shortExact E
  let e := restrictedHomology (assembledChains (ZMod 2) E) k ≪≫
    (StableCoefficients.Specs.resTwo.{u}).mapIso (assembledHomologyIso (ZMod 2) E k)
  have hzero : Subsingleton (((StableCoefficients.Specs.resTwo.{u}).mapHomologicalComplex
      (.down ℤ)).obj (assembledChains (ZMod 2) E) |>.homology k) :=
    ⟨fun a b => (ModuleCat.mono_iff_injective e.hom).mp inferInstance (h.elim _ _)⟩
  let S := ShortComplex.mk (homologyMap ((2 : ℤ) • 𝟙 (assembledChains ℤ E)) k)
    (homologyMap (assembledReduction E) k)
    (by rw [← homologyMap_comp, (complexReductionSequence (assembledReduction E)).zero,
      homologyMap_zero])
  have hf := (ShortComplex.moduleCat_exact_iff S).mp (hs.homology_exact₂ k)
  let i := (assembledHomologyIso ℤ E k).toLinearEquiv
  intro z
  obtain ⟨x, hx⟩ := hf (i.symm z) (hzero.elim _ _)
  change homologyMap ((2 : ℤ) • 𝟙 (assembledChains ℤ E)) k x = i.symm z at hx
  rw [homologyMap_two] at hx
  have hx' : (2 : ℤ) • x = i.symm z := hx
  refine ⟨i x, ?_⟩
  change (2 : ℕ) • i x = (z : StableChains.Specs.homology ℤ E k)
  have hz := (congrArg i hx').trans (i.apply_symm_apply (z : StableChains.Specs.homology ℤ E k))
  simpa only [two_nsmul, two_zsmul, map_add] using hz

/-- The first nontrivial degree of a connective spectrum with homotopy
annihilated by four has nontrivial stable mod-two singular homology. -/
theorem homotopyVanishes_of_modTwoHomologyVanishes
    (hur : StableHurewicz.Specs.Expected.stableHurewicz.{u})
    (E : ConvenientSpectrum.{u}) (hCW : HasCWStructure E.obj)
    (hconn : ∀ j < 0, Subsingleton (stablePi E.obj j))
    (h4 : ∀ (j : ℤ) (x : stablePi E.obj j), (4 : ℕ) • x = 0)
    (hmod : ∀ k : ℤ, 0 ≤ k → Subsingleton (modTwoHomology E.obj k)) :
    ∀ j : ℤ, Subsingleton (stablePi E.obj j) := by
  classical
  by_contra hAll
  obtain ⟨k, hk, hlow⟩ := least_nontrivial_degree hconn (not_forall.mp hAll)
  obtain ⟨_, ⟨e⟩⟩ := hur E.obj hCW hconn k hlow
  have hk₀ : 0 ≤ k := le_of_not_gt (fun h => hk (hconn k h))
  have hd := integralHomology_two_surjective E.obj k (hmod k hk₀)
  have hH (x : integralHomology E.obj k) : x = 0 := by
    obtain ⟨a, rfl⟩ := hd x
    obtain ⟨b, rfl⟩ := hd a
    obtain ⟨y, rfl⟩ := e.surjective b
    change (2 : ℕ) • ((2 : ℕ) • e y) = 0
    rw [← mul_smul]
    change (4 : ℕ) • e y = 0
    rw [← map_nsmul, h4, map_zero]
  exact hk ⟨fun a b => e.injective ((hH _).trans (hH _).symm)⟩

/-- A comparison sufficient for the cofiber test need only detect stable
mod-two homology in nonnegative degrees. -/
theorem cofiberTest_of_singularDetection
    (hur : StableHurewicz.Specs.Expected.stableHurewicz.{u})
    (detect : ∀ (D : EM.Specs.Family.{u}) (E : ConvenientSpectrum.{u}), HasCWStructure E.obj →
      ∀ (k : ℤ), 0 ≤ k → Subsingleton (Cohomology E (EM.Specs.spectrum D) k) →
        Subsingleton (modTwoHomology E.obj k)) :
    Specs.Expected.cofiberTest.{u} := by
  apply cofiberTest_of_detection
  intro D E hCW hconn h4 hcoh
  exact homotopyVanishes_of_modTwoHomologyVanishes hur E hCW hconn h4
    (fun k hk => detect D E hCW k hk (hcoh k))

/-- A nonzero stable mod-two homology group supplies a compatible system of
stage functionals, with some stage detecting a nonzero value. -/
theorem exists_compatibleStageFunctionals
    (E : Spectrum.{u}) (k : ℤ) (hn : ¬ Subsingleton (modTwoHomology E k)) :
    let F := reducedHomologyDiagram (ZMod 2) E k
    ∃ l : ∀ n, F.obj n ⟶ ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2)),
      (∀ n : ℕ, F.map (homOfLE (Nat.le_succ n)) ≫ l (n+1) = l n) ∧
      ∃ n, l n ≠ 0 := by
  classical
  let F := reducedHomologyDiagram (ZMod 2) E k
  let e := (reducedHomologyColimitIso (ZMod 2) E k).toLinearEquiv
  have h : ¬ Subsingleton ↥(colimit F) := fun hz =>
    hn ⟨fun a b => e.injective (hz.elim (e a) (e b))⟩
  have : Nontrivial ↥(colimit F) := not_subsingleton_iff_nontrivial.mp h
  have : Nontrivial (Module.Dual (ZMod 2) ↥(colimit F)) := by
    rw [Module.nontrivial_dual_iff]
    infer_instance
  obtain ⟨l, hl⟩ := exists_ne (0 : Module.Dual (ZMod 2) ↥(colimit F))
  let f : colimit F ⟶ ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2)) := ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap.comp l)
  refine ⟨fun n => colimit.ι F n ≫ f, ?_, ?_⟩
  · intro n
    rw [← Category.assoc, colimit.w]
  · by_contra! he
    apply hl
    have hf : f = 0 := by
      apply colimit.hom_ext
      intro n
      rw [he n, comp_zero]
    ext x
    have hx := ConcreteCategory.congr_hom hf x
    exact congrArg ULift.down hx

end SingularCoefficients

section Rectification

open scoped unitInterval
open JointGeometry.SpaceCofibers.Specs (BasedPair subspace inclusion)
open JointGeometry.SpaceCofibers (cwStructure toP202Subcomplex toP202Subcomplex_carrier)
open P202Specs.Topology.HomotopyExtension (subcomplexInclusion)

/-- Based homotopy extension across the actual structure map of a CW spectrum. -/
private theorem extendStructureHomotopy {E : Spectrum.{u}}
    (hE : HasCWStructure E) (n : ℕ) {Y : BasedSpace.{u}}
    (g : BasedMap (E.stage (n + 1)) Y) (f : BasedMap (suspension (E.stage n)) Y)
    (H : (g.comp (E.structureMap n)).hom.HomotopicRel f.hom {(suspension (E.stage n)).point}) :
    ∃ g' : BasedMap (E.stage (n + 1)) Y,
      g.hom.HomotopicRel g'.hom {(E.stage (n + 1)).point} ∧
        g'.comp (E.structureMap n) = f := by
  obtain ⟨X, e, he, hA, _⟩ := hE
  obtain ⟨A, a, ha⟩ := hA n
  obtain ⟨H⟩ := H
  let X' := X (n + 1)
  let := cwStructure X'
  let P := toP202Subcomplex X' A.subcomplex
  let e' := e (n + 1)
  have hP : P.carrier = (A.subcomplex : Set X'.toBasedSpace) :=
    toP202Subcomplex_carrier X' _
  let p : C(P, subspace A) := ⟨fun x => ⟨x, hP ▸ x.property⟩,
    continuous_subtype_val.subtype_mk _⟩
  let v : C(P, suspension (E.stage n)) := (⟨a.symm, a.symm.continuous⟩ : C(subspace A, suspension (E.stage n))).comp p
  have hv (x : P) : E.structureMap n (v x) = e' x.val := by
    rw [ha]
    change e' (a (a.symm (p x))).val = e' (p x).val
    rw [a.apply_symm_apply]
  let H' : ((g.hom.comp (⟨e', e'.continuous⟩ : C(X'.toBasedSpace, E.stage (n+1)))).comp (subcomplexInclusion P)).Homotopy
      (f.hom.comp v) :=
    { toContinuousMap := H.toContinuousMap.comp (ContinuousMap.fst.prodMk (v.comp ContinuousMap.snd))
      map_zero_left := fun z => by
        change H (0, v z) = g (e' z.val)
        rw [H.apply_zero]
        exact congrArg g (hv z)
      map_one_left := fun z => H.apply_one (v z) }
  obtain ⟨G, K, hk⟩ := P202.Topology.cwHomotopyExtension
    X'.toBasedSpace Y P (g.hom.comp (⟨e', e'.continuous⟩ : C(X'.toBasedSpace, E.stage (n+1)))) (f.hom.comp v) H'
  let x₀ : P := ⟨X'.point, hP.symm ▸ A.point_mem⟩
  have ha₀ : a (suspension (E.stage n)).point = (subspace A).point := by
    apply Subtype.ext
    apply e'.injective
    exact (ha _).symm.trans ((E.structureMap n).point_eq.trans (he (n+1)).symm)
  have hv₀ : v x₀ = (suspension (E.stage n)).point := by
    change a.symm (subspace A).point = _
    exact a.symm_apply_eq.mpr ha₀.symm
  have hpoint (t : I) : K (t, X'.point) = Y.point := by
    calc
      K (t, X'.point) = H (t, v x₀) := hk t x₀
      _ = Y.point := by rw [hv₀, H.eq_fst t (Set.mem_singleton _), (g.comp _).point_eq]
  let g' : BasedMap (E.stage (n+1)) Y :=
    ⟨G.comp (⟨e'.symm, e'.symm.continuous⟩ : C(E.stage (n+1), X'.toBasedSpace)), by
      change G (e'.symm (E.stage (n+1)).point) = Y.point
      rw [← he (n+1), e'.symm_apply_apply, ← K.apply_one]
      exact hpoint 1⟩
  refine ⟨g', ⟨{
    toContinuousMap := K.toContinuousMap.comp
      (ContinuousMap.fst.prodMk ((⟨e'.symm, e'.symm.continuous⟩ : C(E.stage (n+1), X'.toBasedSpace)).comp ContinuousMap.snd))
    map_zero_left := fun z => by
      change K (0, e'.symm z) = g z
      rw [K.apply_zero]
      exact congrArg g (e'.apply_symm_apply z)
    map_one_left := fun z => K.apply_one (e'.symm z)
    prop' := ?_ }⟩, ?_⟩
  · intro t z hz
    have hz' : z = (E.stage (n+1)).point := hz
    subst z
    change K (t, e'.symm (E.stage (n+1)).point) = g (E.stage (n+1)).point
    rw [← he (n+1), e'.symm_apply_apply, hpoint, he, g.point_eq]
  · ext z
    let x : P := ⟨(a z).val, hP.symm ▸ (a z).property⟩
    change G (e'.symm (E.structureMap n z)) = f z
    rw [ha, e'.symm_apply_apply, ← K.apply_one]
    change K (1, x.val) = f z
    rw [hk 1 x]
    change H (1, v x) = f z
    rw [H.apply_one]
    exact congrArg f
      (show a.symm (p x) = z from a.symm_apply_eq.mpr rfl)

open private extendSuspensionHomotopy from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels

theorem strictifyStageMaps {E T : Spectrum.{u}} (hE : HasCWStructure E)
    (f : ∀ n, BasedMap (E.stage n) (T.stage n))
    (hf : ∀ n, ((f (n+1)).comp (E.structureMap n)).hom.HomotopicRel
      ((T.structureMap n).comp (suspMap (f n))).hom {(suspension (E.stage n)).point}) :
    ∃ g : E ⟶ T, ∀ n, (f n).hom.HomotopicRel (g.level n).hom {(E.stage n).point} := by
  classical
  let G (n : ℕ) := {g : BasedMap (E.stage n) (T.stage n) //
    (f n).hom.HomotopicRel g.hom {(E.stage n).point}}
  have step (n : ℕ) (g : G n) : ∃ b : G (n+1),
      b.val.comp (E.structureMap n) = (T.structureMap n).comp (suspMap g.val) := by
    obtain ⟨H⟩ := g.property
    obtain ⟨b, hb, hcomm⟩ := extendStructureHomotopy hE n _ _
      ((hf n).trans ⟨extendSuspensionHomotopy H (T.structureMap n)⟩)
    exact ⟨⟨b,hb⟩, hcomm⟩
  let s : ∀ n, G n := Nat.rec ⟨f 0, ContinuousMap.HomotopicRel.refl _⟩
    (fun n g => (step n g).choose)
  refine ⟨⟨fun n => (s n).val, ?_⟩, fun n => (s n).property⟩
  intro n t x
  exact congrArg (fun b : BasedMap (suspension (E.stage n)) (T.stage (n+1)) =>
    b (suspMk (E.stage n) t x)) ((step n (s n)).choose_spec)

end Rectification

section StageRepresentability

set_option backward.isDefEq.respectTransparency false

open JointGeometry.Homology.Specs (reducedHC)
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.SpaceCofibers.Specs (pullback)
open private suspensionBasedCW from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EMSpaces_SuspensionCW
open private pullback_comp_apply pullback_homotopic from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EMSpaces_Representability
open private pullback_const from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EM_SuspensionPinch
open private shiftNat_omega from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EM

private def chartMap {A B : BasedSpace.{u}} (e : A ≃ₜ B) (he : e A.point = B.point) :
    BasedMap A B := ⟨⟨e, e.continuous⟩, he⟩

def chartTransition {E : Spectrum.{u}} (X : ℕ → BasedCW.{u})
    (e : ∀ n, (X n).toBasedSpace ≃ₜ E.stage n)
    (he : ∀ n, e n (X n).point = (E.stage n).point) (n : ℕ) :
    BasedMap (suspension (X n).toBasedSpace) (X (n+1)).toBasedSpace :=
  (chartMap (e (n+1)).symm ((e (n+1)).symm_apply_eq.mpr (he (n+1)).symm)).comp
    ((E.structureMap n).comp (suspMap (chartMap (e n) (he n))))

private def nthEMShift (D : EM.Specs.Family.{u}) (k : ℕ) : Spectrum.{u} where
  stage n := (D.K (k + n)).toBasedSpace
  structureMap n := D.sigma (k + n)

private theorem nthEMShift_eq (D : EM.Specs.Family.{u}) (k : ℕ) :
    nthEMShift D k = (convenientShift (k : ℤ) (EM.Specs.spectrum D)).obj := by
  change nthEMShift D k = (forwardShift^[k]) (EM.Specs.spectrum D).obj
  let make (z : {j : ℕ → ℕ // ∀ n, j (n+1) = j n + 1}) : Spectrum.{u} :=
    ⟨fun n => (D.K (z.val n)).toBasedSpace, fun n => z.property n ▸ D.sigma (z.val n)⟩
  induction k with
  | zero =>
    let x : {j : ℕ → ℕ // ∀ n, j (n+1) = j n + 1} := ⟨fun n => 0 + n, by intro; rfl⟩
    let y : {j : ℕ → ℕ // ∀ n, j (n+1) = j n + 1} := ⟨id, by intro; rfl⟩
    change make x = make y
    exact congrArg make (Subtype.ext (funext Nat.zero_add))
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih]
    let x : {j : ℕ → ℕ // ∀ n, j (n+1) = j n + 1} := ⟨fun n => k + 1 + n, by intro; rfl⟩
    let y : {j : ℕ → ℕ // ∀ n, j (n+1) = j n + 1} := ⟨fun n => k + (n+1), by intro; rfl⟩
    change make x = make y
    exact congrArg make (Subtype.ext (funext (fun n => show k+1+n = k+(n+1) by omega)))

private theorem convenient_obj_injective :
    Function.Injective (fun E : ConvenientSpectrum.{u} => E.obj) := by
  intro ⟨A, hA⟩ ⟨B, hB⟩ h
  change A = B at h
  subst B
  rfl

/-- Compatible ordinary cohomology classes on the stages of a CW spectrum
yield a nonzero represented class as soon as one of the stage classes is nonzero. -/
theorem represented_nontrivial_of_compatibleStages
    (D : EM.Specs.Family.{u}) (E : ConvenientSpectrum.{u}) (hCW : HasCWStructure E.obj)
    (X : ℕ → BasedCW.{u}) (e : ∀ n, (X n).toBasedSpace ≃ₜ E.obj.stage n)
    (he : ∀ n, e n (X n).point = (E.obj.stage n).point)
    (k : ℕ) (a : ∀ n, reducedHC F₂ (X n).space (k + n : ℕ))
    (ha : ∀ n, pullback F₂ ((k+n : ℕ) + 1) (chartTransition X e he n) (a (n+1)) =
      (D.suspensionIso (X n) (k+n : ℕ)).hom (a n))
    (hne : ∃ n, a n ≠ 0) :
    ¬ Subsingleton (Cohomology E (EM.Specs.spectrum D) k) := by
  classical
  have hex (n : ℕ) : ∃ f : BasedMap (X n).toBasedSpace (D.K (k+n)).toBasedSpace,
      pullback F₂ (k+n : ℕ) f (D.universal (k+n)) = a n := by
    obtain ⟨r, hr⟩ := D.represents (k+n) (X n)
    obtain ⟨f, hf⟩ := Quotient.mk_surjective (r.symm (a n))
    exact ⟨f, (hr f).symm.trans ((congrArg r hf).trans (r.apply_symm_apply _))⟩
  choose f hf using hex
  let T := nthEMShift D k
  let u (n : ℕ) : BasedMap (X n).toBasedSpace (E.obj.stage n) := chartMap (e n) (he n)
  let v (n : ℕ) : BasedMap (E.obj.stage n) (X n).toBasedSpace :=
    chartMap (e n).symm ((e n).symm_apply_eq.mpr (he n).symm)
  let g (n : ℕ) : BasedMap (E.obj.stage n) (T.stage n) := (f n).comp (v n)
  have hc (n : ℕ) :
      (((f (n+1)).comp (chartTransition X e he n)).hom).HomotopicRel
        ((D.sigma (k+n)).comp (suspMap (f n))).hom {(suspension (X n).toBasedSpace).point} := by
    let S := suspensionBasedCW (X n)
    obtain ⟨r, hr⟩ := D.represents (k+n+1) S
    suffices (Quotient.mk _ ((f (n+1)).comp (chartTransition X e he n)) :
        basedHomotopyClasses S.toBasedSpace (D.K (k+n+1)).toBasedSpace) =
        Quotient.mk _ ((D.sigma (k+n)).comp (suspMap (f n))) from Quotient.exact this
    apply r.injective
    refine (hr ((f (n+1)).comp (chartTransition X e he n))).trans
      (Eq.trans ?_ (hr ((D.sigma (k+n)).comp (suspMap (f n)))).symm)
    rw [pullback_comp_apply]
    change pullback F₂ ((k+n+1 : ℕ) : ℤ) (chartTransition X e he n)
      (pullback F₂ ((k+n+1 : ℕ) : ℤ) (f (n+1)) (D.universal (k+n+1))) = _
    have hfn : pullback F₂ ((k+n+1 : ℕ) : ℤ) (f (n+1)) (D.universal (k+n+1)) = a (n+1) :=
      hf (n+1)
    have hleft : pullback F₂ ((k+n+1 : ℕ) : ℤ) (chartTransition X e he n) (a (n+1)) =
        (D.suspensionIso (X n) (k+n : ℕ)).hom (a n) := by
      exact ha n
    have hδ : pullback F₂ ((k+n+1 : ℕ) : ℤ) (D.sigma (k+n)) (D.universal (k+n+1)) =
        (D.suspensionIso (D.K (k+n)) (k+n : ℕ)).hom (D.universal (k+n)) := by
      exact D.universalSuspension (k+n)
    rw [hfn, hleft, pullback_comp_apply, hδ]
    rw [← hf n]
    exact ConcreteCategory.congr_hom (D.natural (f := f n) (k+n : ℕ)) (D.universal (k+n))
  have hcomp (n : ℕ) : ((g (n+1)).comp (E.obj.structureMap n)).hom.HomotopicRel
      ((T.structureMap n).comp (suspMap (g n))).hom {(suspension (E.obj.stage n)).point} := by
    obtain ⟨H⟩ := hc n
    refine ⟨{
      toContinuousMap := H.toContinuousMap.comp
        (ContinuousMap.fst.prodMk ((suspMap (v n)).hom.comp ContinuousMap.snd))
      map_zero_left := ?_
      map_one_left := ?_
      prop' := ?_ }⟩
    · intro z
      change H (0, suspMap (v n) z) = _
      rw [H.apply_zero]
      refine Quot.inductionOn z (fun p => ?_)
      change f (n+1) (v (n+1) (E.obj.structureMap n
        (suspMk _ p.1 (e n ((e n).symm p.2))))) = _
      rw [(e n).apply_symm_apply]
      rfl
    · intro z
      change H (1, suspMap (v n) z) = _
      rw [H.apply_one]
      exact Quot.inductionOn z (fun _ => rfl)
    · intro t z hz
      have hz' : z = (suspension (E.obj.stage n)).point := hz
      subst z
      change H (t, suspMap (v n) (suspension (E.obj.stage n)).point) = _
      rw [(suspMap (v n)).point_eq, H.eq_fst t (Set.mem_singleton _)]
      exact ((f (n+1)).comp (chartTransition X e he n)).point_eq.trans
        ((g (n+1)).comp (E.obj.structureMap n)).point_eq.symm
  obtain ⟨G, hG⟩ := strictifyStageMaps hCW g hcomp
  let T' : ConvenientSpectrum.{u} := ⟨T, fun n => basedCW_isCGWH (D.K (k+n))⟩
  have hT : IsOmegaSpectrum T'.obj := by
    change IsOmegaSpectrum (nthEMShift D k)
    rw [nthEMShift_eq]
    exact shiftNat_omega D k
  let G' : E ⟶ T' := ⟨G⟩
  intro htriv
  have htriv' : Subsingleton (stableLocalization.obj E ⟶ stableLocalization.obj T') := by
    have ht : T' = convenientShift (k : ℤ) (EM.Specs.spectrum D) :=
      convenient_obj_injective (nthEMShift_eq D k)
    rw [ht]
    exact htriv
  let z := StableExact.Biproducts.constantConvenientMap E T'
  have hhom := (StableModels.cwOmegaMaps E T' hCW hT).2 G' z
  obtain ⟨W⟩ := hhom.mp (htriv'.elim _ _)
  obtain ⟨n, hn⟩ := hne
  have hgz : (g n).hom.HomotopicRel (BasedMap.const (E.obj.stage n) (T.stage n)).hom
      {(E.obj.stage n).point} := (hG n).trans ⟨W.level n⟩
  have hp := ConcreteCategory.congr_hom (pullback_homotopic hgz.homotopic (k+n : ℕ))
    (D.universal (k+n))
  have hp' : pullback F₂ (k+n : ℕ) (g n) (D.universal (k+n)) = 0 :=
    hp.trans (pullback_const D (k+n) (E.obj.stage n) (T.stage n) (D.universal (k+n)))
  apply hn
  have hfg : (g n).comp (u n) = f n :=
    BasedMap.ext (fun x => congrArg (f n) ((e n).symm_apply_apply x))
  calc
    a n = pullback F₂ (k+n : ℕ) ((g n).comp (u n)) (D.universal (k+n)) :=
      (hf n).symm.trans (congrArg (fun b => pullback F₂ (k+n : ℕ) b (D.universal (k+n))) hfg.symm)
    _ = pullback F₂ (k+n : ℕ) (u n) 0 :=
      (pullback_comp_apply _ _ _ _).trans (congrArg _ hp')
    _ = 0 := map_zero _

end StageRepresentability

section DualConnecting

set_option backward.isDefEq.respectTransparency false

open Opposite
open P202Specs.ChainLES (DegreewiseShortExact connecting)
open P202Specs.UniversalCoefficientsCohomology (dualChain evaluation cycleClass)
open P202Specs.CohomologyPairs (dualComplexFunctor)

private abbrev F := ZMod 2
private abbrev Chains := ChainComplex (ModuleCat.{u} F) ℤ

private abbrev dual := dualComplexFunctor F F (ComplexShape.down ℤ)

private def dualSequence (S : ShortComplex Chains.{u}) :
    ShortComplex (CochainComplex (ModuleCat.{u} F) ℤ) :=
  ShortComplex.mk (dual.map S.g.op) (dual.map S.f.op) (by
    rw [← Functor.map_comp, ← op_comp, S.zero, op_zero, Functor.map_zero])

private theorem evaluation_homologyπ
    (C : Chains.{u}) (i : ℤ) (a : (dualChain F F C).cycles i) (x : C.cycles i) :
    evaluation F F C i ((dualChain F F C).homologyπ i a) (C.homologyπ i x) =
      (show C.X i →ₗ[F] F from (dualChain F F C).iCycles i a) (C.iCycles i x) := by
  let K := dualChain F F C
  let a' : P103.Specs.Ch10.Complexes.cycles K i := ⟨K.iCycles i a, by
    change K.d i ((ComplexShape.up ℤ).next i) (K.iCycles i a) = 0
    exact ConcreteCategory.congr_hom (K.iCycles_d i _) a⟩
  let x' : P103.Specs.Ch10.Complexes.cycles C i := ⟨C.iCycles i x, by
    change C.d i ((ComplexShape.down ℤ).next i) (C.iCycles i x) = 0
    exact ConcreteCategory.congr_hom (C.iCycles_d i _) x⟩
  have hclass (shape : ComplexShape ℤ) (D : HomologicalComplex (ModuleCat.{u} F) shape)
      (z : D.cycles i) :
      cycleClass F D i ⟨D.iCycles i z, ConcreteCategory.congr_hom (D.iCycles_d i _) z⟩ =
        D.homologyπ i z := by
    rw [P202.UniversalCoefficientsCohomology.cycleClass_eq]
    congr 1
    apply (ModuleCat.mono_iff_injective (D.iCycles i)).mp inferInstance
    exact ConcreteCategory.congr_hom (D.sc i).moduleCatCyclesIso_inv_iCycles _
  rw [← hclass _ K a, ← hclass _ C x]
  exact P202.UniversalCoefficientsCohomology.evaluation_formula F F C i a' x'

/-- The covariant and contravariant connecting maps are adjoint under
evaluation. Both signs are those of the differential of a lift. -/
theorem evaluation_connecting (S : ShortComplex Chains.{u}) (d : ℤ)
    (hs : DegreewiseShortExact S) (ht : DegreewiseShortExact (dualSequence S))
    (a : (dualChain F F S.X₁).homology d) (z : S.X₃.homology (d+1)) :
    evaluation F F S.X₃ (d+1) (connecting ht d (d+1) (by simp) a) z =
      evaluation F F S.X₁ d a (connecting hs (d+1) d (by simp) z) := by
  let T := dualSequence S
  obtain ⟨ac, rfl⟩ := (ModuleCat.epi_iff_surjective _).mp
    (inferInstance : Epi (T.X₃.homologyπ d)) a
  obtain ⟨zc, rfl⟩ := (ModuleCat.epi_iff_surjective _).mp
    (inferInstance : Epi (S.X₃.homologyπ (d+1))) z
  let aa := T.X₃.iCycles d ac
  let zz := S.X₃.iCycles (d+1) zc
  obtain ⟨al, hal⟩ := ((ht d).surjective_g) aa
  obtain ⟨zl, hzl⟩ := ((hs (d+1)).surjective_g) zz
  change T.g.f d al = aa at hal
  change S.g.f (d+1) zl = zz at hzl
  have haz : T.X₃.d d (d+1) aa = 0 := ConcreteCategory.congr_hom (T.X₃.iCycles_d d (d+1)) ac
  have hzz : S.X₃.d (d+1) d zz = 0 := ConcreteCategory.congr_hom (S.X₃.iCycles_d (d+1) d) zc
  have ha' : T.g.f (d+1) (T.X₂.d d (d+1) al) = 0 := by
    rw [← ModuleCat.comp_apply, ← T.g.comm, ModuleCat.comp_apply, hal, haz]
  have hz' : S.g.f d (S.X₂.d (d+1) d zl) = 0 := by
    rw [← ModuleCat.comp_apply, ← S.g.comm, ModuleCat.comp_apply, hzl, hzz]
  obtain ⟨ab, hab⟩ := (ShortComplex.moduleCat_exact_iff _).mp (ht (d+1)).exact _ ha'
  obtain ⟨zb, hzb⟩ := (ShortComplex.moduleCat_exact_iff _).mp (hs d).exact _ hz'
  change T.f.f (d+1) ab = T.X₂.d d (d+1) al at hab
  change S.f.f d zb = S.X₂.d (d+1) d zl at hzb
  let ht' := HomologicalComplex.shortExact_of_degreewise_shortExact T ht
  let hs' := HomologicalComplex.shortExact_of_degreewise_shortExact S hs
  let ab' := T.X₁.cyclesMk ab _ rfl (ht'.d_eq_zero_of_f_eq_d_apply d (d+1) al ab hab _)
  let zb' := S.X₁.cyclesMk zb _ rfl (hs'.d_eq_zero_of_f_eq_d_apply (d+1) d zl zb hzb _)
  have hδa : connecting ht d (d+1) (by simp) (T.X₃.homologyπ d ac) =
      T.X₁.homologyπ (d+1) ab' := by
    have h := ht'.δ_apply d (d+1) (by simp) aa haz al hal ab hab _ rfl
    have haa : T.X₃.cyclesMk aa (d+1) (by simp) haz = ac := by
      apply (ModuleCat.mono_iff_injective (T.X₃.iCycles d)).mp inferInstance
      exact T.X₃.i_cyclesMk _ _ _ _
    rwa [haa] at h
  have hδz : connecting hs (d+1) d (by simp) (S.X₃.homologyπ (d+1) zc) =
      S.X₁.homologyπ d zb' := by
    have h := hs'.δ_apply (d+1) d (by simp) zz hzz zl hzl zb hzb _ rfl
    have hzzc : S.X₃.cyclesMk zz d (by simp) hzz = zc := by
      apply (ModuleCat.mono_iff_injective (S.X₃.iCycles (d+1))).mp inferInstance
      exact S.X₃.i_cyclesMk _ _ _ _
    rwa [hzzc] at h
  change evaluation F F S.X₃ (d+1) (connecting ht d (d+1) (by simp)
    (T.X₃.homologyπ d ac)) (S.X₃.homologyπ (d+1) zc) = _
  rw [hδa, hδz]
  change evaluation F F S.X₃ (d+1) ((dualChain F F S.X₃).homologyπ (d+1) ab')
    (S.X₃.homologyπ (d+1) zc) =
    evaluation F F S.X₁ d ((dualChain F F S.X₁).homologyπ d ac) (S.X₁.homologyπ d zb')
  rw [evaluation_homologyπ S.X₃ (d+1) ab' zc, evaluation_homologyπ S.X₁ d ac zb']
  have habc : T.X₁.iCycles (d+1) ab' = ab := T.X₁.i_cyclesMk _ _ _ _
  have hzbc : S.X₁.iCycles d zb' = zb := S.X₁.i_cyclesMk _ _ _ _
  change (show S.X₃.X (d+1) →ₗ[F] F from T.X₁.iCycles (d+1) ab') zz =
    (show S.X₁.X d →ₗ[F] F from aa) (S.X₁.iCycles d zb')
  rw [habc, hzbc]
  change (show S.X₃.X (d+1) →ₗ[F] F from ab) zz = (show S.X₁.X d →ₗ[F] F from aa) zb
  calc
    (show S.X₃.X (d+1) →ₗ[F] F from ab) zz =
        (show S.X₂.X (d+1) →ₗ[F] F from T.f.f (d+1) ab) zl := by rw [← hzl]; rfl
    _ = (show S.X₂.X (d+1) →ₗ[F] F from T.X₂.d d (d+1) al) zl := congrArg (fun x : T.X₂.X (d+1) => (show S.X₂.X (d+1) →ₗ[F] F from x) zl) hab
    _ = (show S.X₂.X d →ₗ[F] F from al) (S.X₂.d (d+1) d zl) := rfl
    _ = (show S.X₂.X d →ₗ[F] F from al) (S.f.f d zb) := congrArg (show S.X₂.X d →ₗ[F] F from al) hzb.symm
    _ = (show S.X₁.X d →ₗ[F] F from aa) zb := by rw [← hal]; rfl

end DualConnecting

section StageEvaluation

open JointGeometry.Homology.Specs (reducedHC reducedH reducedChains reducedHomologyFunctor)
open JointGeometry.StableChains (reducedHomologyDiagram)
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.SpaceCofibers.Specs (pullback)
open P202Specs.UniversalCoefficientsCohomology (evaluation)

def stageEvaluation (E : Spectrum.{u}) (X : ℕ → BasedCW.{u})
    (e : ∀ n, (X n).toBasedSpace ≃ₜ E.stage n) (k n : ℕ) :
    reducedHC F₂ (X n).space (k+n : ℕ) ≃
      ((reducedHomologyDiagram F₂ E (k : ℤ)).obj n ⟶ ModuleCat.of F₂ (ULift.{u} F₂)) := by
  let d : ℤ := (k : ℤ) + n
  let C := (reducedChains F₂).obj (X n).space
  let A := reducedHC F₂ (X n).space d
  change A ≃ _
  let i := (reducedHomologyFunctor F₂ d).mapIso (TopCat.isoOfHomeo (e n))
  let r := Equiv.ofBijective _ (P202.UniversalCoefficients.evaluation_bijective F₂ C d)
  let l : (C.homology d →ₗ[F₂] F₂) ≃ₗ[F₂]
      (((reducedHomologyDiagram F₂ E (k : ℤ)).obj n) →ₗ[F₂] ULift.{u} F₂) :=
    LinearEquiv.arrowCongr i.toLinearEquiv (ULift.moduleEquiv (R := F₂) (M := F₂)).symm
  exact r.trans (l.toEquiv.trans (ModuleCat.homEquiv
      (M := (reducedHomologyDiagram F₂ E (k : ℤ)).obj n)
      (N := ModuleCat.of F₂ (ULift.{u} F₂))).symm)

private theorem stageEvaluation_zero (E : Spectrum.{u}) (X : ℕ → BasedCW.{u})
    (e : ∀ n, (X n).toBasedSpace ≃ₜ E.stage n) (k n : ℕ) :
    stageEvaluation E X e k n 0 = 0 := by
  apply ModuleCat.hom_ext
  let d : ℤ := (k : ℤ) + n
  let C := (reducedChains F₂).obj (X n).space
  let i := (reducedHomologyFunctor F₂ d).mapIso (TopCat.isoOfHomeo (e n))
  change LinearEquiv.arrowCongr i.toLinearEquiv
    (ULift.moduleEquiv (R := F₂) (M := F₂)).symm
    (P202Specs.UniversalCoefficients.evaluation F₂ F₂ C d 0) = 0
  rw [map_zero]
  exact map_zero (i.toLinearEquiv.arrowCongr (ULift.moduleEquiv (R := F₂) (M := F₂)).symm)

def stageCohomologyTransition (D : EM.Specs.Family.{u})
    {E : Spectrum.{u}} (X : ℕ → BasedCW.{u}) (e : ∀ n, (X n).toBasedSpace ≃ₜ E.stage n)
    (he : ∀ n, e n (X n).point = (E.stage n).point) (k n : ℕ)
    (b : reducedHC F₂ (X (n+1)).space (k+(n+1) : ℕ)) :
    reducedHC F₂ (X n).space (k+n : ℕ) :=
  let h : ((k+(n+1) : ℕ) : ℤ) = (k+n : ℕ) + 1 := by omega
  (D.suspensionIso (X n) (k+n : ℕ)).inv
    (pullback F₂ ((k+n : ℕ) + 1) (chartTransition X e he n) (h ▸ b))

/-- Stage evaluation intertwines the normalized cohomology transition with
precomposition by the actual stabilized singular homology transition. -/
def StageEvaluationCompatible : Prop :=
  ∀ (D : EM.Specs.Family.{u}) (E : Spectrum.{u})
    (X : ℕ → BasedCW.{u}) (e : ∀ n, (X n).toBasedSpace ≃ₜ E.stage n)
    (he : ∀ n, e n (X n).point = (E.stage n).point) (k n : ℕ)
    (b : reducedHC F₂ (X (n+1)).space (k+(n+1) : ℕ)),
    let F := reducedHomologyDiagram F₂ E k
    stageEvaluation E X e k n (stageCohomologyTransition D X e he k n b) =
      F.map (homOfLE (Nat.le_succ n)) ≫ stageEvaluation E X e k (n+1) b

/-- Under homology–cohomology adjointness for the stage maps, a nonzero
functional on the stabilized singular homology represents a nonzero map
to the mod-two Eilenberg–Mac Lane spectrum. -/
theorem singularDetection_of_stageCompatibility
    (adjointStage : StageEvaluationCompatible.{u})
    (D : EM.Specs.Family.{u}) (E : ConvenientSpectrum.{u})
    (hCW : HasCWStructure E.obj) (k : ℤ) (hk : 0 ≤ k)
    (hzero : Subsingleton (Cohomology E (EM.Specs.spectrum D) k)) :
    Subsingleton (modTwoHomology E.obj k) := by
  classical
  obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  by_contra h
  have hCW0 := hCW
  obtain ⟨X, e, he, _⟩ := hCW0
  obtain ⟨l, hl, n, hn⟩ := exists_compatibleStageFunctionals E.obj p h
  let f (n : ℕ) := stageEvaluation E.obj X e p n
  let a (n : ℕ) := (f n).symm (l n)
  have hf (n : ℕ) : f n (a n) = l n := (f n).apply_symm_apply _
  have comp (n : ℕ) : stageCohomologyTransition D X e he p n (a (n+1)) = a n := by
    apply (f n).injective
    have ha := adjointStage D E.obj X e he p n (a (n+1))
    change f n _ = _ ≫ f (n+1) _ at ha
    rw [ha, hf, hf, hl]
  have hcomp (n : ℕ) : pullback F₂ ((p+n : ℕ) + 1) (chartTransition X e he n) (a (n+1)) =
      (D.suspensionIso (X n) (p+n : ℕ)).hom (a n) := by
    have hn := congrArg (fun x => (D.suspensionIso (X n) (p+n : ℕ)).hom x) (comp n)
    let s := D.suspensionIso (X n) (p+n : ℕ)
    change s.hom (s.inv _) = s.hom (a n) at hn
    rw [← ModuleCat.comp_apply, s.inv_hom_id] at hn
    exact hn
  have hne : a n ≠ 0 := fun ez => hn <| by rw [← hf, ez, stageEvaluation_zero]
  exact represented_nontrivial_of_compatibleStages D E hCW X e he p a hcomp ⟨n, hne⟩ hzero

/-- The singular-chain route to the original test, with the stage evaluation
comparison isolated as its remaining geometric input. -/
theorem cofiberTest_of_stageCompatibility
    (hur : StableHurewicz.Specs.Expected.stableHurewicz.{u})
    (adjointStage : StageEvaluationCompatible.{u}) :
    Specs.Expected.cofiberTest.{u} :=
  cofiberTest_of_singularDetection hur (singularDetection_of_stageCompatibility adjointStage)

end StageEvaluation

section SuspensionEvaluation

set_option backward.isDefEq.respectTransparency false

open Opposite
open JointGeometry.Homology.Specs (Pair reducedH reducedHC reducedChains reducedCohomologyFunctor)
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.SpaceCofibers.Specs (reducedPairSequence)
open JointGeometry.SpaceCofibers.Specs.ConeGeometry (conePair coneBase toSuspension)
open JointGeometry.SpaceCofibers.Specs.Foundations (reducedPairProjection reducedPairCohomologyMap)
open JointGeometry.SpaceCofibers.ConeGeometry (coneBaseHomeomorph coneBaseHomeomorph_apply
  coneQuotientHomeomorph_apply)
open JointGeometry.CellularSpectrum.Suspension.Specs (chain classOf Realizes prism)
open P202Specs.RelativeSingularChains (sequence projection relativeMap projection_map)
open P202Specs.ChainLES (connecting)
open P202Specs.UniversalCoefficientsCohomology (evaluation)
open P202Specs.CohomologyPairs (dualComplexFunctor)
open private conePairExact conePairSequence coneCylinder coneBaseConstant coneBaseConstant_homology
  cone_prism_lift quotient_prism_lift class_map cycle cycle_inclusion d_map
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellularSpectrum_Suspension
open private pairExact baseComparison from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_ConnectingComparison

private theorem eval_dual_map {C K : ChainComplex (ModuleCat.{u} F₂) ℤ}
    (f : C ⟶ K) (d : ℤ) (v : (dualComplexFunctor F₂ F₂ (.down ℤ)).obj (op K) |>.homology d)
    (z : C.homology d) :
    evaluation F₂ F₂ C d (homologyMap ((dualComplexFunctor F₂ F₂ (.down ℤ)).map f.op) d v) z =
      evaluation F₂ F₂ K d v (homologyMap f d z) := by
  have h := P202.UniversalCoefficientsCohomology.evaluation_natural F₂ F₂ F₂ f LinearMap.id d v z
  rwa [P202.UniversalCoefficientsCohomology.dualMap_id, LinearMap.id_apply] at h

/-- The suspension chosen in the representing family is adjoint to the
positive prism on reduced singular homology. -/
theorem evaluation_suspension (D : EM.Specs.Family.{u}) (X : BasedCW.{u}) (d : ℤ)
    (s : reducedH F₂ X.space d ⟶ reducedH F₂ (suspension X.toBasedSpace).space (d+1))
    (hs : Realizes F₂ s) (a : reducedHC F₂ X.space d) (z : reducedH F₂ X.space d) :
    evaluation F₂ F₂ (chain F₂ (suspension X.toBasedSpace)) (d+1)
      ((D.suspensionIso X d).hom a) (s z) =
      evaluation F₂ F₂ (chain F₂ X.toBasedSpace) d a z := by
  let A := X.toBasedSpace
  let Y := suspension A
  let P := conePair A
  let Q : Pair.{u} := ⟨Y.space, {Y.point}⟩
  let I := conePairSequence F₂ A
  let F := reducedChains F₂
  letI : T2Space A := X.hausdorff
  let b₀ : A.space ≅ P.sub := TopCat.isoOfHomeo (coneBaseHomeomorph A)
  obtain ⟨f, b, hf, hb, h⟩ := D.normalized X d
  obtain ⟨q, hq, hδ⟩ := h (pairExact F₂ P)
  have hb₀ : b = b₀.hom := by
    apply TopCat.ext
    intro x
    exact Subtype.ext ((hb x).trans (coneBaseHomeomorph_apply A x).symm)
  let B := baseComparison F₂ A d
  let a' := B.inv a
  have hbase : (reducedCohomologyFunctor F₂ d).map b.op a' = a := by
    rw [hb₀]
    change B.hom (B.inv a) = a
    exact ConcreteCategory.congr_hom B.inv_hom_id a
  let aS := (D.suspensionIso X d).hom a
  have hδa : connecting (pairExact F₂ P) d (d+1) (by simp) a' =
      reducedPairCohomologyMap F₂ f (d+1) (q.hom aS) := by
    have hh := ConcreteCategory.congr_hom hδ a'
    simp only [ModuleCat.comp_apply, hbase] at hh
    exact hh.symm
  obtain ⟨zc, rfl⟩ := (ModuleCat.epi_iff_surjective _).mp
    (inferInstance : Epi ((chain F₂ A).homologyπ d)) z
  let x := (chain F₂ A).iCycles d zc
  have hx : (chain F₂ A).d d (d-1) x = 0 :=
    ConcreteCategory.congr_hom ((chain F₂ A).iCycles_d d (d-1)) zc
  have hcl : classOf F₂ d x hx = (chain F₂ A).homologyπ d zc := by
    unfold classOf
    apply congrArg ((chain F₂ A).homologyπ d)
    apply (ModuleCat.mono_iff_injective ((chain F₂ A).iCycles d)).mp inferInstance
    exact (chain F₂ A).i_cyclesMk _ _ _ _
  obtain ⟨hy, hsy⟩ := hs x hx
  let c := (P202.PrismHomotopy.reducedPrism F₂ F₂ (coneCylinder A)).hom d (d+1) x
  let w := (F.map b₀.hom).f d x - (F.map (coneBaseConstant A)).f d x
  have hw : I.f.f d w = I.X₂.d (d+1) d c := cone_prism_lift F₂ A d x hx
  have hwc : I.X₁.d d (d-1) w = 0 := by
    change (F.obj P.sub).d d (d-1) w = 0
    have hb' := d_map F₂ (F.map b₀.hom) x hx
    have hc' := d_map F₂ (F.map (coneBaseConstant A)) x hx
    change (F.obj P.sub).d d (d-1) ((F.map (coneBaseConstant A)).f d x) = 0 at hc'
    rw [show w = _ from rfl, map_sub, hb', hc', sub_zero]
  have hc : I.X₃.d (d+1) d (I.g.f (d+1) c) = 0 := by
    rw [← ModuleCat.comp_apply, I.g.comm, ModuleCat.comp_apply, ← hw,
      ← ModuleCat.comp_apply]
    have hh := congrArg (fun g => HomologicalComplex.Hom.f g d) I.zero
    change I.f.f d ≫ I.g.f d = 0 at hh
    rw [hh]
    rfl
  let z' := I.X₃.homologyπ (d+1) (cycle F₂ (by omega) _ hc)
  have hδz : connecting (conePairExact F₂ A) (d+1) d (by simp) z' =
      homologyMap (F.map b) d (classOf F₂ d x hx) := by
    rw [hb₀]
    have h := P202.ChainLES.lift_formula I (conePairExact F₂ A) (d+1) d (by simp)
      _ hc c rfl w hw (by
        rw [show (ComplexShape.down ℤ).next d = d-1 by simp]
        exact hwc)
    refine h.trans ?_
    change I.X₁.homologyπ d (cycle F₂ rfl w hwc) = _
    let z₁ := cycle F₂ rfl ((F.map b₀.hom).f d x) (d_map F₂ (F.map b₀.hom) x hx)
    let z₀ := cycle F₂ rfl ((F.map (coneBaseConstant A)).f d x)
      (d_map F₂ (F.map (coneBaseConstant A)) x hx)
    have hsub : cycle F₂ rfl w hwc = z₁ - z₀ := by
      apply (ModuleCat.mono_iff_injective (I.X₁.iCycles d)).mp inferInstance
      rw [map_sub, cycle_inclusion]
      exact congrArg₂ Sub.sub (cycle_inclusion F₂ rfl _ _).symm (cycle_inclusion F₂ rfl _ _).symm
    have hh := class_map F₂ (F.map (coneBaseConstant A)) rfl x hx
      (d_map F₂ (F.map (coneBaseConstant A)) x hx)
    rw [coneBaseConstant_homology] at hh
    have h0 : I.X₁.homologyπ d z₀ = 0 := hh.symm
    rw [hsub, map_sub, h0, sub_zero]
    exact (class_map F₂ (F.map b₀.hom) rfl x hx (d_map F₂ (F.map b₀.hom) x hx)).symm
  have hpair : homologyMap (relativeMap F f) (d+1) z' =
      homologyMap (projection F Q) (d+1) (s (classOf F₂ d x hx)) := by
    have hfm : f.map = P202Specs.GoodPairQuotient.quotientProjection P ≫
        (TopCat.isoOfHomeo (JointGeometry.SpaceCofibers.ConeGeometry.coneQuotientHomeomorph A)).hom := by
      apply TopCat.ext
      intro y
      exact hf y
    have hpr := ConcreteCategory.congr_hom (quotient_prism_lift F₂ A d) x
    rw [← hfm] at hpr
    rw [hsy]
    let c₁ := cycle F₂ (by omega : d+1-1=d) _ (d_map F₂ (relativeMap F f) _ hc)
    let c₂ := cycle F₂ (by omega : d+1-1=d) _ (d_map F₂ (projection F Q) _ hy)
    have hh₁ : homologyMap (relativeMap F f) (d+1) z' =
        (P202Specs.RelativeSingularChains.relativeComplex F Q).homologyπ (d+1) c₁ :=
      class_map F₂ (relativeMap F f) (by omega) _ hc _
    have hh₂ : homologyMap (projection F Q) (d+1)
      ((chain F₂ (suspension A)).homologyπ (d+1) ((chain F₂ (suspension A)).cyclesMk _ d (by simp) hy)) =
        (P202Specs.RelativeSingularChains.relativeComplex F Q).homologyπ (d+1) c₂ :=
      class_map F₂ (projection F Q) (by omega) _ hy _
    rw [hh₁, hh₂]
    congr 1
    apply (ModuleCat.mono_iff_injective ((P202Specs.RelativeSingularChains.relativeComplex F Q).iCycles (d+1))).mp
      inferInstance
    rw [cycle_inclusion, cycle_inclusion, ← hpr]
    exact ConcreteCategory.congr_hom (congrArg (fun g => HomologicalComplex.Hom.f g (d+1))
      (projection_map F f)) c
  have hcomm := evaluation_connecting I d (conePairExact F₂ A) (pairExact F₂ P) a' z'
  change evaluation F₂ F₂ I.X₃ (d+1) (connecting (pairExact F₂ P) d (d+1) (by simp) a') z' =
    evaluation F₂ F₂ I.X₁ d a' (connecting (conePairExact F₂ A) (d+1) d (by simp) z') at hcomm
  rw [hδa, hδz] at hcomm
  have hrel := eval_dual_map (relativeMap F f) (d+1) (q.hom aS) z'
  rw [hpair] at hrel
  have hr := eval_dual_map (F.map b) d a' (classOf F₂ d x hx)
  change evaluation F₂ F₂ (chain F₂ A) d
    ((reducedCohomologyFunctor F₂ d).map b.op a') _ = _ at hr
  rw [hbase] at hr
  have hqp : reducedPairProjection F₂ Q (d+1) (q.hom aS) = aS := by
    rw [hq, ← ModuleCat.comp_apply, q.hom_inv_id]
    rfl
  have hl := (eval_dual_map (projection F Q) (d+1) (q.hom aS)
    (s (classOf F₂ d x hx))).symm
  change _ = evaluation F₂ F₂ (chain F₂ Y) (d+1)
    (reducedPairProjection F₂ Q (d+1) (q.hom aS)) (s (classOf F₂ d x hx)) at hl
  rw [hqp] at hl
  rw [← hcl]
  exact hl.symm.trans (hrel.symm.trans (hcomm.trans hr.symm))

end SuspensionEvaluation

section StageTransport

set_option backward.isDefEq.respectTransparency false

open JointGeometry.Homology.Specs (reducedH reducedChains)
open JointGeometry.CellularSpectrum.Suspension.Specs (homologyMapOf prism Realizes classOf basedArrow chain)
open JointGeometry.CellularSpectrum.Suspension (prismPostcomposition)
open JointGeometry.EMSpaces.Specs (F₂)
open private prism_precomposition class_map d_map cycle_inclusion cycle
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellularSpectrum_Suspension

private theorem realizes_conjugate {A B : BasedSpace.{u}} (g : BasedMap A B)
    (v : BasedMap B A) (hgv : g.comp v = BasedMap.id B) (d : ℤ)
    (s : reducedH F₂ A.space d ⟶ reducedH F₂ (suspension A).space (d+1))
    (hs : Realizes F₂ s) :
    Realizes F₂ (homologyMapOf F₂ v d ≫ s ≫ homologyMapOf F₂ (suspMap g) (d+1)) := by
  let C := reducedChains F₂
  let a := C.map (basedArrow v)
  let b := C.map (basedArrow (suspMap g))
  have hgv' : (suspMap g).comp (suspMap v) = BasedMap.id (suspension B) := by
    ext z
    refine Quot.inductionOn z (fun p => ?_)
    exact congrArg (suspMk B p.1) (congrArg (fun k : BasedMap B B => k p.2) hgv)
  have hprism : a.f d ≫ prism F₂ (BasedMap.id (suspension A)) d ≫ b.f (d+1) =
      prism F₂ (BasedMap.id (suspension B)) d := by
    rw [← Category.assoc, prism_precomposition, ← prismPostcomposition, hgv']
  intro z hz
  have ha := d_map F₂ a z hz
  obtain ⟨hb, hbs⟩ := hs (a.f d z) ha
  have hc := d_map F₂ b _ hb
  have hw := ConcreteCategory.congr_hom hprism z
  simp only [ModuleCat.comp_apply] at hw
  have hwc : (chain F₂ (suspension B)).d (d+1) d
      (prism F₂ (BasedMap.id (suspension B)) d z) = 0 := hw ▸ hc
  refine ⟨hwc, ?_⟩
  change homologyMap b (d+1) (s (homologyMap a d (classOf F₂ d z hz))) = _
  have heq : homologyMap a d (classOf F₂ d z hz) = classOf F₂ d (a.f d z) ha :=
    class_map F₂ a rfl z hz ha
  rw [heq, hbs]
  have heq' : homologyMap b (d+1) ((chain F₂ (suspension A)).homologyπ (d+1)
      ((chain F₂ (suspension A)).cyclesMk _ d (by simp) hb)) =
    (chain F₂ (suspension B)).homologyπ (d+1) (cycle F₂ (by omega) _ hc) :=
    class_map F₂ b (by omega) _ hb hc
  rw [heq']
  congr 1
  apply (ModuleCat.mono_iff_injective ((chain F₂ (suspension B)).iCycles (d+1))).mp inferInstance
  rw [cycle_inclusion]
  exact hw.trans (((chain F₂ (suspension B)).i_cyclesMk _ _ _ _).symm)

end StageTransport

section CloseStageCompatibility

set_option backward.isDefEq.respectTransparency false

open JointGeometry.Homology.Specs (reducedH reducedHC reducedHomologyFunctor reducedChains)
open JointGeometry.CellularSpectrum.Suspension.Specs (homologyMapOf prism Realizes basedArrow chain)
open JointGeometry.CellularSpectrum.Suspension (cwSuspensionIso stageComparison)
open JointGeometry.StableChains (reducedHomologyDiagram stageHomologyIso)
open JointGeometry.StableChains.Specs (stageTransition)
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.SpaceCofibers.Specs (pullback)
open P202Specs.UniversalCoefficientsCohomology (evaluation)
open P202Specs.UniversalCoefficientsCohomology (evaluation)
open private stageHomologyIso_transition from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellularSpectrum_SphereWedges

private theorem chartedHomologyTransition {E : Spectrum.{u}} (X : ℕ → BasedCW.{u})
    (e : ∀ n, (X n).toBasedSpace ≃ₜ E.stage n)
    (he : ∀ n, e n (X n).point = (E.stage n).point) (k n : ℕ)
    (s : reducedH F₂ (X n).space ((k:ℤ)+n) ⟶
      reducedH F₂ (suspension (X n).toBasedSpace).space ((k:ℤ)+n+1))
    (hs : Realizes F₂ s) :
    let F := reducedHomologyDiagram F₂ E (k : ℤ)
    let i := (reducedHomologyFunctor F₂ ((k:ℤ)+n)).mapIso (TopCat.isoOfHomeo (e n))
    let j := (reducedHomologyFunctor F₂ ((k:ℤ)+(n+1 : ℕ))).mapIso (TopCat.isoOfHomeo (e (n+1)))
    F.map (homOfLE (Nat.le_succ n)) ≫ j.inv =
      i.inv ≫ s ≫ homologyMapOf F₂ (chartTransition X e he n) ((k:ℤ)+n+1) := by
  let d : ℤ := (k : ℤ) + n
  let H := reducedHomologyFunctor F₂ (d+1)
  let g := chartMap (e n) (he n)
  let v := chartMap (e n).symm ((e n).symm_apply_eq.mpr (he n).symm)
  let w := chartMap (e (n+1)).symm ((e (n+1)).symm_apply_eq.mpr (he (n+1)).symm)
  have hgv : g.comp v = BasedMap.id (E.stage n) :=
    BasedMap.ext ((e n).apply_symm_apply)
  let s' := homologyMapOf F₂ v d ≫ s ≫ homologyMapOf F₂ (suspMap g) (d+1)
  have hs' : Realizes F₂ s' := realizes_conjugate g v hgv d s hs
  have h := stageHomologyIso_transition F₂ stageComparison E n k s' hs'
  change homologyMap (stageTransition F₂ E n) k ≫ (stageHomologyIso F₂ E (n+1) k).hom ≫ 𝟙 _ =
    (stageHomologyIso F₂ E n k).hom ≫ s' ≫ homologyMapOf F₂ (E.structureMap n) (d+1) at h
  rw [Category.comp_id] at h
  dsimp only [reducedHomologyDiagram]
  rw [Functor.ofSequence_map_homOfLE_succ]
  rw (config := {transparency := .default}) [h]
  change ((stageHomologyIso F₂ E n k).inv ≫ (stageHomologyIso F₂ E n k).hom ≫
      s' ≫ homologyMapOf F₂ (E.structureMap n) (d+1)) ≫ H.map (basedArrow w) = _
  rw [Iso.inv_hom_id_assoc]
  change (s' ≫ H.map (basedArrow (E.structureMap n))) ≫ H.map (basedArrow w) =
    homologyMapOf F₂ v d ≫ s ≫ H.map (basedArrow (chartTransition X e he n))
  have hbst : basedArrow (chartTransition X e he n) =
      basedArrow (suspMap g) ≫ basedArrow (E.structureMap n) ≫ basedArrow w := rfl
  rw [hbst, H.map_comp, H.map_comp]
  simp only [s', homologyMapOf, Category.assoc]
  rfl

private theorem evaluation_pullback {A B : BasedSpace.{u}} (f : BasedMap A B) (d : ℤ)
    (a : reducedHC F₂ B.space d) (z : reducedH F₂ A.space d) :
    evaluation F₂ F₂ (chain F₂ A) d (pullback F₂ d f a) z =
      evaluation F₂ F₂ (chain F₂ B) d a (homologyMapOf F₂ f d z) :=
  eval_dual_map (C := chain F₂ A) (K := chain F₂ B)
    ((reducedChains F₂).map (basedArrow f)) d a z

private theorem stageEvaluation_down (E : Spectrum.{u}) (X : ℕ → BasedCW.{u})
    (e : ∀ n, (X n).toBasedSpace ≃ₜ E.stage n) (k n : ℕ)
    (a : reducedHC F₂ (X n).space (k + n : ℕ))
    (z : (reducedHomologyDiagram F₂ E (k : ℤ)).obj n) :
    ((stageEvaluation E X e k n a).hom z).down =
      evaluation F₂ F₂ (chain F₂ (X n).toBasedSpace) ((k : ℤ)+n) a
        (((reducedHomologyFunctor F₂ ((k : ℤ)+n)).mapIso (TopCat.isoOfHomeo (e n))).inv z) := by
  rfl

set_option maxHeartbeats 200000 in
/-- The exact stage-transition compatibility needed by the singular-chain
cofiber proof. -/
theorem stageEvaluationCompatible : StageEvaluationCompatible.{u} := by
  intro D E X e he k n b
  let d : ℤ := (k : ℤ) + n
  obtain ⟨s, hs⟩ := cwSuspensionIso F₂ (X n) d
  let i := (reducedHomologyFunctor F₂ d).mapIso (TopCat.isoOfHomeo (e n))
  let j := (reducedHomologyFunctor F₂ (d+1)).mapIso (TopCat.isoOfHomeo (e (n+1)))
  let T := reducedHomologyDiagram F₂ E (k : ℤ)
  let t := T.map (homOfLE (Nat.le_succ n))
  let g := chartTransition X e he n
  let σ := D.suspensionIso (X n) d
  let a : reducedHC F₂ (X n).space d := stageCohomologyTransition D X e he k n b
  have hb : σ.hom a = pullback F₂ (d+1) g b := by
    change σ.hom (σ.inv _) = _
    rw [← ModuleCat.comp_apply, σ.inv_hom_id]
    rfl
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply ULift.down_injective
  change ((stageEvaluation E X e k n a).hom z).down =
    ((stageEvaluation E X e k (n+1) b).hom (t z)).down
  rw [stageEvaluation_down E X e k n a z, stageEvaluation_down E X e k (n+1) b (t z)]
  let H := chain F₂ (suspension (X n).toBasedSpace)
  let b' : reducedHC F₂ (X (n+1)).space (d+1) := b
  have h := evaluation_pullback
    (A := suspension (X n).toBasedSpace) (B := (X (n+1)).toBasedSpace)
    g (d+1) b' (s.hom (i.inv z))
  have heval : evaluation F₂ F₂ H (d+1) (σ.hom a) (s.hom (i.inv z)) =
      evaluation F₂ F₂ H (d+1) (pullback F₂ (d+1) g b) (s.hom (i.inv z)) :=
    congrArg (fun x => evaluation F₂ F₂ H (d+1) x (s.hom (i.inv z))) hb
  have htransition : homologyMapOf F₂ g (d+1) (s.hom (i.inv z)) = j.inv (t z) :=
    (ConcreteCategory.congr_hom (chartedHomologyTransition X e he k n s.hom hs) z).symm
  exact (evaluation_suspension D (X n) d s.hom hs a (i.inv z)).symm.trans
    (heval.trans (h.trans (congrArg
      (evaluation F₂ F₂ (chain F₂ (X (n+1)).toBasedSpace) (d+1) b) htransition)))

end CloseStageCompatibility

/-- The singular-chain proof of the cofiber test uses first-degree stable
Hurewicz and the proved stage evaluation comparison. -/
theorem cofiberTest_conditional
    (hur : StableHurewicz.Specs.Expected.stableHurewicz.{u}) :
    Specs.Expected.cofiberTest.{u} :=
  cofiberTest_of_stageCompatibility hur stageEvaluationCompatible

end JointGeometry.CofiberTest

universe v8_closure_301a26a18e15b8a2_u0
theorem _root_.«JointGeometry».«CofiberTest».«cofiberTest» : _root_.«JointGeometry».«CofiberTest».«Specs».«Expected».«cofiberTest».{v8_closure_301a26a18e15b8a2_u0} :=
  @_root_.«JointGeometry».«CofiberTest».«cofiberTest_conditional».{v8_closure_301a26a18e15b8a2_u0} (@_root_.«JointGeometry».«StableHurewicz».«stableHurewicz».{v8_closure_301a26a18e15b8a2_u0})
