import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.Bockstein
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Cohomology
import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Batteries.Tactic.OpenPrivate

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open P202Specs.CohomologyPairs P202Specs.SingularChains

namespace Geo0702.Bockstein

open private absolute_ext abMap absoluteCochainMap_natural abHomology_natural
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Cohomology

open Spec
open Cohomology.Spec (asAb homologyAbIso simplexValue inducedCoefficientMap)

universe w

set_option backward.isDefEq.respectTransparency false

def rho₂ : Spec.rho₂_type.{w} := Spec.rho₂
def beta : Spec.beta_type.{w} := Spec.beta

private abbrev AbCochains (R : Type) [CommRing R] (X : TopCat.{w}) :=
  asAb R (Cochains R X)

private def ofValues {R : Type} [CommRing R] (X : TopCat.{w}) (n : ℕ)
    (v : Simplex X n → R) : (Cochains R X).X (n : ℤ) :=
  (ordinaryCochainsEquiv R R X n).symm (Finsupp.llift R R R _ v)

private lemma ofValues_value {R : Type} [CommRing R] (X : TopCat.{w}) (n : ℕ)
    (v : Simplex X n → R) (s : Simplex X n) :
    simplexValue X n (ofValues X n v) s = v s := by
  simp [simplexValue, ofValues]

private lemma zero_value {R : Type} [CommRing R] (X : TopCat.{w}) (n : ℕ)
    (s : Simplex X n) : simplexValue X n (0 : (Cochains R X).X (n : ℤ)) s = 0 := by
  unfold simplexValue
  rw [(ordinaryCochainsEquiv R R X n).map_zero]
  rfl

private lemma moduloTwo_eq_zero (a : ℤ) : moduloTwo a = 0 ↔ (2 : ℤ) ∣ a :=
  ZMod.intCast_zmod_eq_zero_iff_dvd a 2

private lemma negativeAb (R : Type) [CommRing R] (X : TopCat.{w}) (n : ℕ) :
    IsZero ((AbCochains R X).X (.negSucc n)) :=
  Functor.map_isZero (forget₂ _ Ab)
    ((Cohomology.negativeDegrees R).1 X (.negSucc n) (by omega)).1

private lemma zero_of_negative {R : Type} [CommRing R] {X : TopCat.{w}} {n : ℕ}
    (a : (AbCochains R X).X (.negSucc n)) : a = 0 := by
  have h := (negativeAb R X n).eq_of_src (𝟙 _) 0
  exact congrArg (fun f => f a) h

theorem coefficientExactness : Spec.coefficientExactness_type.{w} := by
  intro F G X i
  cases i with
  | ofNat n =>
    change Function.Injective ((F.absolute X).f (n : ℤ)) ∧
      Function.Exact ((F.absolute X).f (n : ℤ)) ((G.absolute X).f (n : ℤ)) ∧
      Function.Surjective ((G.absolute X).f (n : ℤ))
    refine ⟨?_, ?_, ?_⟩
    · intro a b h
      apply absolute_ext (R := ℤ)
      intro s
      have e := congrArg (fun c => simplexValue X n c s) h
      rw [F.absolute_value, F.absolute_value] at e
      exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) e
    · intro b
      constructor
      · intro hb
        have even (s : Simplex X n) : (2 : ℤ) ∣ simplexValue X n b s := by
          apply (moduloTwo_eq_zero _).mp
          rw [← G.absolute_value X n b, hb]
          exact zero_value X n s
        let a := ofValues X n (fun s => (even s).choose)
        refine ⟨a, absolute_ext (R := ℤ) ?_⟩
        intro s
        rw [F.absolute_value, ofValues_value]
        exact (even s).choose_spec.symm
      · rintro ⟨a, rfl⟩
        apply absolute_ext (R := ZMod 2)
        intro s
        rw [G.absolute_value, F.absolute_value]
        have h := (moduloTwo_eq_zero (doubling (simplexValue X n a s))).mpr
          ⟨simplexValue X n a s, rfl⟩
        rw [zero_value]
        exact h
    · intro z
      have surj (s : Simplex X n) :=
        ZMod.intCast_surjective (simplexValue X n z s)
      let a := ofValues X n (fun s => (surj s).choose)
      refine ⟨a, absolute_ext (R := ZMod 2) ?_⟩
      intro s
      rw [G.absolute_value, ofValues_value]
      exact (surj s).choose_spec
  | negSucc n =>
    refine ⟨fun a b _ => (zero_of_negative a).trans (zero_of_negative b).symm, ?_, ?_⟩
    · intro b
      rw [zero_of_negative b]
      exact ⟨fun _ => ⟨0, map_zero _⟩, fun _ => map_zero _⟩
    · intro z
      exact ⟨0, (map_zero _).trans (zero_of_negative z).symm⟩

private abbrev coefficientMap {R S : Type} [CommRing R] [CommRing S]
    (g : R →+ S) (X : TopCat.{w}) := (Cohomology.coefficientMaps g).absolute X

private def coefficientSequence (X : TopCat.{w}) :
    ShortComplex (CochainComplex Ab.{w} ℤ) :=
  ShortComplex.mk (coefficientMap doubling X) (coefficientMap moduloTwo X) (by
    ext n : 1
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro a
    have h := (coefficientExactness (Cohomology.coefficientMaps doubling)
      (Cohomology.coefficientMaps moduloTwo) X n).2.1
    exact (h _).2 ⟨a, rfl⟩)

private theorem sequenceShortExact (X : TopCat.{w}) : (coefficientSequence X).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  have h := coefficientExactness (Cohomology.coefficientMaps doubling)
    (Cohomology.coefficientMaps moduloTwo) X n
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · exact (ShortComplex.ab_exact_iff_function_exact _).mpr h.2.1
  · exact (AddCommGrpCat.mono_iff_injective _).mpr h.1
  · exact (AddCommGrpCat.epi_iff_surjective _).mpr h.2.2

private lemma graphValue_eq {A : Type*} [Zero A] {P : A → Prop} {a : A}
    (ha : P a) (hu : ∀ b, P b → b = a) :
    graphValue P = a := by
  classical
  rw [graphValue, dite_eq_left (show ∃! b, P b from ⟨a, ha, hu⟩)]
  exact hu _ (Exists.choose_spec _)


private abbrev forgetScalars (R : Type) [CommRing R] :=
  forget₂ (ModuleCat.{w} R) Ab.{w}

private def cyclesAbIso (R : Type) [CommRing R] (X : TopCat.{w}) (n : ℤ) :
    (AbCochains R X).cycles n ≅ (forgetScalars R).obj ((Cochains R X).cycles n) :=
  (((Cochains R X).sc n).homologyData.left.map (forgetScalars R)).cyclesIso ≪≫
    ((forgetScalars R).mapIso ((Cochains R X).sc n).homologyData.left.cyclesIso).symm

private lemma cyclesAbIso_i (R : Type) [CommRing R] (X : TopCat.{w}) (n : ℤ) :
    (cyclesAbIso R X n).hom ≫ (forgetScalars R).map ((Cochains R X).iCycles n) =
      (AbCochains R X).iCycles n := by
  let S := (Cochains R X).sc n
  change _ ≫ (forgetScalars R).map S.iCycles = (S.map (forgetScalars R)).iCycles
  rw [cyclesAbIso, Iso.trans_hom, Category.assoc]
  change _ ≫ ((forgetScalars R).map S.homologyData.left.cyclesIso.inv ≫
    (forgetScalars R).map S.iCycles) = _
  rw [← Functor.map_comp, ShortComplex.LeftHomologyData.cyclesIso_inv_comp_iCycles]
  exact (S.homologyData.left.map (forgetScalars R)).cyclesIso_hom_comp_i

private lemma cyclesAbIso_π (R : Type) [CommRing R] (X : TopCat.{w}) (n : ℤ) :
    (AbCochains R X).homologyπ n ≫ (homologyAbIso R (Cochains R X) n).hom =
      (cyclesAbIso R X n).hom ≫ (forgetScalars R).map ((Cochains R X).homologyπ n) := by
  let S := (Cochains R X).sc n
  change (S.map (forgetScalars R)).homologyπ ≫ (S.mapHomologyIso (forgetScalars R)).hom =
    _ ≫ (forgetScalars R).map S.homologyπ
  rw [cyclesAbIso, Iso.trans_hom, Category.assoc]
  change _ = _ ≫ ((forgetScalars R).map S.homologyData.left.cyclesIso.inv ≫
    (forgetScalars R).map S.homologyπ)
  have hπ : S.homologyData.left.cyclesIso.inv ≫ S.homologyπ = S.homologyData.left.π := by
    apply (cancel_epi S.homologyData.left.cyclesIso.hom).mp
    rw [Iso.hom_inv_id_assoc, ← S.homologyData.left.homologyπ_comp_homologyIso_hom]
    have h : S.homologyData.left.homologyIso.hom = 𝟙 S.homology := by
      change S.leftHomologyIso.inv ≫ S.leftHomologyIso.hom = _
      exact S.leftHomologyIso.inv_hom_id
    rw [h, Category.comp_id]
  rw [← Functor.map_comp, hπ]
  exact (S.homologyData.left.map (forgetScalars R)).homologyπ_comp_homologyIso_hom

private lemma cyclesAbIso_i_apply {R : Type} [CommRing R] {X : TopCat.{w}} {n : ℤ}
    (c : (AbCochains R X).cycles n) :
    (Cochains R X).iCycles n ((cyclesAbIso R X n).hom c) = (AbCochains R X).iCycles n c :=
  congrArg (fun f => f c) (cyclesAbIso_i R X n)

private lemma cyclesAbIso_π_apply {R : Type} [CommRing R] {X : TopCat.{w}} {n : ℤ}
    (c : (AbCochains R X).cycles n) :
    (homologyAbIso R (Cochains R X) n).hom ((AbCochains R X).homologyπ n c) =
      (Cochains R X).homologyπ n ((cyclesAbIso R X n).hom c) :=
  congrArg (fun f => f c) (cyclesAbIso_π R X n)

private lemma cyclesAbIso_i_inv {R : Type} [CommRing R] {X : TopCat.{w}} {n : ℤ}
    (c : (Cochains R X).cycles n) :
    (AbCochains R X).iCycles n ((cyclesAbIso R X n).inv c) = (Cochains R X).iCycles n c := by
  rw [← cyclesAbIso_i_apply, Iso.inv_hom_id_apply]

private lemma cyclesAbIso_π_inv {R : Type} [CommRing R] {X : TopCat.{w}} {n : ℤ}
    (c : (Cochains R X).cycles n) :
    (homologyAbIso R (Cochains R X) n).inv ((Cochains R X).homologyπ n c) =
      (AbCochains R X).homologyπ n ((cyclesAbIso R X n).inv c) := by
  rw [← Iso.inv_hom_id_apply (cyclesAbIso R X n) c, ← cyclesAbIso_π_apply,
    Iso.hom_inv_id_apply]
  simp

private lemma class_surjective (R : Type) [CommRing R] (X : TopCat.{w}) (n : ℤ) :
    Function.Surjective ((Cochains R X).homologyπ n) :=
  (ModuleCat.epi_iff_surjective _).mp inferInstance

private lemma reduces_iff (F : Cohomology.Spec.CoefficientMaps.{0,w} moduloTwo)
    {X : TopCat.{w}} {n : ℕ} {b : (Cochains ℤ X).X (n : ℤ)}
    {z : (Cochains (ZMod 2) X).X (n : ℤ)} :
    Reduces n b z ↔ (F.absolute X).f (n : ℤ) b = z := by
  constructor
  · intro h
    apply absolute_ext (R := ZMod 2)
    intro s
    exact (F.absolute_value X n b s).trans (h s).symm
  · intro h s
    rw [← h, F.absolute_value]

private lemma halfCoboundary_iff
    (F : Cohomology.Spec.CoefficientMaps.{0,w} doubling) {X : TopCat.{w}}
    {b : (Cochains ℤ X).X 2} {c : (Cochains ℤ X).cycles 3} :
    IsHalfCoboundary b c ↔
      (F.absolute X).f 3 ((Cochains ℤ X).iCycles 3 c) = (Cochains ℤ X).d 2 3 b := by
  constructor
  · intro h
    apply absolute_ext (R := ℤ) (n := 3)
    intro s
    exact (F.absolute_value X 3 _ s).trans (h s)
  · intro h s
    rw [← F.absolute_value]
    exact congrArg (fun a => simplexValue X 3 a s) h

private theorem reductionGraph_iff (F : Cohomology.Spec.CoefficientMaps.{0,w} moduloTwo)
    (X : TopCat.{w}) (a : H ℤ X 2) (z : H (ZMod 2) X 2) :
    ReductionGraph X a z ↔ z = Cohomology.Spec.absoluteCoefficientMap moduloTwo F X 2 a := by
  let K := AbCochains ℤ X
  let L := AbCochains (ZMod 2) X
  let f := F.absolute X
  have cycles (b : K.cycles 2) :
      L.iCycles 2 (cyclesMap f 2 b) = f.f 2 (K.iCycles 2 b) :=
    congrArg (fun k => k b) (cyclesMap_i f 2)
  have classes (b : K.cycles 2) :
      Cohomology.Spec.absoluteCoefficientMap moduloTwo F X 2
        ((Cochains ℤ X).homologyπ 2 ((cyclesAbIso ℤ X 2).hom b)) =
        (Cochains (ZMod 2) X).homologyπ 2 ((cyclesAbIso (ZMod 2) X 2).hom (cyclesMap f 2 b)) := by
    change (homologyAbIso (ZMod 2) (Cochains (ZMod 2) X) 2).hom
      (homologyMap f 2 ((homologyAbIso ℤ (Cochains ℤ X) 2).inv _)) = _
    rw [← cyclesAbIso_π_apply, Iso.hom_inv_id_apply]
    have h := congrArg (fun k => k b) (homologyπ_naturality f 2)
    change homologyMap f 2 (K.homologyπ 2 b) = L.homologyπ 2 (cyclesMap f 2 b) at h
    rw [h, cyclesAbIso_π_apply]
  constructor
  · rintro ⟨b, c, rfl, rfl, red⟩
    let b' := (cyclesAbIso ℤ X 2).inv b
    have hb : (cyclesAbIso ℤ X 2).hom b' = b := Iso.inv_hom_id_apply _ _
    have hc : (cyclesAbIso (ZMod 2) X 2).hom (cyclesMap f 2 b') = c := by
      apply (ModuleCat.mono_iff_injective ((Cochains (ZMod 2) X).iCycles 2)).mp inferInstance
      rw [cyclesAbIso_i_apply, cycles, cyclesAbIso_i_inv]
      exact (reduces_iff F).mp red
    rw [← hb, classes, hc]
  · rintro rfl
    obtain ⟨b, rfl⟩ := class_surjective ℤ X 2 a
    let b' := (cyclesAbIso ℤ X 2).inv b
    refine ⟨b, (cyclesAbIso (ZMod 2) X 2).hom (cyclesMap f 2 b'), rfl, ?_, ?_⟩
    · simpa only [b', Iso.inv_hom_id_apply] using (classes b').symm
    · apply (reduces_iff F).mpr
      rw [cyclesAbIso_i_apply, cycles, cyclesAbIso_i_inv]
      rfl

theorem reductionGraph : Spec.reductionGraph_type.{w} := by
  intro X a
  let F := Cohomology.coefficientMaps.{0,w} moduloTwo
  let e := reductionGraph_iff F X a
  exact ⟨_, (e _).mpr rfl, fun z hz => (e z).mp hz⟩

theorem reductionMatching : Spec.reductionMatching_type.{w} := by
  intro F X a
  exact graphValue_eq ((reductionGraph_iff F X a _).mpr rfl)
    (fun z hz => (reductionGraph_iff F X a z).mp hz)


private def delta (X : TopCat.{w}) : (AbCochains (ZMod 2) X).homology 2 ⟶
    (AbCochains ℤ X).homology 3 :=
  (sequenceShortExact X).δ 2 3 (by decide)

private def bocksteinMap (X : TopCat.{w}) : H (ZMod 2) X 2 →+ H ℤ X 3 :=
  ((homologyAbIso (ZMod 2) (Cochains (ZMod 2) X) 2).inv ≫ delta X ≫
    (homologyAbIso ℤ (Cochains ℤ X) 3).hom).hom

private lemma delta_on_cycles (X : TopCat.{w})
    (z : (AbCochains (ZMod 2) X).cycles 2) (b : (AbCochains ℤ X).X 2)
    (c : (AbCochains ℤ X).cycles 3)
    (hb : (coefficientMap moduloTwo X).f 2 b = (AbCochains (ZMod 2) X).iCycles 2 z)
    (hc : (coefficientMap doubling X).f 3 ((AbCochains ℤ X).iCycles 3 c) =
      (AbCochains ℤ X).d 2 3 b) :
    delta X ((AbCochains (ZMod 2) X).homologyπ 2 z) = (AbCochains ℤ X).homologyπ 3 c := by
  let K := AbCochains ℤ X
  let L := AbCochains (ZMod 2) X
  have hz : L.d 2 3 (L.iCycles 2 z) = 0 := congrArg (fun k => k z) (L.iCycles_d 2 3)
  have h := (sequenceShortExact X).δ_apply (2 : ℤ) 3 (by decide)
    (L.iCycles 2 z) hz b hb (K.iCycles 3 c) hc 4 ((ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel 3 4 by decide))
  have mk_eq (M : CochainComplex Ab.{w} ℤ) (i j : ℤ) (hj : (ComplexShape.up ℤ).next i = j)
      (a : M.cycles i) (ha : (forget₂ Ab Ab).map (M.d i j) (M.iCycles i a) = 0) :
      M.cyclesMk (M.iCycles i a) j hj ha = a := by
    apply (AddCommGrpCat.mono_iff_injective (M.iCycles i)).mp inferInstance
    exact M.i_cyclesMk _ _ _ _
  change delta X (L.homologyπ 2 (L.cyclesMk (L.iCycles 2 z) 3 _ _)) =
    K.homologyπ 3 (K.cyclesMk (K.iCycles 3 c) 4 _ _) at h
  simpa only [mk_eq] using h

private lemma halfCoboundary_exists (X : TopCat.{w})
    (z : (Cochains (ZMod 2) X).cycles 2) (b : (Cochains ℤ X).X 2)
    (hb : Reduces 2 b ((Cochains (ZMod 2) X).iCycles 2 z)) :
    ∃ c : (Cochains ℤ X).cycles 3, IsHalfCoboundary b c := by
  let K := AbCochains ℤ X
  let L := AbCochains (ZMod 2) X
  let g := coefficientMap moduloTwo X
  obtain ⟨_, hex, _⟩ := coefficientExactness (Cohomology.coefficientMaps doubling)
    (Cohomology.coefficientMaps moduloTwo) X 3
  have hzero : g.f 3 (K.d 2 3 b) = 0 := by
    have h := congrArg (fun k => k b) (g.comm 2 3).symm
    change g.f 3 (K.d 2 3 b) = L.d 2 3 (g.f 2 b) at h
    have hred : g.f 2 b = (Cochains (ZMod 2) X).iCycles 2 z :=
      (reduces_iff (Cohomology.coefficientMaps moduloTwo)).mp hb
    rw [h, hred]
    exact congrArg (fun k => k z) ((Cochains (ZMod 2) X).iCycles_d 2 3)
  obtain ⟨c, hc⟩ := (hex _).mp hzero
  have hw : (Cochains ℤ X).d 3 4 c = 0 :=
    (sequenceShortExact X).d_eq_zero_of_f_eq_d_apply (2 : ℤ) 3 b c hc 4
  let c' := (Cochains ℤ X).cyclesMk c 4 ((ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel 3 4 by decide)) hw
  refine ⟨c', (halfCoboundary_iff (Cohomology.coefficientMaps doubling)).mpr ?_⟩
  have hi : (Cochains ℤ X).iCycles 3 c' = c := (Cochains ℤ X).i_cyclesMk _ _ _ _
  rw [hi]
  exact hc

private lemma bocksteinMap_formula (X : TopCat.{w})
    (z : (Cochains (ZMod 2) X).cycles 2) (b : (Cochains ℤ X).X 2)
    (c : (Cochains ℤ X).cycles 3)
    (hb : Reduces 2 b ((Cochains (ZMod 2) X).iCycles 2 z))
    (hc : IsHalfCoboundary b c) :
    bocksteinMap X ((Cochains (ZMod 2) X).homologyπ 2 z) = (Cochains ℤ X).homologyπ 3 c := by
  let z' := (cyclesAbIso (ZMod 2) X 2).inv z
  let c' := (cyclesAbIso ℤ X 3).inv c
  have h := delta_on_cycles X z' b c'
    (by rw [cyclesAbIso_i_inv]; exact (reduces_iff (Cohomology.coefficientMaps moduloTwo)).mp hb)
    (by rw [cyclesAbIso_i_inv]; exact (halfCoboundary_iff (Cohomology.coefficientMaps doubling)).mp hc)
  change (homologyAbIso ℤ (Cochains ℤ X) 3).hom
    (delta X ((homologyAbIso (ZMod 2) (Cochains (ZMod 2) X) 2).inv _)) = _
  rw [cyclesAbIso_π_inv, h, cyclesAbIso_π_apply, Iso.inv_hom_id_apply]

private theorem bocksteinGraph_iff (X : TopCat.{w}) (w₂ : H (ZMod 2) X 2) (a : H ℤ X 3) :
    BocksteinGraph X w₂ a ↔ a = bocksteinMap X w₂ := by
  constructor
  · rintro ⟨z, b, c, rfl, hb, hc, rfl⟩
    exact (bocksteinMap_formula X z b c hb hc).symm
  · rintro rfl
    obtain ⟨z, rfl⟩ := class_surjective (ZMod 2) X 2 w₂
    obtain ⟨b, hb⟩ := (coefficientExactness (Cohomology.coefficientMaps doubling)
      (Cohomology.coefficientMaps moduloTwo) X 2).2.2 ((Cochains (ZMod 2) X).iCycles 2 z)
    have hred := (reduces_iff (Cohomology.coefficientMaps moduloTwo)).mpr hb
    obtain ⟨c, hc⟩ := halfCoboundary_exists X z b hred
    exact ⟨z, b, c, rfl, hred, hc, (bocksteinMap_formula X z b c hred hc).symm⟩

theorem bocksteinGraph : Spec.bocksteinGraph_type.{w} := by
  intro X w₂
  exact ⟨_, (bocksteinGraph_iff X w₂ _).mpr rfl, fun a ha => (bocksteinGraph_iff X w₂ a).mp ha⟩

private theorem beta_eq (X : TopCat.{w}) (w₂ : H (ZMod 2) X 2) :
    beta X w₂ = bocksteinMap X w₂ :=
  graphValue_eq ((bocksteinGraph_iff X w₂ _).mpr rfl)
    (fun a ha => (bocksteinGraph_iff X w₂ a).mp ha)

theorem formula : Spec.formula_type.{w} := by
  intro X z b hb
  obtain ⟨c, hc⟩ := halfCoboundary_exists X z b hb
  refine ⟨c, ⟨hc, ?_⟩, ?_⟩
  · change beta X _ = _
    rw [beta_eq, bocksteinMap_formula X z b c hb hc]
  · intro c' hc'
    apply (ModuleCat.mono_iff_injective ((Cochains ℤ X).iCycles 3)).mp inferInstance
    apply (coefficientExactness (Cohomology.coefficientMaps doubling)
      (Cohomology.coefficientMaps moduloTwo) X 3).1
    exact ((halfCoboundary_iff (Cohomology.coefficientMaps doubling)).mp hc'.1).trans
      ((halfCoboundary_iff (Cohomology.coefficientMaps doubling)).mp hc).symm


private theorem rho_eq (X : TopCat.{w}) (a : H ℤ X 2) :
    rho₂ X a = Cohomology.changeCoefficients moduloTwo X 2 a :=
  reductionMatching (Cohomology.coefficientMaps moduloTwo) X a

theorem exactness : Spec.exactness_type.{w} := by
  intro X w₂
  change beta X w₂ = 0 ↔ ∃ a, rho₂ X a = w₂
  let e := homologyAbIso ℤ (Cochains ℤ X) 2
  let m := homologyAbIso (ZMod 2) (Cochains (ZMod 2) X) 2
  let e' := homologyAbIso ℤ (Cochains ℤ X) 3
  let g := homologyMap (coefficientMap moduloTwo X) 2
  have h := ((ShortComplex.ab_exact_iff _).mp
    ((sequenceShortExact X).homology_exact₃ 2 3 (by decide)))
  change ∀ y : (AbCochains (ZMod 2) X).homology 2, delta X y = 0 →
    ∃ x : (AbCochains ℤ X).homology 2, g x = y at h
  have rho (x : H ℤ X 2) : rho₂ X x = m.hom (g (e.inv x)) := rho_eq X x
  have bock (y : H (ZMod 2) X 2) : beta X y = e'.hom (delta X (m.inv y)) := beta_eq X y
  constructor
  · intro hy
    have hy' : delta X (m.inv w₂) = 0 := by
      apply (AddCommGrpCat.mono_iff_injective e'.hom).mp inferInstance
      rw [map_zero, ← bock, hy]
    obtain ⟨x, hx⟩ := h _ hy'
    exact ⟨e.hom x, by rw [rho, Iso.hom_inv_id_apply, hx, Iso.inv_hom_id_apply]⟩
  · rintro ⟨x, hx⟩
    rw [rho] at hx
    have comp : delta X (g (e.inv x)) = 0 :=
      congrArg (fun k => k (e.inv x)) ((sequenceShortExact X).comp_δ 2 3 (by decide))
    rw [← hx, bock, Iso.hom_inv_id_apply, comp, map_zero]

private def coefficientSequencePullback {X Y : TopCat.{w}} (f : X ⟶ Y) :
    coefficientSequence Y ⟶ coefficientSequence X :=
  ShortComplex.homMk
    (abMap ((ordinaryCochainFunctor ℤ ℤ).map f.op))
    (abMap ((ordinaryCochainFunctor ℤ ℤ).map f.op))
    (abMap ((ordinaryCochainFunctor (ZMod 2) (ZMod 2)).map f.op))
    (absoluteCochainMap_natural doubling f).symm
    (absoluteCochainMap_natural moduloTwo f).symm

private lemma bockstein_pullback {X Y : TopCat.{w}} (f : X ⟶ Y) (w₂ : H (ZMod 2) Y 2) :
    Cohomology.Spec.pullback ℤ f 3 (bocksteinMap Y w₂) =
      bocksteinMap X (Cohomology.Spec.pullback (ZMod 2) f 2 w₂) := by
  let intPull := (ordinaryCochainFunctor ℤ ℤ).map f.op
  let modPull := (ordinaryCochainFunctor (ZMod 2) (ZMod 2)).map f.op
  let eX := homologyAbIso ℤ (Cochains ℤ X) 3
  let eY := homologyAbIso ℤ (Cochains ℤ Y) 3
  let mX := homologyAbIso (ZMod 2) (Cochains (ZMod 2) X) 2
  let mY := homologyAbIso (ZMod 2) (Cochains (ZMod 2) Y) 2
  have hn := HomologySequence.δ_naturality (coefficientSequencePullback f)
    (sequenceShortExact Y) (sequenceShortExact X) 2 3 (by decide)
  change delta Y ≫ homologyMap (abMap intPull) 3 =
    homologyMap (abMap modPull) 2 ≫ delta X at hn
  have hm : mY.inv ≫ homologyMap (abMap modPull) 2 =
      (forgetScalars (ZMod 2)).map (homologyMap modPull 2) ≫ mX.inv := by
    apply (cancel_mono mX.hom).mp
    rw [Category.assoc]
    rw [show homologyMap (abMap modPull) 2 ≫ mX.hom =
      mY.hom ≫ (forgetScalars (ZMod 2)).map (homologyMap modPull 2) from abHomology_natural _ _]
    simp
  have hi : homologyMap (abMap intPull) 3 ≫ eX.hom =
      eY.hom ≫ (forgetScalars ℤ).map (homologyMap intPull 3) := abHomology_natural _ _
  have h : mY.inv ≫ delta Y ≫ eY.hom ≫ (forgetScalars ℤ).map (homologyMap intPull 3) =
      (forgetScalars (ZMod 2)).map (homologyMap modPull 2) ≫ mX.inv ≫ delta X ≫ eX.hom := by
    rw [← hi, ← Category.assoc (delta Y), hn]
    simp only [← Category.assoc, hm]
  exact congrArg (fun k => k w₂) h

theorem naturality : Spec.naturality_type.{w} := by
  intro X Y f
  constructor
  · intro a
    change Cohomology.pullback (ZMod 2) f 2 (rho₂ Y a) =
      rho₂ X (Cohomology.pullback ℤ f 2 a)
    rw [rho_eq, rho_eq]
    exact Cohomology.changeCoefficients_pullback moduloTwo f 2 a
  · intro w₂
    change Cohomology.Spec.pullback ℤ f 3 (beta Y w₂) =
      beta X (Cohomology.Spec.pullback (ZMod 2) f 2 w₂)
    simp only [beta_eq, bockstein_pullback]

theorem additivity : Spec.additivity_type.{w} := by
  intro X
  change (rho₂ X 0 = 0 ∧ ∀ a b, rho₂ X (a + b) = rho₂ X a + rho₂ X b) ∧
    (beta X 0 = 0 ∧ ∀ a b, beta X (a + b) = beta X a + beta X b)
  simp only [rho_eq, beta_eq, map_zero, map_add, true_and, forall_const]

end Geo0702.Bockstein
