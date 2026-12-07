import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.LocalMinimalFreeComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.Free
import Mathlib.RingTheory.LocalProperties.Projective
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.Data.Int.Interval

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct ChangeOfRings

namespace SchemeFoundations.LocalMinimalFreeComplex

noncomputable section

universe u v

private theorem next_int (j : ℤ) : (ComplexShape.up ℤ).next j = j + 1 :=
  (ComplexShape.up ℤ).next_eq' rfl

private theorem prev_int (j : ℤ) : (ComplexShape.up ℤ).prev j = j - 1 :=
  (ComplexShape.up ℤ).prev_eq' (show j - 1 + 1 = j by omega)

section Comparison

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
  (f : R →+* S)

private abbrev scalarAdj :=
  ModuleCat.extendRestrictScalarsAdj.{max u v,u,v} f

private abbrev unitSC (K : Complex.{u,v} R) (j : ℤ) :
    K.sc j ⟶ (((tensorFunctor f).obj K).sc j).map (ModuleCat.restrictScalars f) :=
  (K.sc j).mapNatTrans (F := 𝟭 _) (G := ModuleCat.extendScalars f ⋙
    ModuleCat.restrictScalars f) (scalarAdj f).unit

theorem comparisonNatural : ComparisonNatural.{u,v} := by
  intro R S _ _ f K L g j
  let E := ModuleCat.extendScalars f
  let U := ModuleCat.restrictScalars f
  let P := ((tensorFunctor f).obj K).sc j
  let Q := ((tensorFunctor f).obj L).sc j
  let g₀ := (HomologicalComplex.shortComplexFunctor _ _ j).map g
  let g₁ : P ⟶ Q :=
    (HomologicalComplex.shortComplexFunctor _ _ j).map ((tensorFunctor f).map g)
  change E.map (ShortComplex.homologyMap g₀) ≫
      ((scalarAdj f).homEquiv _ _).symm
        (ShortComplex.homologyMap (unitSC f L j) ≫ (Q.mapHomologyIso U).hom) =
    ((scalarAdj f).homEquiv _ _).symm
        (ShortComplex.homologyMap (unitSC f K j) ≫ (P.mapHomologyIso U).hom) ≫
      ShortComplex.homologyMap g₁
  rw [← (scalarAdj f).homEquiv_naturality_left_symm,
    ← (scalarAdj f).homEquiv_naturality_right_symm]
  congr 1
  have hη : g₀ ≫ unitSC f L j = unitSC f K j ≫ U.mapShortComplex.map g₁ := by
    apply ShortComplex.hom_ext
    · exact (scalarAdj f).unit.naturality (g.f _)
    · exact (scalarAdj f).unit.naturality (g.f _)
    · exact (scalarAdj f).unit.naturality (g.f _)
  change ShortComplex.homologyMap g₀ ≫ ShortComplex.homologyMap (unitSC f L j) ≫
      (Q.mapHomologyIso U).hom = ShortComplex.homologyMap (unitSC f K j) ≫
      (P.mapHomologyIso U).hom ≫ U.map (ShortComplex.homologyMap g₁)
  rw [← ShortComplex.mapHomologyIso_hom_naturality g₁ U,
    ← reassoc_of% ShortComplex.homologyMap_comp, ← reassoc_of% ShortComplex.homologyMap_comp, hη]


/-- A homotopy equivalence gives isomorphisms on both sides of the comparison
square for every scalar extension, with the same maps induced on cohomology. -/
theorem comparisonRetained {K L : Complex.{u,v} R} (e : HomotopyEquiv K L) (j : ℤ) :
    (ModuleCat.extendScalars f).map (e.toHomologyIso j).hom ≫ comparison f L j =
      comparison f K j ≫
        (((ModuleCat.extendScalars f).mapHomotopyEquiv e).toHomologyIso j).hom :=
  comparisonNatural f e.hom j

private def zeroHomologyIso (T : ShortComplex (ModuleCat S)) (hf : T.f = 0)
    (hg : T.g = 0) : T.homology ≅ T.X₂ :=
  (T.asIsoHomologyπ hf).symm ≪≫ T.cyclesIsoX₂ hg

private theorem zeroHomologyIso_comp (T : ShortComplex (ModuleCat S)) (hf : T.f = 0)
    (hg : T.g = 0) :
    T.homologyπ ≫ (zeroHomologyIso T hf hg).hom = T.iCycles := by
  simp [zeroHomologyIso]

set_option backward.isDefEq.respectTransparency false in
private theorem comparison_on_cycles (K : Complex.{u,v} R) (j : ℤ)
    (hf : (((tensorFunctor f).obj K).sc j).f = 0)
    (hg : (((tensorFunctor f).obj K).sc j).g = 0)
    (x : K.cycles j) :
    (zeroHomologyIso (((tensorFunctor f).obj K).sc j) hf hg).hom
      (comparison f K j ((1 : S) ⊗ₜ[R,f] (K.homologyπ j x))) =
        ((1 : S) ⊗ₜ[R,f] (K.iCycles j x)) := by
  let T := ((tensorFunctor f).obj K).sc j
  let U := ModuleCat.restrictScalars f
  let η := unitSC f K j
  let e := zeroHomologyIso T hf hg
  let H := T.homologyData.left
  have hid : H.homologyIso.hom = 𝟙 T.homology := by
    change T.leftHomologyIso.inv ≫ T.leftHomologyIso.hom = 𝟙 T.homology
    exact T.leftHomologyIso.inv_hom_id
  have hπ₀ : H.cyclesIso.hom ≫ H.π = T.homologyπ := by
    rw [← ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom, hid]
    exact Category.comp_id _
  have hc : (T.mapCyclesIso U).hom ≫ U.map H.cyclesIso.hom = (H.map U).cyclesIso.hom := by
    apply (cancel_mono (H.map U).i).mp
    change (_ ≫ U.map H.cyclesIso.hom) ≫ U.map H.i = (H.map U).cyclesIso.hom ≫ (H.map U).i
    rw [Category.assoc, ← U.map_comp, ShortComplex.LeftHomologyData.cyclesIso_hom_comp_i,
      ShortComplex.mapCyclesIso_hom_iCycles, ShortComplex.LeftHomologyData.cyclesIso_hom_comp_i]
  have hπ :
      (T.map U).homologyπ ≫ (T.mapHomologyIso U).hom =
        (T.mapCyclesIso U).hom ≫ U.map T.homologyπ := by
    change (T.map U).homologyπ ≫ (H.map U).homologyIso.hom = _
    calc
      _ = (H.map U).cyclesIso.hom ≫ (H.map U).π :=
        (H.map U).homologyπ_comp_homologyIso_hom
      _ = ((T.mapCyclesIso U).hom ≫ U.map H.cyclesIso.hom) ≫ U.map H.π := by
        rw [hc]
        rfl
      _ = (T.mapCyclesIso U).hom ≫ U.map T.homologyπ := by
        rw [Category.assoc, ← U.map_comp, hπ₀]
  have h :
      (K.sc j).homologyπ ≫
          ShortComplex.homologyMap η ≫ (T.mapHomologyIso U).hom ≫ U.map e.hom =
        (K.sc j).iCycles ≫ η.τ₂ := by
    rw [ShortComplex.homologyπ_naturality_assoc, reassoc_of% hπ,
      ← U.map_comp, zeroHomologyIso_comp,
      ShortComplex.mapCyclesIso_hom_iCycles, ShortComplex.cyclesMap_i]
  have h' := congrArg (fun (g : K.cycles j ⟶ U.obj T.X₂) => g x) h
  change e.hom (comparison f K j ((1 : S) ⊗ₜ[R,f] (K.homologyπ j x))) = _
  have hunit := congrArg (fun (g : K.homology j ⟶ U.obj T.homology) =>
    U.map e.hom (g (K.homologyπ j x))) (show
      (scalarAdj f).homEquiv _ _ (comparison f K j) =
        ShortComplex.homologyMap η ≫ (T.mapHomologyIso U).hom from
    Equiv.apply_symm_apply _ _)
  change e.hom (comparison f K j ((1 : S) ⊗ₜ[R,f] (K.homologyπ j x))) =
    U.map e.hom ((ShortComplex.homologyMap η ≫ (T.mapHomologyIso U).hom)
      (K.homologyπ j x)) at hunit
  exact hunit.trans h'

end Comparison

section LocalCriteria

variable {A : Type u} [CommRing A] [IsLocalRing A]

local notation "k" => IsLocalRing.ResidueField A
local notation "res" => IsLocalRing.residue A
local notation "𝔪" => IsLocalRing.maximalIdeal A

private theorem residueTensorSurjective (M : ModuleCat.{u} A) :
    Function.Surjective (fun x : M => ((1 : k) ⊗ₜ[A,res] x :
      (ModuleCat.extendScalars res).obj M)) :=
  TensorProduct.mk_surjective A M k Ideal.Quotient.mk_surjective

private theorem residueTensorEqZero (M : ModuleCat.{u} A) (x : M)
    (h : ((1 : k) ⊗ₜ[A,res] x : (ModuleCat.extendScalars res).obj M) = 0) :
    x ∈ 𝔪 • (⊤ : Submodule A M) := by
  have h' := congrArg (TensorProduct.quotTensorEquivQuotSMul M 𝔪) h
  change TensorProduct.quotTensorEquivQuotSMul M 𝔪 (1 ⊗ₜ[A] x) =
    TensorProduct.quotTensorEquivQuotSMul M 𝔪 0 at h'
  rw [TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, map_zero] at h'
  exact (Submodule.Quotient.mk_eq_zero _).1 h'

omit [IsLocalRing A] in
private theorem range_iCycles (T : ShortComplex (ModuleCat.{u} A)) :
    LinearMap.range T.iCycles.hom = LinearMap.ker T.g.hom := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    change T.g (T.iCycles x) = 0
    exact congrArg (fun m : T.cycles ⟶ T.X₃ => m x) T.iCycles_g
  · intro x hx
    let y : T.moduleCatLeftHomologyData.K := ⟨x, hx⟩
    refine ⟨T.moduleCatCyclesIso.inv y, ?_⟩
    exact congrArg (fun m : T.moduleCatLeftHomologyData.K ⟶ T.X₂ => m y)
      T.moduleCatCyclesIso_inv_iCycles

private theorem surjectivityCriterionAt : SurjectivityCriterionAt A := by
  intro K hfree hmin j
  let T := ((tensorFunctor res).obj K).sc j
  let e := zeroHomologyIso T (hmin _ _) (hmin _ _)
  let φ := comparison res K j
  let _ := (hfree j).1
  have hπ : Function.Surjective (K.homologyπ j) :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  have hcomp :
      Function.Surjective φ ↔
        Function.Surjective (fun x : K.cycles j =>
          ((1 : k) ⊗ₜ[A,res] (K.iCycles j x) : T.X₂)) := by
    let t : K.cycles j → (ModuleCat.extendScalars res).obj (K.homology j) :=
      fun x => (1 : k) ⊗ₜ[A,res] (K.homologyπ j x)
    have ht : Function.Surjective t := (residueTensorSurjective (K.homology j)).comp hπ
    have heq : e.toLinearEquiv ∘ (φ ∘ t) =
        (fun x : K.cycles j => ((1 : k) ⊗ₜ[A,res] (K.iCycles j x) : T.X₂)) :=
      funext fun x => comparison_on_cycles res K j (hmin _ _) (hmin _ _) x
    calc
      Function.Surjective φ ↔ Function.Surjective (φ ∘ t) :=
        (Function.Surjective.of_comp_iff φ ht).symm
      _ ↔ Function.Surjective (e.toLinearEquiv ∘ (φ ∘ t)) :=
        (Function.Surjective.of_comp_iff' e.toLinearEquiv.bijective _).symm
      _ ↔ _ := Iff.of_eq (congrArg Function.Surjective heq)
  have himage :
      Function.Surjective (fun x : K.cycles j =>
        ((1 : k) ⊗ₜ[A,res] (K.iCycles j x) : T.X₂)) ↔
      Submodule.map (TensorProduct.mk A k (K.X j) 1) (LinearMap.range ((K.iCycles j).hom)) = ⊤ := by
    rw [← LinearMap.range_comp, LinearMap.range_eq_top]
    rfl
  have hd : ((K.sc j).g = 0) ↔ K.d j (j + 1) = 0 := by
    change K.d j ((ComplexShape.up ℤ).next j) = 0 ↔ K.d j (j + 1) = 0
    rw [next_int]
  rw [← hd]
  rw [hcomp, himage, IsLocalRing.map_tensorProduct_mk_eq_top]
  change LinearMap.range ((K.sc j).iCycles.hom) = ⊤ ↔ (K.sc j).g = 0
  rw [range_iCycles, LinearMap.ker_eq_top]
  exact ⟨ModuleCat.hom_ext, fun h => congrArg ModuleCat.Hom.hom h⟩

private theorem freenessCriterionAt : FreenessCriterionAt A := by
  intro K hfree hmin j hsurj
  have hd := (surjectivityCriterionAt K hfree hmin j).1 hsurj
  let T := K.sc j
  have hg : T.g = 0 := by
    change K.d j ((ComplexShape.up ℤ).next j) = 0
    rwa [next_int]
  have hf : T.f = 0 ↔ K.d (j - 1) j = 0 := by
    change K.d ((ComplexShape.up ℤ).prev j) j = 0 ↔ K.d (j - 1) j = 0
    rw [prev_int]
  let I := LinearMap.range T.f.hom
  let e := (T.asIsoHomologyι hg ≪≫ T.moduleCatOpcyclesIso).toLinearEquiv
  have hsmall : I ≤ 𝔪 • (⊤ : Submodule A T.X₂) := by
    rintro x ⟨z, rfl⟩
    apply residueTensorEqZero
    have h := congrArg (fun m => m ((1 : k) ⊗ₜ[A,res] z))
      (hmin ((ComplexShape.up ℤ).prev j) j)
    exact h
  constructor
  · intro hH
    let _ : Module.Free A T.homology := hH
    let _ : Module.Free A (T.X₂ ⧸ I) := Module.Free.of_equiv e
    obtain ⟨s, hs⟩ := Module.projective_lifting_property I.mkQ LinearMap.id I.mkQ_surjective
    let p : T.X₂ →ₗ[A] T.X₂ := LinearMap.id - s.comp I.mkQ
    have hp (x : T.X₂) : p x ∈ I := by
      have hx := LinearMap.congr_fun hs (I.mkQ x)
      apply (Submodule.Quotient.mk_eq_zero I).1
      change I.mkQ (p x) = 0
      simp only [p, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub]
      simpa only [LinearMap.comp_apply, LinearMap.id_apply, sub_eq_zero] using hx.symm
    have hr : (⊤ : Submodule A T.X₂).map p = I := by
      apply le_antisymm
      · rintro x ⟨z, _, rfl⟩
        exact hp z
      · intro x hx
        refine ⟨x, Submodule.mem_top, ?_⟩
        have hx' := (Submodule.Quotient.mk_eq_zero I).2 hx
        change I.mkQ x = 0 at hx'
        simp [p, hx']
    have hI : I ≤ 𝔪 • I := by
      rw [← hr, ← Submodule.map_smul'', hr]
      intro x hx
      refine ⟨x, hsmall hx, ?_⟩
      have hx' := (Submodule.Quotient.mk_eq_zero I).2 hx
      change I.mkQ x = 0 at hx'
      simp [p, hx']
    let _ : Module.Finite A T.X₁ := (hfree ((ComplexShape.up ℤ).prev j)).1
    have hfg : I.FG := by
      simpa only [Submodule.map_top] using Module.Finite.fg_top.map T.f.hom
    have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot 𝔪 I hfg
      hI (by rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top])
    rw [← hf]
    apply ModuleCat.hom_ext
    exact LinearMap.range_eq_bot.1 hbot
  · intro hd'
    have hT : T.f = 0 := hf.mpr hd'
    let e' := (T.asIsoHomologyπ hT).symm ≪≫ T.cyclesIsoX₂ hg
    let _ : Module.Free A T.X₂ := (hfree j).2
    exact Module.Free.of_equiv e'.symm.toLinearEquiv

private theorem negativeVanishingAt : NegativeVanishingAt A := by
  intro K hfree hmin hvan j hj
  let T := ((tensorFunctor res).obj K).sc j
  let e := zeroHomologyIso T (hmin _ _) (hmin _ _)
  have hT := (hvan j hj).of_iso e.symm
  let _ := (hfree j).1
  apply ModuleCat.isZero_iff_subsingleton.2
  apply (IsLocalRing.subsingleton_tensorProduct (R := A)).mp
  exact ModuleCat.isZero_iff_subsingleton.1 hT

end LocalCriteria

theorem surjectivityCriterion : SurjectivityCriterion.{u} :=
  fun A _ _ => surjectivityCriterionAt (A := A)

theorem freenessCriterion : FreenessCriterion.{u} :=
  fun A _ _ => freenessCriterionAt (A := A)

theorem negativeVanishing : NegativeVanishing.{u} :=
  fun A _ _ => negativeVanishingAt (A := A)


section Localization

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]

private theorem tensorFinite (f : A →+* B) (M : ModuleCat.{u} A) [Module.Finite A M] :
    Module.Finite B ((ModuleCat.extendScalars f).obj M) := by
  let _ : Algebra A B := f.toAlgebra
  change Module.Finite B (B ⊗[A] M)
  infer_instance

private theorem tensorFree (f : A →+* B) (M : ModuleCat.{u} A) [Module.Free A M] :
    Module.Free B ((ModuleCat.extendScalars f).obj M) := by
  let _ : Algebra A B := f.toAlgebra
  change Module.Free B (B ⊗[A] M)
  exact Module.Free.of_basis ((Module.Free.chooseBasis A M).baseChange B)

theorem tensorFiniteFree (f : A →+* B) {K : Complex.{u,u} A}
    (h : FiniteFree K) : FiniteFree ((tensorFunctor f).obj K) := by
  intro j
  let _ := (h j).1
  let _ := (h j).2
  exact ⟨tensorFinite f (K.X j), tensorFree f (K.X j)⟩

private def tensorComp (f : A →+* B) (g : B →+* C) (K : Complex.{u,u} A) :
    (tensorFunctor (g.comp f)).obj K ≅ (tensorFunctor g).obj ((tensorFunctor f).obj K) :=
  (Functor.mapHomologicalComplexCompIso (ModuleCat.extendScalarsComp f g).symm (.up ℤ)).symm.app K

/-- The composition isomorphism identifies minimality over the residue field
before and after forming the complex over the stalk. -/
theorem minimalTensorComp {k : Type u} [Field k] (f : A →+* B) (g : B →+* k)
    (K : Complex.{u,u} A) :
    Minimal (g.comp f) K ↔ Minimal g ((tensorFunctor f).obj K) := by
  let e := tensorComp f g K
  have transport {P Q : Complex.{u,u} k} (h : P ≅ Q)
      (hz : ∀ i j, P.d i j = 0) (i j : ℤ) : Q.d i j = 0 := by
    let hj := ((HomologicalComplex.eval (ModuleCat k) (.up ℤ) i).mapIso h)
    apply (cancel_epi hj.hom).1
    rw [comp_zero]
    change h.hom.f i ≫ Q.d i j = 0
    rw [h.hom.comm, hz, zero_comp]
  exact ⟨transport e, transport e.symm⟩

private def tensorFreeProp (M : ModuleCat.{u} A) (alg : Algebra A B) : Prop := by
  letI := alg
  exact Module.Free B (B ⊗[A] M)

private theorem tensorFree_of_tensor (f : A →+* B) (M : ModuleCat.{u} A)
    (h : tensorFreeProp M f.toAlgebra) : Module.Free B ((ModuleCat.extendScalars f).obj M) := by
  let _ : Algebra A B := f.toAlgebra
  change Module.Free B (B ⊗[A] M)
  exact h

private theorem freeAwayTerm (p : Ideal A) [p.IsPrime] (M : ModuleCat.{u} A)
    [Module.Finite A M] [Module.Projective A M] :
    ∃ a ∉ p, Module.Free (Localization.Away a)
      ((ModuleCat.extendScalars (algebraMap A (Localization.Away a))).obj M) := by
  let R := Localization.AtPrime p
  let N := LocalizedModule p.primeCompl M
  let f := LocalizedModule.mkLinearMap p.primeCompl M
  let _ : Module.Free R N := Module.free_of_flat_of_isLocalRing
  let _ : Module.FinitePresentation A M := Module.finitePresentation_of_projective A M
  obtain ⟨a, ha, hfree, _⟩ :=
    Module.FinitePresentation.exists_free_localizedModule_powers p.primeCompl f R
  refine ⟨a, ha, ?_⟩
  let _ := hfree
  let D := Localization.Away a
  have hstandard : Module.Free D (D ⊗[A] M) := Module.Free.of_equiv
    (IsLocalizedModule.isBaseChange (Submonoid.powers a) D
      (LocalizedModule.mkLinearMap (Submonoid.powers a) M)).equiv.symm
  apply tensorFree_of_tensor
  rw [toAlgebra_algebraMap]
  exact hstandard

private theorem freeAway (p : Ideal A) [p.IsPrime] {K : Complex.{u,u} A}
    (hb : Bounded K) (hp : FiniteProjective K) :
    ∃ a ∉ p, FiniteFree ((tensorFunctor (algebraMap A (Localization.Away a))).obj K) := by
  classical
  obtain ⟨lo, hi, hzero⟩ := hb
  have h (j : ℤ) := by
    let _ := (hp j).1
    let _ := (hp j).2
    exact freeAwayTerm p (K.X j)
  choose a ha hf using h
  let t := Finset.Icc lo hi
  let b : A := ∏ j ∈ t, a j
  have hb : b ∉ p := (p.primeCompl.prod_mem fun j _ => ha j)
  refine ⟨b, hb, fun j => ⟨?_, ?_⟩⟩
  · let _ := (hp j).1
    exact tensorFinite (algebraMap A (Localization.Away b)) (K.X j)
  by_cases hj : j ∈ t
  · let D := Localization.Away b
    let E := Localization.Away (a j)
    let g : E →+* D := IsLocalization.Away.lift (a j)
      (IsLocalization.Away.isUnit_of_dvd b (Finset.dvd_prod_of_mem a hj))
    have heq : g.comp (algebraMap A E) = algebraMap A D := IsLocalization.Away.lift_comp _ _
    let _ := hf j
    let _ : Module.Free D
        ((ModuleCat.extendScalars (algebraMap A E) ⋙ ModuleCat.extendScalars g).obj (K.X j)) :=
      tensorFree g ((ModuleCat.extendScalars (algebraMap A E)).obj (K.X j))
    let e := ((ModuleCat.extendScalarsComp (algebraMap A E) g).app (K.X j)).toLinearEquiv
    have hfree : Module.Free D ((ModuleCat.extendScalars (g.comp (algebraMap A E))).obj
        (K.X j)) := Module.Free.of_equiv e.symm
    rwa [heq] at hfree
  · have hout : j < lo ∨ hi < j := by
      simpa only [t, Finset.mem_Icc, not_and_or, not_le] using hj
    have hz := Functor.map_isZero (ModuleCat.extendScalars (algebraMap A (Localization.Away b)))
      (hzero j hout)
    let _ : Subsingleton (((tensorFunctor (algebraMap A (Localization.Away b))).obj K).X j) :=
      ModuleCat.isZero_iff_subsingleton.mp hz
    exact Module.Free.of_subsingleton (Localization.Away b) _

end Localization

section Cancellation

variable {A : Type u} [CommRing A]

private def singleHomotopy (K : Complex.{u,u} A) (i : ℤ)
    (s : K.X (i + 1) ⟶ K.X i) (j l : ℤ) : K.X j ⟶ K.X l :=
  (Pi.single (M := fun ij : ℤ × ℤ => K.X ij.1 ⟶ K.X ij.2) (i + 1, i) s) (j, l)

private theorem singleHomotopy_zero {K : Complex.{u,u} A} {i : ℤ}
    (s : K.X (i + 1) ⟶ K.X i) {j l : ℤ} (h : (j, l) ≠ (i + 1, i)) :
    singleHomotopy K i s j l = 0 :=
  Pi.single_eq_of_ne (M := fun ij : ℤ × ℤ => K.X ij.1 ⟶ K.X ij.2) h s

private theorem singleHomotopy_same {K : Complex.{u,u} A} {i : ℤ}
    (s : K.X (i + 1) ⟶ K.X i) : singleHomotopy K i s (i + 1) i = s :=
  Pi.single_eq_same _ _

private theorem singleNullHomotopicMap_at {K : Complex.{u,u} A} {i : ℤ}
    (s : K.X (i + 1) ⟶ K.X i) :
    (Homotopy.nullHomotopicMap (singleHomotopy K i s)).f i = K.d i (i + 1) ≫ s := by
  rw [Homotopy.nullHomotopicMap_f (k₂ := i - 1) (k₀ := i + 1)
      (show i - 1 + 1 = i by omega) rfl, singleHomotopy_same,
    singleHomotopy_zero s (by simp), zero_comp, add_zero]

private theorem singleNullHomotopicMap_next {K : Complex.{u,u} A} {i : ℤ}
    (s : K.X (i + 1) ⟶ K.X i) :
    (Homotopy.nullHomotopicMap (singleHomotopy K i s)).f (i + 1) = s ≫ K.d i (i + 1) := by
  rw [Homotopy.nullHomotopicMap_f (k₂ := i) (k₀ := i + 1 + 1) rfl rfl,
    singleHomotopy_same, singleHomotopy_zero s (by simp), comp_zero, zero_add]

private theorem singleNullHomotopicMap_other {K : Complex.{u,u} A} {i j : ℤ}
    (s : K.X (i + 1) ⟶ K.X i) (hi : j ≠ i) (hj : j ≠ i + 1) :
    (Homotopy.nullHomotopicMap (singleHomotopy K i s)).f j = 0 := by
  rw [Homotopy.nullHomotopicMap_f (k₂ := j - 1) (k₀ := j + 1)
      (show j - 1 + 1 = j by omega) rfl,
    singleHomotopy_zero s (by simp [hi]), singleHomotopy_zero s (by simp [hj]),
    zero_comp, comp_zero, zero_add]

/-- Split off the contractible pair determined by a rank-one unit pivot. -/
private theorem cancelUnit (K : Complex.{u,u} A) (hK : FiniteProjective K) (i : ℤ)
    (a : ModuleCat.of A A ⟶ K.X i) (b : K.X (i + 1) ⟶ ModuleCat.of A A)
    (hab : a ≫ K.d i (i + 1) ≫ b = 𝟙 _) :
    ∃ (L : Complex.{u,u} A) (e : HomotopyEquiv K L),
      FiniteProjective L ∧
      (∀ j, IsZero (K.X j) → IsZero (L.X j)) ∧
      e.inv ≫ e.hom = 𝟙 L ∧ e.inv.f i ≫ K.d i (i + 1) ≫ b = 0 := by
  let s := b ≫ a
  let h := singleHomotopy K i s
  let Q := Homotopy.nullHomotopicMap h
  have hQ : Q ≫ Q = Q := by
    ext j : 1
    change Q.f j ≫ Q.f j = Q.f j
    by_cases hi : j = i
    · subst j
      change (Homotopy.nullHomotopicMap h).f i ≫ _ = _
      simp only [Q, h, singleNullHomotopicMap_at, s, Category.assoc]
      rw [reassoc_of% hab]
    by_cases hj : j = i + 1
    · subst j
      simp only [Q, h, singleNullHomotopicMap_next, s, Category.assoc]
      rw [reassoc_of% hab]
    simp [Q, h, singleNullHomotopicMap_other s hi hj]
  let P : K ⟶ K := 𝟙 K - Q
  have hP : P ≫ P = P := by
    simp [P, Preadditive.sub_comp, Preadditive.comp_sub, hQ]
  let N (j : ℤ) := LinearMap.range (P.f j).hom
  let X (j : ℤ) := ModuleCat.of A (N j)
  let incl (j : ℤ) : X j ⟶ K.X j := ModuleCat.ofHom (N j).subtype
  let proj (j : ℤ) : K.X j ⟶ X j :=
    ModuleCat.ofHom ((P.f j).hom.codRestrict (N j) fun x => ⟨x, rfl⟩)
  have hproj (j : ℤ) : proj j ≫ incl j = P.f j := rfl
  have hincl (j : ℤ) : incl j ≫ proj j = 𝟙 (X j) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨y, hy⟩ := x.property
    apply Subtype.ext
    change P.f j x.val = x.val
    rw [← hy]
    exact congrArg (fun (m : K ⟶ K) => m.f j y) hP
  let L : Complex.{u,u} A :=
    { X := X
      d := fun j l => incl j ≫ K.d j l ≫ proj l
      shape := fun j l hj => by simp [K.shape j l hj]
      d_comp_d' := fun j l m _ _ => by
        simp only [Category.assoc]
        rw [← Category.assoc (proj l) (incl l), hproj,
          P.comm_assoc, K.d_comp_d_assoc, zero_comp, comp_zero] }
  let p : K ⟶ L :=
    { f := proj
      comm' := fun j l _ => by
        change proj j ≫ incl j ≫ K.d j l ≫ proj l = _
        rw [← Category.assoc, hproj, P.comm_assoc, ← hproj, Category.assoc, hincl, Category.comp_id] }
  let q : L ⟶ K :=
    { f := incl
      comm' := fun j l _ => by
        change incl j ≫ K.d j l = (incl j ≫ K.d j l ≫ proj l) ≫ incl l
        rw [Category.assoc, Category.assoc, hproj, ← P.comm, ← Category.assoc, ← hproj,
          ← Category.assoc, hincl, Category.id_comp] }
  have hpq : p ≫ q = P := HomologicalComplex.Hom.ext (funext hproj)
  have hqp : q ≫ p = 𝟙 L := HomologicalComplex.Hom.ext (funext hincl)
  have hnull : Homotopy Q 0 := Homotopy.nullHomotopy h (by
    intro j l hj
    apply singleHomotopy_zero
    rintro he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    change j = i + 1 at h₁
    change l = i at h₂
    exact hj (show l + 1 = j by omega))
  have hhom : Homotopy (p ≫ q) (𝟙 K) := by
    rw [hpq]
    exact (by simpa [P] using (Homotopy.refl P).add hnull :
      Homotopy (𝟙 K) P).symm
  refine ⟨L, ⟨p, q, hhom, Homotopy.ofEq hqp⟩, ?_, ?_, hqp, ?_⟩
  · intro j
    let _ := (hK j).1
    let _ := (hK j).2
    have hj : (proj j).hom.comp (incl j).hom = LinearMap.id :=
      congrArg ModuleCat.Hom.hom (hincl j)
    exact ⟨Module.Finite.of_surjective (proj j).hom
      (fun x => ⟨incl j x, LinearMap.congr_fun hj x⟩),
      Module.Projective.of_split (incl j).hom (proj j).hom hj⟩
  · intro j hz
    let _ := ModuleCat.isZero_iff_subsingleton.1 hz
    exact ModuleCat.isZero_iff_subsingleton.2 (show Subsingleton (N j) by infer_instance)
  · change incl i ≫ K.d i (i + 1) ≫ b = 0
    have hPb : P.f i ≫ K.d i (i + 1) ≫ b = 0 := by
      change (𝟙 (K.X i) - Q.f i) ≫ _ = 0
      simp only [Preadditive.sub_comp, Category.id_comp, Q, h, singleNullHomotopicMap_at,
        s, Category.assoc, hab, Category.comp_id, sub_self]
    have hp : Epi (proj i) := ⟨fun f g heq => by
      simpa only [← Category.assoc, hincl, Category.id_comp] using
        congrArg (fun x => incl i ≫ x) heq⟩
    apply (cancel_epi (proj i)).1
    rw [← Category.assoc, hproj, hPb, comp_zero]

end Cancellation

section Rank

variable {A B k : Type u} [CommRing A] [CommRing B] [Field k]

private def tensorScalarEquiv (f : A →+* B) :
    ((ModuleCat.extendScalars f).obj (ModuleCat.of A A)) ≃ₗ[B] B := by
  letI : Algebra A B := f.toAlgebra
  change B ⊗[A] A ≃ₗ[B] B
  exact TensorProduct.AlgebraTensorModule.rid A B B

private theorem tensorScalarEquiv_apply (f : A →+* B) (x : A) :
    tensorScalarEquiv f ((1 : B) ⊗ₜ[A,f] x) = f x := by
  change f x * 1 = f x
  exact mul_one _

private theorem detectPivot (f : A →+* k) {M N : ModuleCat.{u} A} [Module.Free A N]
    (d : M ⟶ N) (hd : (ModuleCat.extendScalars f).map d ≠ 0) :
    ∃ (x : M) (q : N →ₗ[A] A), f (q (d x)) ≠ 0 := by
  classical
  by_contra! h
  apply hd
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  let _ : Algebra A k := f.toAlgebra
  let b := Module.Free.chooseBasis A N
  change ((1 : k) ⊗ₜ[A] (d x)) = 0
  apply (b.baseChange k).repr.injective
  ext l
  rw [Module.Basis.baseChange_repr_tmul, map_zero, Finsupp.zero_apply]
  change f (b.repr (d x) l) * 1 = 0
  rw [mul_one]
  exact h x (b.coord l)

private theorem unitPivotAfterTensor (f : A →+* B) {M N : ModuleCat.{u} A}
    (d : M ⟶ N) (x : M) (q : N →ₗ[A] A) (h : IsUnit (f (q (d x)))) :
    ∃ (a : ModuleCat.of B B ⟶ (ModuleCat.extendScalars f).obj M)
      (b : (ModuleCat.extendScalars f).obj N ⟶ ModuleCat.of B B),
      a ≫ (ModuleCat.extendScalars f).map d ≫ b = 𝟙 _ := by
  obtain ⟨c, hc⟩ := h
  let y : (ModuleCat.extendScalars f).obj M := (1 : B) ⊗ₜ[A,f] x
  let M' := (ModuleCat.extendScalars f).obj M
  let N' := (ModuleCat.extendScalars f).obj N
  let a : ModuleCat.of B B ⟶ M' :=
    ModuleCat.ofHom (X := B) (Y := M') (LinearMap.toSpanSingleton B M' y)
  let q' : (ModuleCat.extendScalars f).obj N ⟶ (ModuleCat.extendScalars f).obj
      (ModuleCat.of A A) := (ModuleCat.extendScalars f).map (ModuleCat.ofHom q)
  let b : N' ⟶ ModuleCat.of B B :=
    ModuleCat.ofHom (X := N') (Y := B) ((↑c⁻¹ : B) •
      (tensorScalarEquiv f).toLinearMap.comp q'.hom)
  refine ⟨a, b, ModuleCat.hom_ext (LinearMap.ext_ring ?_)⟩
  change b ((ModuleCat.extendScalars f).map d (a (1 : B))) = 1
  have ha : a (1 : B) = y := by
    change (1 : B) • y = y
    rw [one_smul]
  rw [ha]
  change (↑c⁻¹ : B) * (tensorScalarEquiv f) ((1 : B) ⊗ₜ[A,f] (q (d x))) = 1
  rw [tensorScalarEquiv_apply, ← hc]
  exact c.inv_mul

private def totalDimension (f : A →+* k) (t : Finset ℤ) (K : Complex.{u,u} A) : ℕ :=
  ∑ j ∈ t, Module.finrank k (((tensorFunctor f).obj K).X j)

private theorem totalDimension_tensorComp (f : A →+* B) (g : B →+* k)
    (t : Finset ℤ) (K : Complex.{u,u} A) :
    totalDimension (g.comp f) t K = totalDimension g t ((tensorFunctor f).obj K) := by
  apply Finset.sum_congr rfl
  intro j _
  exact (((HomologicalComplex.eval (ModuleCat k) (.up ℤ) j).mapIso
    (tensorComp f g K)).toLinearEquiv).finrank_eq

private theorem totalDimension_lt (f : A →+* k) (t : Finset ℤ) {K L : Complex.{u,u} A}
    (hK : FiniteProjective K) (e : HomotopyEquiv K L)
    (he : e.inv ≫ e.hom = 𝟙 L) (i : ℤ) (hi : i ∈ t)
    (a : ModuleCat.of A A ⟶ K.X i) (r : K.X i ⟶ ModuleCat.of A A)
    (ha : a ≫ r = 𝟙 _) (hr : e.inv.f i ≫ r = 0) :
    totalDimension f t L < totalDimension f t K := by
  let E := ModuleCat.extendScalars f
  have hInjective (j : ℤ) : Function.Injective (E.map (e.inv.f j)) := by
    apply Function.LeftInverse.injective (g := E.map (e.hom.f j))
    intro x
    have h := congrArg (fun m => (E.map m) x) (congrArg (fun m => m.f j) he)
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f, E.map_comp, E.map_id,
      ModuleCat.comp_apply, ModuleCat.id_apply] using h
  have hFinite (j : ℤ) : Module.Finite k (E.obj (K.X j)) := by
    let _ := (hK j).1
    exact tensorFinite f (K.X j)
  apply Finset.sum_lt_sum
  · intro j _
    let _ : Module.Finite k (((tensorFunctor f).obj K).X j) := hFinite j
    exact LinearMap.finrank_le_finrank_of_injective (hInjective j)
  refine ⟨i, hi, ?_⟩
  have hNonSurj : ¬ Function.Surjective (E.map (e.inv.f i)) := by
    intro h
    have hz : E.map r = 0 := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro y
      obtain ⟨x, rfl⟩ := h y
      have h' := congrArg (fun m => (E.map m) x) hr
      rw [E.map_comp, E.map_zero, ModuleCat.comp_apply] at h'
      exact h'
    have h' := E.congr_map ha
    rw [E.map_comp, hz, comp_zero, E.map_id] at h'
    have hz' : IsZero (E.obj (ModuleCat.of A A)) := (IsZero.iff_id_eq_zero _).2 h'.symm
    have heq := (tensorScalarEquiv f).subsingleton_congr
    exact zero_ne_one ((heq.mp (ModuleCat.isZero_iff_subsingleton.mp hz')).allEq 0 1)
  let _ : Module.Finite k (((tensorFunctor f).obj K).X i) := hFinite i
  let q := (E.map (e.inv.f i)).hom
  have hlt : LinearMap.range q < ⊤ :=
    lt_top_iff_ne_top.mpr (fun h => hNonSurj (LinearMap.range_eq_top.mp h))
  have hq : Function.Injective q := hInjective i
  have hdim := Submodule.finrank_lt_finrank_of_lt hlt
  rw [LinearMap.finrank_range_of_inj hq, finrank_top] at hdim
  exact hdim

end Rank

section MinimalModel

variable {A : Type u} [CommRing A]
variable (p : Ideal A) [p.IsPrime]

local notation "Rₚ" => Localization.AtPrime p
local notation "kₚ" => IsLocalRing.ResidueField Rₚ
local notation "resₚ" => IsLocalRing.residue Rₚ

private theorem residue_atPrime_ne_zero (a : A) : resₚ (algebraMap A Rₚ a) ≠ 0 ↔ a ∉ p := by
  change ¬ (Ideal.Quotient.mk (IsLocalRing.maximalIdeal Rₚ)) (algebraMap A Rₚ a) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, IsLocalization.AtPrime.to_map_mem_maximal_iff Rₚ p]

private def awayToStalk (a : A) (ha : a ∉ p) : Localization.Away a →+* Rₚ :=
  IsLocalization.Away.lift a (g := algebraMap A Rₚ)
    (IsLocalization.map_units Rₚ (⟨a, ha⟩ : p.primeCompl))

private def refineStalkMap {B : Type u} [CommRing B] (ρ : B →+* Rₚ) (b : B)
    (hb : resₚ (ρ b) ≠ 0) : Localization.Away b →+* Rₚ :=
  IsLocalization.Away.lift b (g := ρ) (IsLocalRing.notMem_maximalIdeal.1
    (fun hm => hb (Ideal.Quotient.eq_zero_iff_mem.2 hm)))

private theorem refineStalkMap_comp {B : Type u} [CommRing B] (ρ : B →+* Rₚ) (b : B)
    (hb : resₚ (ρ b) ≠ 0) :
    (refineStalkMap p ρ b hb).comp (algebraMap B (Localization.Away b)) = ρ :=
  IsLocalization.Away.lift_comp _ _

private theorem refinePrincipal {B C : Type u} [CommRing B] [Algebra A B]
    [CommRing C] [Algebra A C] [Algebra B C] [IsScalarTower A B C]
    (a : A) (ha : a ∉ p) [IsLocalization.Away a B]
    (ρ : B →+* Rₚ) (hρ : ρ.comp (algebraMap A B) = algebraMap A Rₚ)
    (b : B) (hb : resₚ (ρ b) ≠ 0)
    [IsLocalization.Away b C] :
    ∃ a' ∉ p, IsLocalization.Away a' C := by
  let z : A := (IsLocalization.Away.sec a b).1
  have hassoc : Associated (algebraMap A B z) b := IsLocalization.Away.associated_sec_fst a b
  have hz : z ∉ p := by
    apply (residue_atPrime_ne_zero p z).1
    intro hz
    let f := (resₚ).comp ρ
    have hsec := congrArg f (IsLocalization.Away.sec_spec a b)
    have hpow : IsUnit (f (algebraMap A B (a ^ (IsLocalization.Away.sec a b).2))) :=
      IsUnit.map f (by
        rw [map_pow]
        exact IsLocalization.Away.algebraMap_pow_isUnit a _)
    have hmap : f (algebraMap A B z) = resₚ (algebraMap A Rₚ z) :=
      congrArg resₚ (congrArg (fun g : A →+* Rₚ => g z) hρ)
    change f (b * algebraMap A B (a ^ (IsLocalization.Away.sec a b).2)) =
      f (algebraMap A B z) at hsec
    rw [map_mul, hmap, hz] at hsec
    exact mul_ne_zero hb hpow.ne_zero hsec
  refine ⟨a * z, p.primeCompl.mul_mem ha hz, ?_⟩
  exact IsLocalization.Away.mul_of_associated a z b (T := C) hassoc

/-- Free models of a fixed complex over principal neighbourhoods with prescribed
total fibre dimension. The bound is shared by all models considered. -/
private def IsFreeModel (K : Complex.{u,u} A) (t : Finset ℤ) (n : ℕ) : Prop :=
  ∃ (a : A) (_ : a ∉ p) (B : Type u) (_ : CommRing B) (_ : Algebra A B),
    IsLocalization.Away a B ∧
      ∃ (ρ : B →+* Rₚ) (_ : ρ.comp (algebraMap A B) = algebraMap A Rₚ)
        (L : Complex.{u,u} B),
        (∀ j ∉ t, IsZero (L.X j)) ∧ FiniteFree L ∧
        Nonempty (HomotopyEquiv ((tensorFunctor (algebraMap A B)).obj K) L) ∧
        totalDimension ((resₚ).comp ρ) t L = n

set_option maxHeartbeats 1000000 in
theorem existsMinimalModel : ExistsMinimalModel.{u} := by
  classical
  intro A _ _ p _ K hb hp
  let R := Localization.AtPrime p
  let residue := IsLocalRing.residue R
  obtain ⟨lo, hi, hzero⟩ := hb
  let t := Finset.Icc lo hi
  have hExists : ∃ n, IsFreeModel p K t n := by
    obtain ⟨a, ha, hfree⟩ := freeAway p ⟨lo, hi, hzero⟩ hp
    let B := Localization.Away a
    let L := (tensorFunctor (algebraMap A B)).obj K
    let ρ := awayToStalk p a ha
    have hρ : ρ.comp (algebraMap A B) = algebraMap A R :=
      IsLocalization.Away.lift_comp a
        (IsLocalization.map_units R (⟨a, ha⟩ : p.primeCompl))
    have hL (j : ℤ) (hj : j ∉ t) : IsZero (L.X j) := by
      have h := hzero j (by simpa only [t, Finset.mem_Icc, not_and_or, not_le] using hj)
      exact Functor.map_isZero (ModuleCat.extendScalars (algebraMap A B)) h
    refine ⟨totalDimension (residue.comp ρ) t L, ?_⟩
    unfold IsFreeModel
    exact ⟨a, ha, B, (inferInstance : CommRing B), (inferInstance : Algebra A B),
      (inferInstance : IsLocalization.Away a B), ρ, hρ, L, hL, hfree,
      ⟨HomotopyEquiv.refl L⟩, rfl⟩
  obtain ⟨a, ha, B, hB, hAB, hAway, ρ, hρ, L, hSupport, hFree, ⟨e⟩, hRank⟩ :=
    Nat.find_spec hExists
  let _ : IsLocalization.Away a B := hAway
  let f := residue.comp ρ
  refine ⟨a, ha, B, hB, hAB, hAway, ρ, hρ, L, ⟨lo, hi, ?_⟩, hFree, ?_, ⟨e⟩⟩
  · intro j hj
    apply hSupport j
    simpa only [t, Finset.mem_Icc, not_and_or, not_le] using hj
  intro i j
  by_contra hne
  have hrel : (ComplexShape.up ℤ).Rel i j := by
    by_contra hnrel
    exact hne (((tensorFunctor f).obj L).shape i j hnrel)
  have hj : i + 1 = j := hrel
  subst j
  have hit : i ∈ t := by
    by_contra hi
    have hz := Functor.map_isZero (ModuleCat.extendScalars f) (hSupport i hi)
    exact hne (hz.eq_of_src _ _)
  let _ : Module.Free B (L.X (i + 1)) := (hFree _).2
  obtain ⟨x, q, hx⟩ := detectPivot f (L.d i (i + 1)) hne
  let b := q (L.d i (i + 1) x)
  have hb : residue (ρ b) ≠ 0 := hx
  let D := Localization.Away b
  obtain ⟨aD, haD, hAwayD⟩ := refinePrincipal (C := D) p a ha ρ hρ b hb
  let _ : IsLocalization.Away aD D := hAwayD
  let ρD : D →+* R := refineStalkMap p ρ b hb
  have hρDB : ρD.comp (algebraMap B D) = ρ := refineStalkMap_comp p ρ b hb
  have hρDA : ρD.comp (algebraMap A D) = algebraMap A R := by
    rw [IsScalarTower.algebraMap_eq A B D, ← RingHom.comp_assoc, hρDB, hρ]
  let fD := residue.comp ρD
  have hfD : fD.comp (algebraMap B D) = f := by
    change (residue.comp ρD).comp _ = _
    rw [RingHom.comp_assoc, hρDB]
  let LD := (tensorFunctor (algebraMap B D)).obj L
  have hFreeD : FiniteFree LD := tensorFiniteFree (algebraMap B D) hFree
  have hProjD : FiniteProjective LD := fun j => by
    let _ := (hFreeD j).2
    exact ⟨(hFreeD j).1, inferInstance⟩
  obtain ⟨ax, bq, hab⟩ := unitPivotAfterTensor (algebraMap B D) (L.d i (i + 1)) x q
    (IsLocalization.Away.algebraMap_isUnit b)
  obtain ⟨M, em, hM, hSuppM, hem, hkill⟩ := cancelUnit LD hProjD i ax bq hab
  have hRankD : totalDimension f t L = totalDimension fD t LD := by
    calc
      totalDimension f t L = totalDimension (fD.comp (algebraMap B D)) t L :=
        congrArg (fun g => totalDimension g t L) hfD.symm
      _ = totalDimension fD t LD := totalDimension_tensorComp (algebraMap B D) fD t L
  have hsplit : ax ≫ (LD.d i (i + 1) ≫ bq) = 𝟙 _ := hab
  have hstrict : totalDimension fD t M < totalDimension fD t LD :=
    totalDimension_lt (K := LD) (L := M) fD t hProjD em hem i hit ax
      (LD.d i (i + 1) ≫ bq) hsplit hkill
  have hlt : totalDimension fD t M < totalDimension f t L := hstrict.trans_eq hRankD.symm
  have hSupportedM (j : ℤ) (hj : j ∉ t) : IsZero (M.X j) :=
    hSuppM j (Functor.map_isZero (ModuleCat.extendScalars (algebraMap B D)) (hSupport j hj))
  have hBoundM : Bounded M := ⟨lo, hi, fun j hj => hSupportedM j
    (by simpa only [t, Finset.mem_Icc, not_and_or, not_le] using hj)⟩
  let _ : (RingHom.ker fD).IsPrime := RingHom.ker_isPrime fD
  obtain ⟨c, hc, hFreeE⟩ := freeAway (RingHom.ker fD) hBoundM hM
  let E := Localization.Away c
  obtain ⟨aE, haE, hAwayE⟩ := refinePrincipal (C := E) p aD haD ρD hρDA c hc
  let ρE : E →+* R := refineStalkMap p ρD c hc
  have hρED : ρE.comp (algebraMap D E) = ρD := refineStalkMap_comp p ρD c hc
  have hρEA : ρE.comp (algebraMap A E) = algebraMap A R := by
    rw [IsScalarTower.algebraMap_eq A D E, ← RingHom.comp_assoc, hρED, hρDA]
  let fE := residue.comp ρE
  have hfE : fE.comp (algebraMap D E) = fD := by
    change (residue.comp ρE).comp _ = _
    rw [RingHom.comp_assoc, hρED]
  let N := (tensorFunctor (algebraMap D E)).obj M
  let eD : HomotopyEquiv ((tensorFunctor (algebraMap A D)).obj K) M := by
    rw [IsScalarTower.algebraMap_eq A B D]
    exact (HomotopyEquiv.ofIso (tensorComp (algebraMap A B) (algebraMap B D) K)).trans
      (((ModuleCat.extendScalars (algebraMap B D)).mapHomotopyEquiv e).trans em)
  let eE : HomotopyEquiv ((tensorFunctor (algebraMap A E)).obj K) N := by
    rw [IsScalarTower.algebraMap_eq A D E]
    exact (HomotopyEquiv.ofIso (tensorComp (algebraMap A D) (algebraMap D E) K)).trans
      ((ModuleCat.extendScalars (algebraMap D E)).mapHomotopyEquiv eD)
  have hNew : IsFreeModel p K t (totalDimension fE t N) :=
    ⟨aE, haE, E, inferInstance, inferInstance, hAwayE, ρE, hρEA, N,
      fun j hj => Functor.map_isZero (ModuleCat.extendScalars (algebraMap D E))
        (hSupportedM j hj), hFreeE, ⟨eE⟩, rfl⟩
  have hlt' : totalDimension fE t N < Nat.find hExists := by
    calc
      totalDimension fE t N = totalDimension (fE.comp (algebraMap D E)) t M :=
        (totalDimension_tensorComp (algebraMap D E) fE t M).symm
      _ = totalDimension fD t M := congrArg (fun g => totalDimension g t M) hfE
      _ < totalDimension f t L := hlt
      _ = Nat.find hExists := hRank
  exact (not_lt_of_ge (Nat.find_min' hExists hNew)) hlt'

end MinimalModel






end

end SchemeFoundations.LocalMinimalFreeComplex
