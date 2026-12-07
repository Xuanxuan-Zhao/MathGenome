import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RegularKoszulResolution
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Koszul.SelfDuality
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Koszul.RedundantGenerators

/-! The regular Koszul resolution and its determinant-twisted dual. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped Pointwise TensorProduct

universe u v

namespace SchemeFoundations.RegularKoszulResolution

open AdvCommAlg.Koszul AdvCommAlg.Koszul.SelfDuality

theorem generatedIdeal : Specs.SchemeFoundations.RegularKoszulResolution.generatedIdealType.{u} :=
  fun _ => rfl

theorem ringRegular : Specs.SchemeFoundations.RegularKoszulResolution.ringRegularType.{u} := by
  intro R _ x
  have ideal_smul_top (I : Ideal R) : (I • (⊤ : Ideal R)) = I := by
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
  have step (i : Fin x.length) :
      IsSMulRegular (R ⧸ (Ideal.ofList (x.take i.val) • ⊤ : Submodule R R)) x[i.val] ↔
        Function.Injective (fun z : R ⧸ Ideal.ofList (x.take i.val) => x[i.val] • z) := by
    let e := Submodule.quotEquivOfEq _ _ (ideal_smul_top (Ideal.ofList (x.take i.val)))
    constructor
    · intro h a b hab
      apply e.symm.injective
      apply h
      simpa only [map_smul] using congrArg e.symm hab
    · intro h a b hab
      apply e.injective
      apply h
      simpa only [map_smul] using congrArg e hab
  change RingTheory.Sequence.IsRegular R x ↔ _
  rw [RingTheory.Sequence.isRegular_iff, RingTheory.Sequence.isWeaklyRegular_iff_Fin]
  exact and_congr (forall_congr' step) (by
    rw [ideal_smul_top, generatedIdeal x]
    exact ne_comm)

theorem finiteFreeResolution :
    Specs.SchemeFoundations.RegularKoszulResolution.finiteFreeResolutionType.{u} := by
  intro R _ x hx
  let P := koszulResolution x hx
  exact ⟨P.π, augmentation_f_zero x, P.quasiIso, listComplex_finiteFree x,
    fun q hq => ModuleCat.isZero_iff_subsingleton.mpr (listComplex_vanish x q hq),
    ⟨orientation x⟩⟩

theorem emptyComplex : Specs.SchemeFoundations.RegularKoszulResolution.emptyComplexType.{u} := by
  intro R _
  have hz (q : ℕ) (hq : 0 < q) : IsZero ((listComplex ([] : List R)).X q) :=
    ModuleCat.isZero_iff_subsingleton.mpr (listComplex_vanish [] q hq)
  let e : (listComplex ([] : List R)).X 0 ≅ ModuleCat.of R R :=
    (exteriorPower.zeroEquiv R (Fin 0 → R)).toModuleIso
  let f := (ChainComplex.toSingle₀Equiv _ _).symm
    ⟨e.hom, (hz 1 (by decide)).eq_of_src _ _⟩
  let (q : ℕ) : IsIso (f.f q) := by
    cases q with
    | zero =>
      change IsIso (((ChainComplex.toSingle₀Equiv _ _).symm ⟨e.hom, _⟩).f 0)
      rw [ChainComplex.toSingle₀Equiv_symm_apply_f_zero]
      exact e.isIso_hom
    | succ q =>
      exact (hz (q + 1) (Nat.succ_pos q)).isIso
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0
          (ModuleCat.of R R) (q + 1) (Nat.succ_ne_zero q)) _
  have := HomologicalComplex.Hom.isIso_of_components f
  exact ⟨asIso f⟩

theorem emptyCoefficient :
    Specs.SchemeFoundations.RegularKoszulResolution.emptyCoefficientType.{u,v} := by
  intro R _ M _ _
  obtain ⟨h₀, h, _⟩ := emptyComplex_description (R := R) M
  exact ⟨h₀, fun q hq => ModuleCat.isZero_iff_subsingleton.mpr (h q hq)⟩

theorem homologyTor : Specs.SchemeFoundations.RegularKoszulResolution.homologyTorType.{u,v} := by
  intro R _ x hx q
  exact ⟨homologyTorIso x hx q⟩

theorem homologyTorAt :
    Specs.SchemeFoundations.RegularKoszulResolution.homologyTorAtType.{u,v} := by
  intro R _ M _ _ x hx q
  exact ⟨homologyTorIsoAt M x hx q⟩

theorem ordinaryTor : Specs.SchemeFoundations.RegularKoszulResolution.ordinaryTorType.{u} := by
  intro R _ I M q
  let e : tensorCoefficient M ≅ (MonoidalCategory.tensoringRight (ModuleCat.{u} R)).obj M :=
    NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)
  let Q := ModuleCat.of R (R ⧸ I)
  change Nonempty (((tensorCoefficient M).leftDerived q).obj Q ≅
    (((MonoidalCategory.tensoringRight (ModuleCat.{u} R)).obj M).leftDerived q).obj Q)
  refine ⟨{
    hom := (NatTrans.leftDerived e.hom q).app _
    inv := (NatTrans.leftDerived e.inv q).app _
    hom_inv_id := by rw [← NatTrans.comp_app, ← NatTrans.leftDerived_comp]; simp
    inv_hom_id := by rw [← NatTrans.comp_app, ← NatTrans.leftDerived_comp]; simp
  }⟩

theorem torAboveLength :
    Specs.SchemeFoundations.RegularKoszulResolution.torAboveLengthType.{u,v} := by
  intro R _ M _ _ x hx q hq
  have hz : IsZero ((coefficientComplex M x).X q) :=
    ModuleCat.isZero_iff_subsingleton.mpr (coefficientComplex_vanish M x q hq)
  exact (HomologicalComplex.ExactAt.of_isZero hz).isZero_homology.of_iso
    (homologyTorIsoAt M x hx q).symm

theorem coefficientAcyclicity :
    Specs.SchemeFoundations.RegularKoszulResolution.coefficientAcyclicityType.{u,v} := by
  intro R _ M _ _ x hx q hq
  exact ModuleCat.isZero_iff_subsingleton.mpr (weaklyRegular_acyclic M x hx q hq)

theorem regularTorVanish :
    Specs.SchemeFoundations.RegularKoszulResolution.regularTorVanishType.{u,v} :=
  regular_tor_vanish

theorem signedDuality : Specs.SchemeFoundations.RegularKoszulResolution.signedDualityType.{u,v} := by
  intro R _ M _ _ x
  exact ⟨signed_self_duality M x, cochain_differential M x,
    fun q hq => ModuleCat.isZero_iff_subsingleton.mpr (cochain_bounded M x q hq)⟩

theorem cohomologyExt :
    Specs.SchemeFoundations.RegularKoszulResolution.cohomologyExtType.{u,v} := by
  intro R _ M _ _ x hx q
  exact ⟨cohomologyExtIso M x hx q⟩

theorem dualCohomology :
    Specs.SchemeFoundations.RegularKoszulResolution.dualCohomologyType.{u,v} := by
  intro R _ M _ _ x hx
  constructor
  · intro q hq
    by_cases h : q ≤ x.length
    · have hp : 0 < x.length - q := by omega
      have hz : IsZero (homology M x (x.length - q)) := coefficientAcyclicity M x hx _ hp
      exact hz.of_iso (cohomologyDualityEquiv M x q (x.length - q) (by omega)).toModuleIso
    · exact ModuleCat.isZero_iff_subsingleton.mpr (cohomology_vanish M x q (by omega))
  · let e := (untwistCoefficients M x).symm
    have he : (listSubmodule M x).map e.toLinearMap =
        listSubmodule (M ⊗[R] Module.Dual R (determinantLine x)) x := by
      simp only [listSubmodule, Submodule.map_smul'', Submodule.map_top,
        LinearMap.range_eq_top.mpr e.surjective]
    exact ⟨(cohomologyDualityEquiv M x x.length 0 (Nat.add_zero _)).trans
      ((homologyZeroEquiv M x).trans (Submodule.Quotient.equiv _ _ e he))⟩

theorem generatorLift :
    Specs.SchemeFoundations.RegularKoszulResolution.generatorLiftType.{u} := by
  intro R _ x y e
  apply redundant_lift y x
  intro a ha
  rw [← e]
  exact Ideal.subset_span ha

theorem generatorChange :
    Specs.SchemeFoundations.RegularKoszulResolution.generatorChangeType.{u,v} := by
  intro R _ M _ _ x y e φ hφ
  let f : listComplex x ⟶ listComplex y := chainMap (listForm x) (listForm y) φ hφ
  let g : cochainComplex M y ⟶ cochainComplex M x :=
    (HomologicalComplex.unopFunctor _ _).map
      (Quiver.Hom.op (((homCoefficient M).rightOp.mapHomologicalComplex _).map f))
  refine ⟨f, g, fun q => rfl, ?_, fun q h => rfl⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change (listIdeal y).mkQ (exteriorPower.zeroEquiv R _ (exteriorPower.map 0 φ z)) =
    (Submodule.quotEquivOfEq _ _ e) ((listIdeal x).mkQ (exteriorPower.zeroEquiv R _ z))
  have hz : exteriorPower.zeroEquiv R _ (exteriorPower.map 0 φ z) =
      exteriorPower.zeroEquiv R _ z :=
    LinearMap.congr_fun (exteriorPower.zeroEquiv_naturality φ) z
  exact (congrArg (listIdeal y).mkQ hz).trans
    (Submodule.quotEquivOfEq_mk _ _ e _).symm

end SchemeFoundations.RegularKoszulResolution
