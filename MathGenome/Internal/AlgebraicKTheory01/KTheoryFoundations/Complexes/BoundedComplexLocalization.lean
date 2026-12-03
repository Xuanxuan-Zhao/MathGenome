import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Complexes.BoundedComplexLocalization
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Complexes.BoundedExactComplexes
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.SConstruction
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Complexes.RelativeFlagFibers
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BarDelooping
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Complexes.LocalizationRelativeInclusion
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Complexes.LocalizationSGrid
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.ConnectiveSpectrum
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Batteries.Tactic.OpenPrivate

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial Topology unitInterval ZeroObject
open KTheoryFoundations.Specs.BoundedComplexLocalization
open KTheoryFoundations.Waldhausen.ConnectiveSpectrumSpec
open KTheoryFoundations.TopologyModelSpec

universe u u' v'

namespace KTheoryFoundations.BoundedComplexes

local notation "Exact" => _root_.Specs.KTheoryFoundations.Waldhausen.isExact

section ComparisonFunctors

variable {E : Type u} [Category.{u} E] [Preadditive E] [HasFiniteBiproducts E]
  {A : Type u'} [Category.{v'} A] [Abelian A] {D : ExactStructure E} {i : E ⥤ A}
  [i.Additive]


open private cofibrations_from_zero from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Complexes.BoundedExactComplexes

private def chosenComplexZero (acyclic : Bool) : Complexes i none acyclic :=
  ⟨0, support_of_isZero (isZero_zero _),
    fun _ => HomologicalComplex.acyclic_of_isZero _ ((ambient i).map_isZero (isZero_zero _))⟩

private theorem chosenComplexZero_isZero (acyclic : Bool) :
    IsZero (chosenComplexZero (i := i) acyclic) :=
  IsZero.of_full_of_faithful_of_isZero (objects i none acyclic).ι _ (isZero_zero _)

private def withComplexZero {acyclic : Bool} (h : Embedding D i) [i.Full] [i.Faithful]
    (W : Waldhausen.WaldhausenStructure (Complexes i none acyclic))
    (hcof : W.cofibrations = cofibrations D) :
    Waldhausen.WaldhausenStructure (Complexes i none acyclic) :=
  { W with
    zero := chosenComplexZero acyclic
    zeroIsZero := chosenComplexZero_isZero acyclic
    cofibration_from_zero := fun _ f => by
      rw [hcof]
      exact cofibrations_from_zero h (chosenComplexZero_isZero acyclic) f }

local notation "isoModel" => fun h a =>
  withComplexZero h (waldhausenIso (window := none) (acyclic := a) h) rfl
local notation "quasiIsoModel" => fun h a =>
  withComplexZero h (waldhausenQuasiIso (window := none) (acyclic := a) h) rfl

/-- Enlarging the weak equivalences leaves exactness of the identity functor. -/
private theorem changeWeakEquivalences_exact (h : Embedding D i) [i.Full] [i.Faithful] (acyclic : Bool) :
    Exact (isoModel h acyclic) (quasiIsoModel h acyclic) (𝟭 _) := by
  refine ⟨chosenComplexZero_isZero acyclic, ?_, ?_, ?_⟩
  · intro U V f hf
    exact hf
  · intro U V f hf
    exact (quasiIsoModel h acyclic).isomorphisms_le_weakEquivalences f hf
  · intro U V X P f g j k hf H
    exact H

private theorem acyclicInclusion_map_pushout (h : Embedding D i) [i.Full] [i.Faithful]
    {V W X P : BoundedAcyclic i} {f : V ⟶ W} {g : V ⟶ X} {j : W ⟶ P} {k : X ⟶ P}
    (hf : cofibrations D f) (H : IsPushout f g j k) :
    IsPushout ((acyclicInclusion i).map f) ((acyclicInclusion i).map g)
      ((acyclicInclusion i).map j) ((acyclicInclusion i).map k) := by
  apply IsPushout.of_map_of_faithful (inclusion i none false)
  exact map_pushout (acyclic := true) h H hf

private theorem acyclicInclusion_iso_exact (h : Embedding D i) [i.Full] [i.Faithful] :
    Exact (isoModel h true) (isoModel h false) (acyclicInclusion i) := by
  refine ⟨chosenComplexZero_isZero false, ?_, ?_, ?_⟩
  · intro U V f hf
    exact hf
  · intro U V f hf
    have : IsIso f := hf
    exact (acyclicInclusion i).map_isIso f
  · intro U V X P f g j k hf H
    exact acyclicInclusion_map_pushout h hf H

private theorem acyclicInclusion_quasiIso_exact (h : Embedding D i) [i.Full] [i.Faithful] :
    Exact (quasiIsoModel h true) (quasiIsoModel h false) (acyclicInclusion i) := by
  refine ⟨chosenComplexZero_isZero false, ?_, ?_, ?_⟩
  · intro U V f hf
    exact hf
  · intro U V f hf
    exact hf
  · intro U V X P f g j k hf H
    exact acyclicInclusion_map_pushout h hf H

/-- The comparison of weak equivalences commutes with the full acyclic inclusion
already on Waldhausen categories with their specified zero objects. -/
def localizationComplexSquare (h : Embedding D i) : ComplexSquare i D := by
  letI := h.full
  letI := h.faithful
  exact
    { acyclicIso := isoModel h true
      boundedIso := isoModel h false
      acyclicQuasiIso := quasiIsoModel h true
      boundedQuasiIso := quasiIsoModel h false
      acyclicIso_cof := rfl
      boundedIso_cof := rfl
      acyclicQuasiIso_cof := rfl
      boundedQuasiIso_cof := rfl
      acyclicIso_weak := rfl
      boundedIso_weak := rfl
      acyclicQuasiIso_weak := rfl
      boundedQuasiIso_weak := rfl
      top := ⟨acyclicInclusion i, acyclicInclusion_iso_exact h, rfl⟩
      bottom := ⟨acyclicInclusion i, acyclicInclusion_quasiIso_exact h, rfl⟩
      left := ⟨𝟭 _, changeWeakEquivalences_exact h true, rfl⟩
      right := ⟨𝟭 _, changeWeakEquivalences_exact h false, rfl⟩
      top_functor := rfl
      bottom_functor := rfl
      left_functor := rfl
      right_functor := rfl }

theorem localizationComplexSquare_comm (Q : ComplexSquare i D) :
    Q.top ≫ Q.right = Q.left ≫ Q.bottom := by
  apply StrictExact.ext_functor
  change Q.top.functor ⋙ Q.right.functor = Q.left.functor ⋙ Q.bottom.functor
  rw [Q.top_functor, Q.right_functor, Q.left_functor, Q.bottom_functor,
    Functor.comp_id, Functor.id_comp]

end ComparisonFunctors

section SpectrumMaps

variable [RelativeSModels.{u}]

private theorem localizationSpectrumMap_comp (S : WaldhausenSpectrumStructure.{u})
    {X Y Z : WaldhausenCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    waldhausenSpectrumMap S (f ≫ g) =
      waldhausenSpectrumMap S f ≫ waldhausenSpectrumMap S g := by
  apply OmegaSpectrum.Hom.ext_level
  intro r
  ext x
  cases r with
  | zero => exact Waldhausen.KMapStrict_comp f.exactness g.exactness f.zero g.zero x
  | succ r =>
    change ((iteratedRealization (r + 1)).map (f ≫ g)) x =
      ((iteratedRealization (r + 1)).map g) (((iteratedRealization (r + 1)).map f) x)
    rw [Functor.map_comp]
    rfl

/-- All localization maps commute with the same spectrum structure maps. -/
theorem localizationSpectrumSquare_comm (S : WaldhausenSpectrumStructure.{u})
    {E : Type u} [Category.{u} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : Type u'} [Category.{v'} A] [Abelian A] {D : ExactStructure E} {i : E ⥤ A}
    [i.Additive] (Q : ComplexSquare i D) :
    waldhausenSpectrumMap S Q.top ≫ waldhausenSpectrumMap S Q.right =
      waldhausenSpectrumMap S Q.left ≫ waldhausenSpectrumMap S Q.bottom := by
  rw [← localizationSpectrumMap_comp, ← localizationSpectrumMap_comp,
    localizationComplexSquare_comm]

end SpectrumMaps

section AcyclicRealizations

open Waldhausen.SConstructionSpec (S zeroFlag wS realizedS realizedBasepoint KSpace KBasepoint)
open private weak_of_contractible from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.QuillenA

/-- The zero object is initial in the wide weak category whenever every
morphism is weak. -/
private def weakZeroInitial {X : WaldhausenCat.{u}}
    (h : ∀ ⦃U V : X.carrier⦄ (f : U ⟶ V), X.waldhausen.weakEquivalences f) :
    IsInitial (⟨X.waldhausen.zero⟩ : weakCategory X) :=
  IsInitial.ofUniqueHom
    (fun Y => ⟨X.waldhausen.zeroIsZero.to_ Y.obj, h _⟩)
    (fun _ _f => WideSubcategory.hom_ext _ (X.waldhausen.zeroIsZero.eq_of_src _ _))

private abbrev pointSSet : SSet.{u} := Δ[0]

private theorem pointRealization_subsingleton : Subsingleton (realization.obj pointSSet.{u}) :=
  (TopCat.homeoOfIso (SSet.toTopSimplex.app ⦋0⦌)).injective.subsingleton

private def rowCollapse (B : SimplexCategoryᵒᵖ ⥤ SSet.{u}) :
    B ⟶ (Functor.const _).obj pointSSet.{u} :=
  ⟨fun n => SSet.stdSimplex.isTerminalObj₀.from (B.obj n),
    fun _ _ _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩

private def diagonalConstantPoint :
    bisimplicialDiagonal.obj (Functor.uncurry.obj
      ((Functor.const SimplexCategoryᵒᵖ).obj pointSSet.{u})) ≅ pointSSet.{u} :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro m n α
    change pointSSet.map α ≫ 𝟙 _ = 𝟙 _ ≫ pointSSet.map α
    simp)

private theorem collapseDiagonal_weak (B : SimplexCategoryᵒᵖ ⥤ SSet.{u})
    (h : ∀ n, IsWeakEquivalence (realization.map
      (SSet.stdSimplex.isTerminalObj₀.from (B.obj n))).hom) :
    IsWeakEquivalence (realization.map (SSet.stdSimplex.isTerminalObj₀.from
      (bisimplicialDiagonal.obj (Functor.uncurry.obj B)))).hom := by
  let p := bisimplicialDiagonal.map (Functor.uncurry.map (rowCollapse B))
  have hp : IsWeakEquivalence (realization.map p).hom := by
    apply Topology.bisimplicialWeakEquivalence _ (Or.inl ?_)
    intro n
    let eB := (Functor.currying.unitIso.app B).app n
    let eC := (Functor.currying.unitIso.app ((Functor.const SimplexCategoryᵒᵖ).obj
      pointSSet.{u})).app n
    let r := ((Functor.uncurry ⋙ Functor.curry).map (rowCollapse B)).app n
    change IsWeakEquivalence (realization.map r).hom
    have hc : eB.hom ≫ r = (rowCollapse B).app n ≫ eC.hom :=
      (NatTrans.congr_app (Functor.currying.unitIso.hom.naturality (rowCollapse B)) n).symm
    have hr : r = eB.inv ≫ (rowCollapse B).app n ≫ eC.hom := by
      rw [← hc, Iso.inv_hom_id_assoc]
    rw [hr, Functor.map_comp, Functor.map_comp]
    apply (Topology.whiteheadCompatibility _).2
    refine P202.Topology.weakHomotopyEquivalence_comp _ _ ?_ ?_
    · exact P202.Topology.homeomorph_weakHomotopyEquivalence
        (TopCat.homeoOfIso (realization.mapIso eB.symm))
    refine P202.Topology.weakHomotopyEquivalence_comp _ _ ((Topology.whiteheadCompatibility _).1 (h n)) ?_
    exact P202.Topology.homeomorph_weakHomotopyEquivalence
      (TopCat.homeoOfIso (realization.mapIso eC))
  let e := TopCat.homeoOfIso (realization.mapIso diagonalConstantPoint.{u})
  have he : IsWeakEquivalence (⟨e, e.continuous⟩ : C(_, _)) :=
    (Topology.whiteheadCompatibility _).2 (P202.Topology.homeomorph_weakHomotopyEquivalence e)
  have hp' : p ≫ diagonalConstantPoint.hom = SSet.stdSimplex.isTerminalObj₀.from _ :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [← hp', realization.map_comp]
  exact (Topology.whiteheadCompatibility _).2
    (P202.Topology.weakHomotopyEquivalence_comp _ _
      ((Topology.whiteheadCompatibility _).1 hp) ((Topology.whiteheadCompatibility _).1 he))

private def pointedContractionOfCollapse {X : SSet.{u}} (x : X _⦋0⦌)
    (h : IsWeakEquivalence (realization.map (SSet.stdSimplex.isTerminalObj₀.from X)).hom) :
    (ContinuousMap.id (realization.obj X)).HomotopyRel
      (ContinuousMap.const _ (vertex x)) {vertex x} := by
  let f := SSet.stdSimplex.isTerminalObj₀.from X
  let y := f.app _ x
  let e := (Topology.realizedPointedWhitehead f x y rfl h).choose
  have hf : e.backward.map.comp e.forward.map = ContinuousMap.const _ (vertex x) := by
    ext p
    have := pointRealization_subsingleton.{u}
    have hy : e.forward.map p = vertex y := Subsingleton.elim _ _
    change e.backward.map (e.forward.map p) = vertex x
    rw [hy]
    exact e.backward.point
  have H : (e.backward.map.comp e.forward.map).HomotopyRel (ContinuousMap.id _) {vertex x} :=
    e.left
  exact (hf ▸ H).symm

variable [RelativeSModels.{u}]

private theorem iteratedCollapse_weak (r : ℕ) (X : WaldhausenCat.{u})
    (h : ∀ ⦃U V : X.carrier⦄ (f : U ⟶ V), X.waldhausen.weakEquivalences f) :
    IsWeakEquivalence (realization.map
      (SSet.stdSimplex.isTerminalObj₀.from ((iteratedNerve r).obj X))).hom := by
  induction r generalizing X with
  | zero =>
    change IsWeakEquivalence (realization.map
      (SSet.stdSimplex.isTerminalObj₀.from (nerve (weakCategory X)))).hom
    let : ContractibleSpace (realization.obj (nerve (weakCategory X))) :=
      (contractible_iff_id_nullhomotopic _).mpr
        ⟨_, Topology.classifyingInitialContraction (weakZeroInitial h)⟩
    let := pointRealization_subsingleton.{u}
    let : Nonempty (realization.obj pointSSet.{u}) :=
      ⟨vertex ((SSet.stdSimplex.isTerminalObj₀.from (nerve (weakCategory X))).app _
        (ComposableArrows.mk₀ ⟨X.waldhausen.zero⟩))⟩
    exact weak_of_contractible _
  | succ r ih =>
    apply collapseDiagonal_weak ((iteratedRows r).obj X)
    intro n
    exact ih ((sLevel n.unop.len).obj X) (by intro U V f p; exact h (f.hom.app p))

/-- Every positive iterated realization of the acyclic quasi-isomorphism model
contracts at its all-zero vertex. -/
def positiveAcyclicContraction (r : ℕ) (X : WaldhausenCat.{u})
    (h : ∀ ⦃U V : X.carrier⦄ (f : U ⟶ V), X.waldhausen.weakEquivalences f) :
    (ContinuousMap.id (spectrumSpace X (r + 1))).HomotopyRel
      (ContinuousMap.const _ (spectrumBasepoint X (r + 1))) {spectrumBasepoint X (r + 1)} :=
  pointedContractionOfCollapse (chosenVertex (r + 1) X) (iteratedCollapse_weak (r + 1) X h)

/-- The looped degree-zero model contracts through based maps. -/
def acyclicKContraction (X : WaldhausenCat.{u})
    (h : ∀ ⦃U V : X.carrier⦄ (f : U ⟶ V), X.waldhausen.weakEquivalences f) :
    (ContinuousMap.id (KSpace X.waldhausen)).HomotopyRel
      (ContinuousMap.const _ (KBasepoint X.waldhausen)) {KBasepoint X.waldhausen} := by
  let z := realizedBasepoint X.waldhausen
  let H := positiveAcyclicContraction 0 X h
  let a : BasedMap z z := ⟨ContinuousMap.id _, rfl⟩
  let b : BasedMap z z := ⟨ContinuousMap.const _ z, rfl⟩
  have H' : a.map.HomotopyRel b.map {z} := H
  have ha : (loopMap a).map = ContinuousMap.id _ := by
    ext p t
    rfl
  have hb : (loopMap b).map = ContinuousMap.const _ (KBasepoint X.waldhausen) := by
    ext p t
    rfl
  have Hloop := Waldhausen.loopHomotopy H'
  rw [ha, hb] at Hloop
  exact Hloop

/-- In the acyclic category every map is a quasi-isomorphism. The resulting
zero spectrum has contractible levels, including its K-space. -/
theorem localizationAcyclicContractible
    {E : Type u} [Category.{u} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : Type u'} [Category.{v'} A] [Abelian A] {D : ExactStructure E} {i : E ⥤ A}
    [i.Additive] (Q : ComplexSquare i D) (r : ℕ) :
    ContractibleSpace (spectrumSpace (WaldhausenCat.of Q.acyclicQuasiIso) r) := by
  let X := WaldhausenCat.of Q.acyclicQuasiIso
  have h : ∀ ⦃U V : X.carrier⦄ (f : U ⟶ V), X.waldhausen.weakEquivalences f := by
    intro U V f
    change Q.acyclicQuasiIso.weakEquivalences f
    rw [Q.acyclicQuasiIso_weak]
    exact weakEquivalence_of_acyclic f
  apply (contractible_iff_id_nullhomotopic _).2
  refine ⟨spectrumBasepoint X r, ?_⟩
  cases r with
  | zero => exact ⟨(acyclicKContraction X h).toHomotopy⟩
  | succ r => exact ⟨(positiveAcyclicContraction r X h).toHomotopy⟩

end AcyclicRealizations

section RealizedRelativeFlags

open Specs.RelativeFlagFibers (RelativeModels VerticalConstruction VerticalFibers)
open HomotopyColimitSpec (realizeSimplicialSpace realizedStageInclusion realizedStageFiberMap)

set_option backward.isDefEq.respectTransparency false in
/-- The level-zero constant flags identify the homotopy fiber of the
ordinarily realized quotient flag projection at the zero flag. -/
theorem realizedConstantFlagFiber
    {V : Type u} [Category.{u} V] [Preadditive V] [HasFiniteBiproducts V]
    {B : ExactStructureData V} {U : ObjectProperty V}
    (R : RelativeModels B U) (L : VerticalConstruction.{u}) (k : ℕ)
    (h : VerticalFibers R L k) :
    let source := R.relative ⋙ L.nerve k ⋙ realization
    let target := R.quotients ⋙ L.nerve k ⋙ realization
    let q : source ⟶ target := Functor.whiskerRight R.projection (L.space k)
    let z := realizedStageInclusion target ⦋0⦌ (L.basepoint k (R.quotients.obj (op ⦋0⦌)))
    ∃ c : C((L.space k).obj (Specs.RelativeFlagFibers.WaldhausenCat.of R.ambient),
      HomotopyFiber (realizeSimplicialSpace.map q).hom z),
      IsWeakEquivalence c ∧ ∀ x,
      (c x).val.1 = realizedStageInclusion source ⦋0⦌
        ((L.space k).map (R.constants.app (op ⦋0⦌)) x) ∧
      (c x).val.2 = ContinuousMap.const I z := by
  let T := L.space k
  let q₀ := Functor.whiskerRight R.projection (L.nerve k)
  let q := Functor.whiskerRight q₀ realization
  let n := (⦋0⦌ : SimplexCategory)
  let z := L.basepoint k (R.quotients.obj (op n))
  obtain ⟨c, hc, hweak, htrans⟩ := h
  have hcart : CoherentDiagramRestrictionSpec.HasCartesianTransitions.{u,0,0} q := by
    intro m n α y
    obtain ⟨e, he, _⟩ := htrans α
    exact he y
  let d := realizedStageFiberMap q n z
  have hd : IsWeakEquivalence d := Topology.realizedFiberComparison q₀ hcart n z
  refine ⟨d.comp (c (op n)), ?_, ?_⟩
  · exact (Topology.whiteheadCompatibility _).2
      (P202.Topology.weakHomotopyEquivalence_comp _ _
        ((Topology.whiteheadCompatibility _).1 (hweak (op n)).2)
        ((Topology.whiteheadCompatibility _).1 hd))
  · intro x
    refine ⟨congrArg (realizedStageInclusion (R.relative ⋙ T) n) (hc (op n) x).1, ?_⟩
    ext t
    exact congrArg (realizedStageInclusion (R.quotients ⋙ T) n)
      (DFunLike.congr_fun (hc (op n) x).2 t)

end RealizedRelativeFlags

section ContractibleCorner

open private PathPullback pathPullbackFamily fiberAt fiberAt_weakEquivalence
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.QuasifibrationExcision

/-- A cartesian square with a based contraction of the lower left corner
identifies its upper left corner with the homotopy fiber. The homotopy
in the comparison is the specified contraction followed by the bottom map. -/
theorem fiberComparison_weak_of_squareComparison
    {P X T Y : TopCat.{u}}
    (a : C(P, X)) (b : C(P, T)) (f : C(X, Y)) (g : C(T, Y))
    (h : ∀ p, f (a p) = g (b p)) (t₀ : T)
    (H : (ContinuousMap.id T).HomotopyRel (ContinuousMap.const T t₀) {t₀})
    (hw : IsWeakEquivalence (squareComparison a b f g h)) :
    IsWeakEquivalence (fiberComparison a b f g h t₀ H) := by
  let S := PathPullbackSpec.subspace (TopCat.ofHom f) (TopCat.ofHom g)
  let e : S ≃ₜ PathPullback f g :=
    { toFun := fun z => ⟨(z.val.2.1, z.val.1, z.val.2.2), z.property⟩
      invFun := fun z => ⟨(z.val.2.1, z.val.1, z.val.2.2), z.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).prodMk
        (continuous_subtype_val.fst.prodMk (continuous_subtype_val.snd.snd))).subtype_mk _
      continuous_invFun := ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).prodMk
        (continuous_subtype_val.fst.prodMk (continuous_subtype_val.snd.snd))).subtype_mk _ }
  let c := fiberComparison a b f g h t₀ H
  let j := fiberAt f g t₀
  let s : C(P, PathPullback f g) := (e : C(S, PathPullback f g)).comp (squareComparison a b f g h)
  have hj : IsWeakEquivalence j := fiberAt_weakEquivalence f g t₀ H.toHomotopy
    (fun t => H.eq_fst t (Set.mem_singleton t₀))
  have hs : IsWeakEquivalence s := (Topology.whiteheadCompatibility s).2
    (P202.Topology.weakHomotopyEquivalence_comp _ _
      ((Topology.whiteheadCompatibility _).1 hw) (P202.Topology.homeomorph_weakHomotopyEquivalence e))
  let τ : C(I × P, T) := ⟨fun q => H (q.1, b q.2), by fun_prop⟩
  let κ : C((I × P) × I, Y) := ⟨fun q => g (H (q.1.1 * q.2, b q.1.2)), by fun_prop⟩
  let K := pathPullbackFamily τ (a.comp ContinuousMap.snd) κ.curry
    (fun q => by
      change g (H (q.1 * 0, b q.2)) = f (a q.2)
      rw [mul_zero, H.apply_zero]
      exact (h _).symm)
    (fun q => by
      change g (H (q.1 * 1, b q.2)) = g (H (q.1, b q.2))
      rw [mul_one])
  have ht : s.Homotopic (j.comp c) := by
    refine ⟨⟨K, ?_, ?_⟩⟩
    · intro p
      apply Subtype.ext
      refine Prod.ext (H.apply_zero _) (Prod.ext rfl (ContinuousMap.ext fun t => ?_))
      change g (H (0 * t, b p)) = f (a p)
      rw [zero_mul, H.apply_zero]
      exact (h p).symm
    · intro p
      apply Subtype.ext
      refine Prod.ext (H.apply_one _) (Prod.ext rfl (ContinuousMap.ext fun t => ?_))
      change g (H (1 * t, b p)) = g (H (t, b p))
      rw [one_mul]
  apply (Topology.whiteheadCompatibility c).2
  apply P202.Topology.weakHomotopyEquivalence_of_comp c j
  · exact (Topology.whiteheadCompatibility j).1 hj
  · exact P202.Topology.weakHomotopyEquivalence_of_homotopic ht
      ((Topology.whiteheadCompatibility s).1 hs)

end ContractibleCorner

section VerticalModel

open Waldhausen (WaldhausenStructure sWaldhausen)
open Specs.RelativeFlagFibers (VerticalConstruction)

private theorem WaldhausenStructure.eq_of_data {C : Type u} [Category.{u} C]
    {W V : WaldhausenStructure C} (zero : W.zero = V.zero)
    (cof : W.cofibrations = V.cofibrations) (weak : W.weakEquivalences = V.weakEquivalences) :
    W = V := by
  cases W
  cases V
  cases zero
  cases cof
  cases weak
  rfl

variable [M : RelativeSModels.{u}]

/-- The vertical SC08 and spectrum SC07 models use the same chosen-zero
relative Waldhausen structures. -/
theorem relativeStructure_eq_sWaldhausen {C : Type u} [Category.{u} C]
    (W : WaldhausenStructure C) (n : ℕ) :
    relativeStructure W n = sWaldhausen W n :=
  WaldhausenStructure.eq_of_data rfl rfl rfl

private def toSpectrumWaldhausen : Specs.RelativeFlagFibers.WaldhausenCat.{u} ⥤ WaldhausenCat.{u} where
  obj X := WaldhausenCat.of X.structureData
  map f := ⟨f.val, f.property.1, f.property.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private def spectrumVerticalConstruction : VerticalConstruction.{u} where
  stage X n := relativeStructure X.structureData n
  relative _ _ := ⟨rfl, rfl, rfl⟩
  restrictExact X {_ _} α := M.restrictExact X.structureData α _ _ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
  mapExact f n := mapS_exact f.property.1 f.property.2 n

private theorem spectrumVerticalConstruction_eq :
    spectrumVerticalConstruction = RelativeFlagFibers.verticalConstruction.{u} := by
  have e : spectrumVerticalConstruction.stage =
      RelativeFlagFibers.verticalConstruction.{u}.stage :=
    funext fun X => funext fun n => relativeStructure_eq_sWaldhausen X.structureData n
  cases h : spectrumVerticalConstruction
  cases h' : RelativeFlagFibers.verticalConstruction.{u}
  rw [h, h'] at e
  cases e
  rfl

/-- The realization functor in SC08 agrees with the connective spectrum's
positive-level iterated realization, also on the exact functors. -/
theorem verticalNerve_eq_iteratedNerve (r : ℕ) :
    RelativeFlagFibers.verticalConstruction.{u}.nerve r =
      toSpectrumWaldhausen ⋙ iteratedNerve r := by
  rw [← spectrumVerticalConstruction_eq]
  induction r with
  | zero => rfl
  | succ r ih =>
    change spectrumVerticalConstruction.simplicial ⋙
        (Functor.whiskeringRight _ _ _).obj (spectrumVerticalConstruction.nerve r) ⋙
        Functor.uncurry ⋙ bisimplicialDiagonal =
      toSpectrumWaldhausen ⋙ sRows (iteratedNerve r) ⋙
        Functor.uncurry ⋙ bisimplicialDiagonal
    rw [ih]
    rfl

end VerticalModel


section LocalizationAssembly

variable [RelativeSModels.{u}]
variable {E : Type u} [Category.{u} E] [Preadditive E] [HasFiniteBiproducts E]
  {A : Type u'} [Category.{v'} A] [Abelian A] {D : ExactStructure E} {i : E ⥤ A} [i.Additive]

set_option maxHeartbeats 600000 in
/-- Once the path pullback comparisons are weak equivalences, the contraction
of the acyclic quasi-isomorphism model gives the specified K-space fiber map. -/
theorem localizationSquare_of_levelPullbacks (Q : ComplexSquare i D)
    (S : WaldhausenSpectrumStructure.{u})
    (h : ∀ r,
      let a := waldhausenSpectrumMap S Q.top
      let b := waldhausenSpectrumMap S Q.left
      let f := waldhausenSpectrumMap S Q.right
      let g := waldhausenSpectrumMap S Q.bottom
      IsWeakEquivalence (squareComparison (a.level r).map (b.level r).map
        (f.level r).map (g.level r).map
        (fun p => congrArg (fun k => (OmegaSpectrum.Hom.level k r).map p)
          (localizationSpectrumSquare_comm S Q)))) :
    LocalizationSquare Q S := by
  let X := WaldhausenCat.of Q.acyclicQuasiIso
  have hX : ∀ ⦃U V : X.carrier⦄ (f : U ⟶ V), X.waldhausen.weakEquivalences f := by
    intro U V f
    change Q.acyclicQuasiIso.weakEquivalences f
    rw [Q.acyclicQuasiIso_weak]
    exact weakEquivalence_of_acyclic f
  unfold LocalizationSquare
  dsimp only
  refine ⟨localizationSpectrumSquare_comm S Q, localizationAcyclicContractible Q, h,
    acyclicKContraction X hX, ?_⟩
  let a := waldhausenSpectrumMap S Q.top
  let b := waldhausenSpectrumMap S Q.left
  let f := waldhausenSpectrumMap S Q.right
  let g := waldhausenSpectrumMap S Q.bottom
  exact fiberComparison_weak_of_squareComparison (a.level 0).map (b.level 0).map
    (f.level 0).map (g.level 0).map _ _ (acyclicKContraction X hX) (h 0)

end LocalizationAssembly

section CommonBase

open private PathPullback pathPullbackFamily pullbackBase pullbackPoint pullbackPath
  pathFiberPath pathFiberFamily appendPathFamily weakEquivalence_of_homotopyEquiv
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.QuasifibrationExcision

set_option backward.isDefEq.respectTransparency false in
/-- Taking path fibers over one basepoint pulls back the map of total spaces.
The canonical comparison keeps the base path and inserts a constant path
between the two copies of the image in the target total space. -/
theorem commonBaseFiberSquare
    {T Y Z : TopCat.{u}} (p : C(T, Z)) (q : C(Y, Z)) (g : C(T, Y))
    (h : p = q.comp g) (z : Z) :
    let a := fiberMap g (ContinuousMap.id Z) (by simpa using h) z
    let b := fiberProjection p z
    let f := fiberProjection q z
    IsWeakEquivalence (squareComparison
      (P := TopCat.of (HomotopyFiber p z)) (X := TopCat.of (HomotopyFiber q z))
      a b f g (fun _ => rfl)) := by
  let R := HomotopyFiber p z
  let V := HomotopyFiber q z
  let f := fiberProjection q z
  let S := PathPullback f g
  let a : C(R, V) := fiberMap g (ContinuousMap.id Z) (by simpa using h) z
  let b := fiberProjection p z
  let δ := pullbackPath f g
  let x := pullbackPoint f g
  let base := pullbackBase f g
  let j : C(R, S) := pathPullbackFamily b a ⟨fun u => ContinuousMap.const I (g (b u)),
      ContinuousMap.continuous_const'.comp (g.continuous.comp b.continuous)⟩
    (fun _ => rfl) (fun _ => rfl)
  let rev {Z : Type u} [TopologicalSpace Z] : C(C(I, Z), C(I, Z)) :=
    ⟨fun θ => θ.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩,
      ContinuousMap.continuous_precomp _⟩
  let γ : C(S, C(I, Z)) := rev.comp ((pathFiberPath q z).comp x)
  let J : C(I × S, Z) := ⟨fun w => q (δ w.2 w.1), by fun_prop⟩
  obtain ⟨L, hL₀, hLs, hLt⟩ := appendPathFamily γ J (fun s => by
    change (x s).val.2 (unitInterval.symm 1) = q (δ s 0)
    rw [unitInterval.symm_one]
    exact (x s).property.1.trans (congrArg q s.property.1.symm))
  let newPath := rev.comp L
  let y : C(I × S, Y) := ⟨fun w => δ w.2 w.1, by fun_prop⟩
  have newPath_zero (s : S) : newPath (0, s) = (x s).val.2 := by
    ext t
    change L (0, s) (unitInterval.symm t) = (x s).val.2 t
    rw [hL₀]
    change (x s).val.2 (unitInterval.symm (unitInterval.symm t)) = _
    rw [unitInterval.symm_symm]
  have newPath_start (w : I × S) : newPath w 0 = q (y w) := by
    change L w (unitInterval.symm 0) = _
    rw [unitInterval.symm_zero]
    exact hLt w.1 w.2
  have newPath_end (w : I × S) : newPath w 1 = z := by
    change L w (unitInterval.symm 1) = _
    rw [unitInterval.symm_one, hLs]
    change (x w.2).val.2 (unitInterval.symm 0) = _
    rw [unitInterval.symm_zero]
    exact (x w.2).property.2
  let x' : C(I × S, V) := pathFiberFamily y newPath newPath_start newPath_end
  let δ' : C(I × S, C(I, Y)) :=
    (⟨fun w : (I × S) × I => δ w.1.2 (Set.Icc.convexComb w.1.1 (1 : I) w.2),
      (continuous_eval.comp
        ((δ.continuous.comp (continuous_snd.comp continuous_fst)).prodMk
          (Set.Icc.continuous_convexComb_prod.comp
            ((continuous_fst.comp continuous_fst).prodMk (continuous_const.prodMk continuous_snd)))))⟩ :
        C((I × S) × I, Y)).curry
  let K := pathPullbackFamily (f := f) (g := g) (base.comp ContinuousMap.snd) x' δ'
    (fun w => by change δ w.2 (Set.Icc.convexComb w.1 1 0) = δ w.2 w.1; rw [Set.Icc.convexComb_zero])
    (fun w => by
      change δ w.2 (Set.Icc.convexComb w.1 1 1) = g (base w.2)
      rw [Set.Icc.convexComb_one]
      exact w.2.property.2)
  let k : C(I × R, R) := pathFiberFamily (b.comp ContinuousMap.snd)
    (newPath.comp (ContinuousMap.fst.prodMk (j.comp ContinuousMap.snd)))
    (fun w => (newPath_start (w.1, j w.2)).trans (DFunLike.congr_fun h (b w.2)).symm)
    (fun w => newPath_end _)
  let r : C(S, R) := pathFiberFamily base
    (newPath.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id S)))
    (fun s => (newPath_start (1, s)).trans
      ((congrArg q s.property.2).trans (DFunLike.congr_fun h (base s)).symm))
    (fun s => newPath_end (1, s))
  have hleft : (ContinuousMap.id R).Homotopic (r.comp j) := by
    refine ⟨⟨k, ?_, fun _ => rfl⟩⟩
    intro u
    exact Subtype.ext (Prod.ext rfl (newPath_zero (j u)))
  have hright : (ContinuousMap.id S).Homotopic (j.comp r) := by
    refine ⟨⟨K, ?_, ?_⟩⟩
    · intro s
      refine Subtype.ext (Prod.ext rfl (Prod.ext (Subtype.ext ?_) (ContinuousMap.ext fun t => ?_)))
      · exact Prod.ext s.property.1 (newPath_zero s)
      · change δ s (Set.Icc.convexComb 0 1 t) = δ s t
        rw [Set.Icc.convexComb_zero_one]
    · intro s
      refine Subtype.ext (Prod.ext rfl (Prod.ext (Subtype.ext ?_) (ContinuousMap.ext fun t => ?_)))
      · exact Prod.ext s.property.2 rfl
      · change δ s (Set.Icc.convexComb 1 1 t) = g (base s)
        rw [Set.Icc.convexComb_eq]
        exact s.property.2
  have hw : IsWeakEquivalence j := weakEquivalence_of_homotopyEquiv ⟨j, r, hleft.symm, hright.symm⟩
  let e : S ≃ₜ PathPullbackSpec.subspace (TopCat.ofHom f) (TopCat.ofHom g) :=
    { toFun := fun s => ⟨(s.val.2.1, s.val.1, s.val.2.2), s.property⟩
      invFun := fun s => ⟨(s.val.2.1, s.val.1, s.val.2.2), s.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.snd.fst.prodMk
        (continuous_subtype_val.fst.prodMk continuous_subtype_val.snd.snd)).subtype_mk _
      continuous_invFun := (continuous_subtype_val.snd.fst.prodMk
        (continuous_subtype_val.fst.prodMk continuous_subtype_val.snd.snd)).subtype_mk _ }
  let F : C(S, PathPullbackSpec.subspace (TopCat.ofHom f) (TopCat.ofHom g)) := e
  change IsWeakEquivalence (F.comp j)
  exact (Topology.whiteheadCompatibility _).2 (P202.Topology.weakHomotopyEquivalence_comp _ _
    ((Topology.whiteheadCompatibility _).1 hw) (P202.Topology.homeomorph_weakHomotopyEquivalence e))

end CommonBase


section PullbackTransfer

open private compareKification from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BarDelooping
open private weakHomotopyEquivalence_of_precomp from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.HomotopyColimit

/-- The map of path pullbacks induced by a strictly commuting map of cospans. -/
def mapPathPullback {X T Y X' T' Y' : TopCat.{u}}
    {f : C(X, Y)} {g : C(T, Y)} {f' : C(X', Y')} {g' : C(T', Y')}
    (x : C(X, X')) (t : C(T, T')) (y : C(Y, Y'))
    (hf : y.comp f = f'.comp x) (hg : y.comp g = g'.comp t) :
    C(PathPullbackSpec.subspace (TopCat.ofHom f) (TopCat.ofHom g),
      PathPullbackSpec.subspace (TopCat.ofHom f') (TopCat.ofHom g')) :=
  ⟨fun p => ⟨(x p.val.1, t p.val.2.1, y.comp p.val.2.2),
    (congrArg y p.property.1).trans (DFunLike.congr_fun hf p.val.1),
    (congrArg y p.property.2).trans (DFunLike.congr_fun hg p.val.2.1)⟩,
    (((x.continuous.comp continuous_fst).prodMk
      ((t.continuous.comp continuous_snd.fst).prodMk
        (y.continuous_postcomp.comp continuous_snd.snd))).comp
          continuous_subtype_val).subtype_mk _⟩

/-- Weak equivalences on a cospan induce a weak equivalence of its path pullback. -/
theorem mapPathPullback_weak {X T Y X' T' Y' : TopCat.{u}}
    {f : C(X, Y)} {g : C(T, Y)} {f' : C(X', Y')} {g' : C(T', Y')}
    (x : C(X, X')) (t : C(T, T')) (y : C(Y, Y'))
    (hf : y.comp f = f'.comp x) (hg : y.comp g = g'.comp t)
    (hx : IsWeakEquivalence x) (ht : IsWeakEquivalence t) (hy : IsWeakEquivalence y) :
    IsWeakEquivalence (mapPathPullback x t y hf hg) := by
  let m := PathPullbackSpec.map (f := TopCat.ofHom f) (g := TopCat.ofHom g)
    (f' := TopCat.ofHom f') (g' := TopCat.ofHom g') (TopCat.ofHom x) (TopCat.ofHom t)
    (TopCat.ofHom y) (TopCat.hom_ext hf) (TopCat.hom_ext hg)
  apply compareKification _ m.hom (by ext p <;> rfl)
  apply (Topology.RelativeCubeLifting.weakEquivalence_iff_hasRelativeCubeLifting _).mpr
  exact Topology.PathPullback.map_hasRelativeCubeLifting _ _ _ _ _
    ((Topology.RelativeCubeLifting.weakEquivalence_iff_hasRelativeCubeLifting _).mp hx)
    ((Topology.RelativeCubeLifting.weakEquivalence_iff_hasRelativeCubeLifting _).mp ht)
    ((Topology.RelativeCubeLifting.weakEquivalence_iff_hasRelativeCubeLifting _).mp hy)

/-- Weak equivalences between commuting squares preserve and reflect the
path pullback comparison. -/
theorem squareComparison_weak_iff_of_weakEquivalences
    {P X T Y P' X' T' Y' : TopCat.{u}}
    {a : C(P, X)} {b : C(P, T)} {f : C(X, Y)} {g : C(T, Y)}
    {a' : C(P', X')} {b' : C(P', T')} {f' : C(X', Y')} {g' : C(T', Y')}
    (h : ∀ p, f (a p) = g (b p)) (h' : ∀ p, f' (a' p) = g' (b' p))
    (p : C(P, P')) (x : C(X, X')) (t : C(T, T')) (y : C(Y, Y'))
    (ha : x.comp a = a'.comp p) (hb : t.comp b = b'.comp p)
    (hf : y.comp f = f'.comp x) (hg : y.comp g = g'.comp t)
    (hp : IsWeakEquivalence p) (hx : IsWeakEquivalence x) (ht : IsWeakEquivalence t)
    (hy : IsWeakEquivalence y) :
    IsWeakEquivalence (squareComparison a b f g h) ↔
      IsWeakEquivalence (squareComparison a' b' f' g' h') := by
  let q := squareComparison a b f g h
  let q' := squareComparison a' b' f' g' h'
  let k := mapPathPullback x t y hf hg
  have hk : IsWeakEquivalence k := mapPathPullback_weak x t y hf hg hx ht hy
  have H : k.comp q = q'.comp p := by
    ext v : 1
    apply Subtype.ext
    refine Prod.ext (DFunLike.congr_fun ha v) (Prod.ext (DFunLike.congr_fun hb v) ?_)
    apply ContinuousMap.ext
    intro s
    exact (DFunLike.congr_fun hf (a v)).trans (congrArg f' (DFunLike.congr_fun ha v))
  change IsWeakEquivalence q ↔ IsWeakEquivalence q'
  constructor
  · intro hq
    apply (Topology.whiteheadCompatibility q').2
    apply weakHomotopyEquivalence_of_precomp p q' ((Topology.whiteheadCompatibility p).1 hp)
    rw [← H]
    exact P202.Topology.weakHomotopyEquivalence_comp _ _
      ((Topology.whiteheadCompatibility q).1 hq) ((Topology.whiteheadCompatibility k).1 hk)
  · intro hq
    apply (Topology.whiteheadCompatibility q).2
    apply P202.Topology.weakHomotopyEquivalence_of_comp q k ((Topology.whiteheadCompatibility k).1 hk)
    rw [H]
    exact P202.Topology.weakHomotopyEquivalence_comp _ _
      ((Topology.whiteheadCompatibility p).1 hp) ((Topology.whiteheadCompatibility q').1 hq)

/-- Two constant-path comparisons into fibers over the common basepoint
give the homotopy cartesian square of constant and relative flag spaces. -/
theorem squareComparison_weak_of_commonBase
    {P X T Y Z : TopCat.{u}}
    (a : C(P, X)) (b : C(P, T)) (f : C(X, Y)) (g : C(T, Y))
    (h : ∀ x, f (a x) = g (b x))
    (p : C(T, Z)) (q : C(Y, Z)) (hbase : p = q.comp g) (z : Z)
    (c : C(P, HomotopyFiber p z)) (d : C(X, HomotopyFiber q z))
    (hc : IsWeakEquivalence c) (hd : IsWeakEquivalence d)
    (hc' : ∀ x, (c x).val = (b x, ContinuousMap.const I z))
    (hd' : ∀ x, (d x).val = (f x, ContinuousMap.const I z)) :
    IsWeakEquivalence (squareComparison a b f g h) := by
  let a' := fiberMap g (ContinuousMap.id Z) (by simpa using hbase) z
  let b' := fiberProjection p z
  let f' := fiberProjection q z
  have hw := commonBaseFiberSquare p q g hbase z
  have id_weak (W : TopCat.{u}) : IsWeakEquivalence (ContinuousMap.id W) :=
    (Topology.whiteheadCompatibility _).2
      (P202.Topology.homeomorph_weakHomotopyEquivalence (Homeomorph.refl W))
  have ha : d.comp a = a'.comp c := by
    ext x : 1
    apply Subtype.ext
    change (d (a x)).val = (g (c x).val.1, (ContinuousMap.id Z).comp (c x).val.2)
    rw [hd', hc', ContinuousMap.id_comp]
    exact Prod.ext (h x) rfl
  have hb : b = b'.comp c := by
    ext x
    exact (congrArg Prod.fst (hc' x)).symm
  have hf : f = f'.comp d := by
    ext x
    exact (congrArg Prod.fst (hd' x)).symm
  exact (squareComparison_weak_iff_of_weakEquivalences
    (P' := TopCat.of (HomotopyFiber p z)) (X' := TopCat.of (HomotopyFiber q z))
    (a' := a') (b' := b') (f' := f') (g' := g) h (fun _ => rfl)
    c d (ContinuousMap.id T) (ContinuousMap.id Y) ha
    (by simpa only [ContinuousMap.id_comp] using hb)
    (by simpa only [ContinuousMap.id_comp] using hf)
    (by simp) hc hd (id_weak T) (id_weak Y)).mpr hw

end PullbackTransfer


section LoopPullback

private def loopFiberAtPoint {X : TopCat.{u}} (x : X) :
    Loops x ≃ₜ HomotopyFiber (ContinuousMap.const PUnit.{u + 1} x) x where
  toFun p := ⟨(PUnit.unit, p.toContinuousMap), p.source, p.target⟩
  invFun p := ⟨p.val.2, p.property.1, p.property.2⟩
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨⟨⟩, _⟩, _⟩; rfl
  continuous_toFun := (continuous_const.prodMk continuous_induced_dom).subtype_mk _
  continuous_invFun := continuous_induced_rng.mpr (continuous_snd.comp continuous_subtype_val)

/-- Looping a pointed weak equivalence preserves weak equivalence, including on
every path component of the loop space. -/
theorem loopMap_weak {X Y : TopCat.{u}} {x : X} {y : Y}
    (b : BasedMap x y) (hb : IsWeakEquivalence b.map) :
    IsWeakEquivalence (loopMap b).map := by
  rcases b with ⟨b, rfl⟩
  let A := ContinuousMap.const PUnit.{u + 1} x
  let B := ContinuousMap.const PUnit.{u + 1} (b x)
  let a := ContinuousMap.id PUnit.{u + 1}
  have e : b.comp A = B.comp a := by ext; rfl
  let m := fiberMap a b e x
  have hm : IsWeakEquivalence m :=
    CoherentDiagramRestriction.isWeakEquivalence_fiberMap a b e x
      ((Topology.whiteheadCompatibility a).2
        (P202.Topology.homeomorph_weakHomotopyEquivalence (Homeomorph.refl _))) hb
  let E := loopFiberAtPoint x
  let F := (loopFiberAtPoint (b x)).symm
  have h : (loopMap (⟨b, rfl⟩ : BasedMap x (b x))).map =
      (F : C(HomotopyFiber B (b x), Loops (b x))).comp
        (m.comp (E : C(Loops x, HomotopyFiber A x))) := by
    ext t s
    rfl
  rw [h]
  exact (Topology.whiteheadCompatibility _).2
    (P202.Topology.weakHomotopyEquivalence_comp _ _
      (P202.Topology.weakHomotopyEquivalence_comp _ _
        (P202.Topology.homeomorph_weakHomotopyEquivalence E)
        ((Topology.whiteheadCompatibility m).1 hm))
      (P202.Topology.homeomorph_weakHomotopyEquivalence F))

variable {X T Y : TopCat.{u}} {x : X} {t : T} {y : Y}
  (f : BasedMap x y) (g : BasedMap t y)

private abbrev pathPullback (f : C(X, Y)) (g : C(T, Y)) :=
  PathPullbackSpec.subspace (TopCat.ofHom f) (TopCat.ofHom g)

private def pathPullbackPoint : pathPullback f.map g.map :=
  ⟨(x, t, ContinuousMap.const I y), f.point.symm, g.point.symm⟩

private abbrev loopPullback :=
  pathPullback (X := TopCat.of (Loops x)) (T := TopCat.of (Loops t)) (Y := TopCat.of (Loops y))
    (loopMap f).map (loopMap g).map

set_option backward.isDefEq.respectTransparency false in
/-- Interchanging the two interval coordinates identifies loops in a path
pullback with the path pullback of the loop maps. -/
def loopPathPullbackHomeo :
    Loops (pathPullbackPoint f g) ≃ₜ loopPullback f g := by
  let R := pathPullback f.map g.map
  let r : R := pathPullbackPoint f g
  let L := Loops r
  let S := loopPullback f g
  let rx : C(R, X) := ⟨fun p => p.val.1, continuous_subtype_val.fst⟩
  let rt : C(R, T) := ⟨fun p => p.val.2.1, continuous_subtype_val.snd.fst⟩
  let ry : C(R, C(I, Y)) := ⟨fun p => p.val.2.2, continuous_subtype_val.snd.snd⟩
  let sx : C(S, Loops x) := ⟨fun p => p.val.1, continuous_subtype_val.fst⟩
  let st : C(S, Loops t) := ⟨fun p => p.val.2.1, continuous_subtype_val.snd.fst⟩
  let sy : C(S, C(I, Loops y)) := ⟨fun p => p.val.2.2, continuous_subtype_val.snd.snd⟩
  let px (p : L) : Loops x :=
    ⟨rx.comp p.toContinuousMap, congrArg rx p.source, congrArg rx p.target⟩
  let pt (p : L) : Loops t :=
    ⟨rt.comp p.toContinuousMap, congrArg rt p.source, congrArg rt p.target⟩
  let band (p : L) (s : I) : Loops y := by
    refine ⟨⟨fun u => ry (p u) s, by fun_prop⟩, ?_, ?_⟩
    · exact congrArg (fun v : R => ry v s) p.source
    · exact congrArg (fun v : R => ry v s) p.target
  let bands (p : L) : C(I, Loops y) :=
    ⟨band p, Path.continuous_uncurry_iff.mp (by
      change Continuous (fun z : I × I => ry (p z.2) z.1)
      fun_prop)⟩
  have hc_band : Continuous bands := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    apply Path.continuous_uncurry_iff.mp
    change Continuous (fun z : (L × I) × I => ry (z.1.1 z.2) z.1.2)
    fun_prop
  let F (p : L) : S :=
    ⟨(px p, pt p, bands p), Path.ext (funext fun u => (p u).property.1),
      Path.ext (funext fun u => (p u).property.2)⟩
  let track (p : S) (u : I) : C(I, Y) :=
    ⟨fun s => sy p s u, by fun_prop⟩
  let point (p : S) (u : I) : R :=
    ⟨(sx p u, st p u, track p u),
      congrArg (fun q : Loops y => q u) p.property.1,
      congrArg (fun q : Loops y => q u) p.property.2⟩
  have hc_point : Continuous (Function.uncurry point) := by
    apply Continuous.subtype_mk
    refine (show Continuous (fun z : S × I => sx z.1 z.2) by fun_prop).prodMk
      ((show Continuous (fun z : S × I => st z.1 z.2) by fun_prop).prodMk ?_)
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : (S × I) × I => sy z.1.1 z.2 z.1.2)
    fun_prop
  let G (p : S) : L :=
    ⟨⟨point p, hc_point.comp (continuous_const.prodMk continuous_id)⟩,
      Subtype.ext (Prod.ext p.val.1.source
        (Prod.ext p.val.2.1.source (ContinuousMap.ext fun s => (sy p s).source))),
      Subtype.ext (Prod.ext p.val.1.target
        (Prod.ext p.val.2.1.target (ContinuousMap.ext fun s => (sy p s).target)))⟩
  refine ⟨⟨F, G, ?_, ?_⟩, ?_, ?_⟩
  · intro p
    apply Path.ext
    funext u
    apply Subtype.ext
    rfl
  · intro p
    apply Subtype.ext
    rfl
  · apply Continuous.subtype_mk
    exact (Path.continuous_uncurry_iff.mp (by
      change Continuous (fun z : L × I => rx (z.1 z.2))
      fun_prop)).prodMk
      ((Path.continuous_uncurry_iff.mp (by
        change Continuous (fun z : L × I => rt (z.1 z.2))
        fun_prop)).prodMk hc_band)
  · exact Path.continuous_uncurry_iff.mp hc_point

/-- The positive level nearest the K-space gives a homotopy cartesian square
on K-spaces by looping the path pullback comparison. -/
theorem loopSquareComparison_weak
    {P : TopCat.{u}} {p : P} (a : BasedMap p x) (b : BasedMap p t)
    (h : ∀ v, f.map (a.map v) = g.map (b.map v))
    (hl : ∀ v, (loopMap f).map ((loopMap a).map v) =
      (loopMap g).map ((loopMap b).map v))
    (hw : IsWeakEquivalence (squareComparison a.map b.map f.map g.map h)) :
    IsWeakEquivalence (squareComparison (P := TopCat.of (Loops p)) (X := TopCat.of (Loops x))
      (T := TopCat.of (Loops t)) (Y := TopCat.of (Loops y))
      (loopMap a).map (loopMap b).map (loopMap f).map (loopMap g).map hl) := by
  let q : BasedMap p (pathPullbackPoint f g) :=
    ⟨squareComparison a.map b.map f.map g.map h, by
      apply Subtype.ext
      refine Prod.ext a.point (Prod.ext b.point ?_)
      ext s
      exact (congrArg f.map a.point).trans f.point⟩
  let e := loopPathPullbackHomeo f g
  have H : squareComparison (P := TopCat.of (Loops p)) (X := TopCat.of (Loops x))
      (T := TopCat.of (Loops t)) (Y := TopCat.of (Loops y))
      (loopMap a).map (loopMap b).map (loopMap f).map (loopMap g).map hl =
      (e : C(Loops (pathPullbackPoint f g), loopPullback f g)).comp
        (loopMap q).map := by
    ext v : 1
    apply Subtype.ext
    rfl
  rw [H]
  exact (Topology.whiteheadCompatibility _).2
    (P202.Topology.weakHomotopyEquivalence_comp _ _
      ((Topology.whiteheadCompatibility _).1 (loopMap_weak q hw))
      (P202.Topology.homeomorph_weakHomotopyEquivalence e))

end LoopPullback


section LoopDetection

open scoped Topology.Homotopy
open P202Specs.Topology (cubeMap higherInduced)

private theorem genLoop_homotopic_iff_joined {n : ℕ} {X : Type u} [TopologicalSpace X]
    {x : X} (a b : GenLoop (Fin n) X x) : GenLoop.Homotopic a b ↔ Joined a b := by
  constructor
  · rintro ⟨H⟩
    let curve (s : I) : GenLoop (Fin n) X x :=
      ⟨H.toHomotopy.curry s, fun v hv => (H.eq_fst s hv).trans (GenLoop.boundary a v hv)⟩
    exact ⟨⟨⟨curve, H.toHomotopy.curry.continuous.subtype_mk _⟩,
      GenLoop.ext _ _ (H.apply_zero), GenLoop.ext _ _ (H.apply_one)⟩⟩
  · rintro ⟨p⟩
    refine ⟨⟨⟨⟨fun z : I × (Fin n → I) => p z.1 z.2, by fun_prop⟩, ?_, ?_⟩, ?_⟩⟩
    · intro v
      exact congrArg (fun c : GenLoop (Fin n) X x => c v) p.source
    · intro v
      exact congrArg (fun c : GenLoop (Fin n) X x => c v) p.target
    · intro s v hv
      exact (GenLoop.boundary (p s) v hv).trans (GenLoop.boundary a v hv).symm

private def oneCubeHomeo {X : Type u} [TopologicalSpace X] (x : X) :
    GenLoop (Fin 1) X x ≃ₜ Loops x where
  toEquiv := genLoopEquivOfUnique (Fin 1)
  continuous_toFun := by
    apply Path.continuous_uncurry_iff.mp
    change Continuous (fun p : GenLoop (Fin 1) X x × I => p.1 (fun _ => p.2))
    fun_prop
  continuous_invFun := by
    change Continuous (fun p : Loops x => (genLoopEquivOfUnique (Fin 1)).symm p)
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : Loops x × (Fin 1 → I) => p.1 (p.2 default))
    fun_prop

private def genLoopHomeo {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (e : X ≃ₜ Y) (h : e x = y) (n : ℕ) :
    GenLoop (Fin n) X x ≃ₜ GenLoop (Fin n) Y y where
  toFun := cubeMap (⟨e, h⟩ : BasedMap x y)
  invFun := cubeMap (⟨e.symm, e.symm_apply_eq.mpr h.symm⟩ : BasedMap y x)
  left_inv a := GenLoop.ext _ _ (fun t => e.symm_apply_apply (a t))
  right_inv b := GenLoop.ext _ _ (fun t => e.apply_symm_apply (b t))
  continuous_toFun :=
    ((ContinuousMap.continuous_postcomp (e : C(X, Y))).comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((ContinuousMap.continuous_postcomp (e.symm : C(Y, X))).comp continuous_subtype_val).subtype_mk _

private def loopedCubeHomeo {X : Type u} [TopologicalSpace X] (x : X) (n : ℕ) :
    GenLoop (Fin (n + 1)) X x ≃ₜ GenLoop (Fin n) (Loops x) (loopBasepoint x) :=
  (GenLoop.congr x finSumFinEquiv.symm).trans <|
    (GenLoop.genLoopGenLoopEquiv x).symm.trans (genLoopHomeo (oneCubeHomeo x) (x := GenLoop.const) (y := loopBasepoint x) rfl n)

private def loopShift {X : Type u} [TopologicalSpace X] (x : X) (n : ℕ) :
    HomotopyGroup (Fin (n + 1)) X x ≃ HomotopyGroup (Fin n) (Loops x) (loopBasepoint x) :=
  Quotient.congr (loopedCubeHomeo x n).toEquiv fun a b => by
    change GenLoop.Homotopic a b ↔ GenLoop.Homotopic (loopedCubeHomeo x n a) (loopedCubeHomeo x n b)
    rw [genLoop_homotopic_iff_joined, genLoop_homotopic_iff_joined]
    constructor
    · exact fun h => h.map (loopedCubeHomeo x n).continuous
    · intro h
      simpa only [Homeomorph.symm_apply_apply] using h.map (loopedCubeHomeo x n).symm.continuous

private def homotopyGroupMap {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (f : BasedMap x y) (n : ℕ) :
    HomotopyGroup (Fin n) X x → HomotopyGroup (Fin n) Y y :=
  Quotient.map (cubeMap f) (fun _ _ h => P202Specs.Topology.cubeMap_homotopic f h)

private theorem loopShift_natural {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (f : BasedMap x y) (n : ℕ) :
    (loopShift y n) ∘ homotopyGroupMap f (n + 1) =
      homotopyGroupMap (loopMap f) n ∘ loopShift x n := by
  funext a
  refine Quotient.inductionOn a fun p => ?_
  apply congrArg (Quotient.mk _)
  ext v t
  rfl

private theorem homotopyGroupMap_bijective_of_weak {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {x : X} {y : Y} (f : BasedMap x y) (h : IsWeakEquivalence f.map)
    (n : ℕ) : Function.Bijective (homotopyGroupMap f n) := by
  cases n with
  | zero =>
    let e := HomotopyGroup.pi0EquivZerothHomotopy (X := X) (x := x)
    let d := HomotopyGroup.pi0EquivZerothHomotopy (X := Y) (x := y)
    have eq : d ∘ homotopyGroupMap f 0 = piZeroMap f.map ∘ e := by
      funext a
      exact Quotient.inductionOn a (fun p => rfl)
    exact (Function.Bijective.of_comp_iff' d.bijective _).mp (eq.symm ▸ h.1.comp e.bijective)
  | succ n =>
    rcases f with ⟨f, rfl⟩
    exact h.2 n x

private theorem loopMap_bijective_detects_piSucc {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {x : X} {y : Y} (f : BasedMap x y) (h : IsWeakEquivalence (loopMap f).map)
    (n : ℕ) : Function.Bijective (piSuccMap n f) := by
  have H := (homotopyGroupMap_bijective_of_weak (loopMap f) h n).comp (loopShift x n).bijective
  exact (Function.Bijective.of_comp_iff' (loopShift y n).bijective _).mp
    ((loopShift_natural f n).symm ▸ H)

open private higher_bijective_of_path from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Complexes.RelativeFlagFibers

private theorem piSucc_bijective_of_path {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) {x x' : X} (p : Path x x')
    (h : Function.Bijective (piSuccMap n (⟨f, rfl⟩ : BasedMap x (f x)))) :
    Function.Bijective (piSuccMap n (⟨f, rfl⟩ : BasedMap x' (f x'))) := by
  let e : (PiSucc n x)ᵐᵒᵖ ≃ PiSucc n x := MulOpposite.opEquiv.symm
  let d : PiSucc n (f x) ≃ (PiSucc n (f x))ᵐᵒᵖ := MulOpposite.opEquiv
  have h' : Function.Bijective (higherInduced n (⟨f, rfl⟩ : BasedMap x (f x))) :=
    d.bijective.comp (h.comp e.bijective)
  let e' : PiSucc n x' ≃ (PiSucc n x')ᵐᵒᵖ := MulOpposite.opEquiv
  let d' : (PiSucc n (f x'))ᵐᵒᵖ ≃ PiSucc n (f x') := MulOpposite.opEquiv.symm
  exact d'.bijective.comp ((higher_bijective_of_path f n p h').comp e'.bijective)

/-- A pointed map between path connected spaces is a weak equivalence if its
loop map is a weak equivalence. -/
theorem weak_of_loopMap_weak {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] [PathConnectedSpace Y] {x : X} {y : Y}
    (f : BasedMap x y) (h : IsWeakEquivalence (loopMap f).map) : IsWeakEquivalence f.map := by
  constructor
  · exact ⟨Function.injective_of_subsingleton _, fun y => ⟨ZerothHomotopy.mk x, Subsingleton.elim _ _⟩⟩
  · intro n x'
    rcases f with ⟨f, rfl⟩
    let p := PathConnectedSpace.somePath x x'
    exact piSucc_bijective_of_path f n p (loopMap_bijective_detects_piSucc ⟨f, rfl⟩ h n)

end LoopDetection

section ConnectedPullbacks

variable {X T Y : TopCat.{u}} {x : X} {t : T} {y : Y}
  (f : BasedMap x y) (g : BasedMap t y)

private theorem simplyConnected_of_piOne_subsingleton {Y : Type u} [TopologicalSpace Y]
    [PathConnectedSpace Y] {y : Y} (h : Subsingleton (PiSucc 0 y)) :
    SimplyConnectedSpace Y := by
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨inferInstance, fun z p => ?_⟩
  have hy : Subsingleton (FundamentalGroup Y y) := (piOneIso y).symm.injective.subsingleton
  have hz : Subsingleton (FundamentalGroup Y z) :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y z).symm.injective.subsingleton
  apply @Quotient.exact _ (Path.Homotopic.setoid z z) p (Path.refl z)
  exact congrArg FundamentalGroup.toPath (show FundamentalGroup.fromPath ⟦p⟧ =
    FundamentalGroup.fromPath ⟦Path.refl z⟧ from Subsingleton.elim _ _)

set_option backward.isDefEq.respectTransparency false in
/-- The path pullback of pointed maps from path connected spaces into a
simply connected space is path connected. -/
theorem pathPullback_pathConnected
    [PathConnectedSpace X] [PathConnectedSpace T] [SimplyConnectedSpace Y] :
    PathConnectedSpace (pathPullback f.map g.map) := by
  let S := pathPullback f.map g.map
  let z : S := pathPullbackPoint f g
  suffices h : ∀ p : S, Joined z p from
    ⟨⟨z⟩, fun p q => (h p).symm.trans (h q)⟩
  intro p
  let α := PathConnectedSpace.somePath x p.val.1
  let β := PathConnectedSpace.somePath t p.val.2.1
  let α₀ : Path y (f.map p.val.1) := (α.map f.map.continuous).cast f.point.symm rfl
  let β₀ : Path y (g.map p.val.2.1) := (β.map g.map.continuous).cast g.point.symm rfl
  let l (s : I) : Path y (f.map (α s)) := (α₀.subpath 0 s).cast α₀.source.symm rfl
  let r (s : I) : Path y (g.map (β s)) := (β₀.subpath 0 s).cast β₀.source.symm rfl
  let δ (s : I) : Path (f.map (α s)) (g.map (β s)) := (l s).symm.trans (r s)
  have hl : Continuous (fun p : I × I => l p.1 p.2) :=
    α₀.subpath_continuous_family.comp (continuous_const.prodMk continuous_id)
  have hr : Continuous (fun p : I × I => r p.1 p.2) :=
    β₀.subpath_continuous_family.comp (continuous_const.prodMk continuous_id)
  have hδ : Continuous (fun p : I × I => δ p.1 p.2) :=
    Path.trans_continuous_family (fun s => (l s).symm)
      (Path.symm_continuous_family l hl) r hr
  let γ : C(I, C(I, Y)) := ⟨fun s => (δ s).toContinuousMap,
    ContinuousMap.continuous_of_continuous_uncurry _ hδ⟩
  let step : C(I, S) := ⟨fun s => ⟨(α s, β s, γ s), (δ s).source, (δ s).target⟩,
    (α.continuous.prodMk (β.continuous.prodMk γ.continuous)).subtype_mk _⟩
  have hstart : step 0 = z := by
    apply Subtype.ext
    refine Prod.ext α.source (Prod.ext β.source (ContinuousMap.ext fun s => ?_))
    change (δ 0) s = y
    have e₁ : ∀ v, l 0 v = y := by
      intro v
      change (α₀.subpath 0 0) v = y
      rw [Path.subpath_self]
      exact α₀.source
    have e₂ : ∀ v, r 0 v = y := by
      intro v
      change (β₀.subpath 0 0) v = y
      rw [Path.subpath_self]
      exact β₀.source
    simp only [δ, Path.trans_apply, Path.symm_apply, Function.comp_apply, e₁, e₂]
    split_ifs <;> rfl
  refine (show Joined z (step 1) from ⟨⟨step, hstart, rfl⟩⟩).trans ?_
  let δ₁ : Path (f.map p.val.1) (g.map p.val.2.1) :=
    (δ 1).cast (congrArg f.map α.target.symm) (congrArg g.map β.target.symm)
  let final : Path (f.map p.val.1) (g.map p.val.2.1) :=
    ⟨p.val.2.2, p.property.1, p.property.2⟩
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic δ₁ final
  let changePath : C(I, S) :=
    ⟨fun s => ⟨(p.val.1, p.val.2.1, H.toHomotopy.curry s),
      Path.Homotopy.source H s, Path.Homotopy.target H s⟩,
      (continuous_const.prodMk (continuous_const.prodMk H.toHomotopy.curry.continuous)).subtype_mk _⟩
  refine ⟨⟨changePath, ?_, ?_⟩⟩
  · exact Subtype.ext (Prod.ext α.target.symm (Prod.ext β.target.symm H.toHomotopy.curry_zero))
  · exact Subtype.ext (Prod.ext rfl (Prod.ext rfl H.toHomotopy.curry_one))

/-- In simply connected target degrees, the looped path pullback comparison
detects the original one. -/
theorem squareComparison_weak_of_loop
    {P : TopCat.{u}} [PathConnectedSpace P] [PathConnectedSpace X] [PathConnectedSpace T]
    [SimplyConnectedSpace Y] {p : P} (a : BasedMap p x) (b : BasedMap p t)
    (h : ∀ v, f.map (a.map v) = g.map (b.map v))
    (hl : ∀ v, (loopMap f).map ((loopMap a).map v) =
      (loopMap g).map ((loopMap b).map v))
    (hw : IsWeakEquivalence (squareComparison (P := TopCat.of (Loops p)) (X := TopCat.of (Loops x))
      (T := TopCat.of (Loops t)) (Y := TopCat.of (Loops y))
      (loopMap a).map (loopMap b).map (loopMap f).map (loopMap g).map hl)) :
    IsWeakEquivalence (squareComparison a.map b.map f.map g.map h) := by
  let q : BasedMap p (pathPullbackPoint f g) :=
    ⟨squareComparison a.map b.map f.map g.map h, by
      apply Subtype.ext
      refine Prod.ext a.point (Prod.ext b.point ?_)
      ext s
      exact (congrArg f.map a.point).trans f.point⟩
  let e := loopPathPullbackHomeo f g
  have H : squareComparison (P := TopCat.of (Loops p)) (X := TopCat.of (Loops x))
      (T := TopCat.of (Loops t)) (Y := TopCat.of (Loops y))
      (loopMap a).map (loopMap b).map (loopMap f).map (loopMap g).map hl =
      (e : C(Loops (pathPullbackPoint f g), loopPullback f g)).comp (loopMap q).map := by
    ext v : 1
    apply Subtype.ext
    rfl
  have hweak : IsWeakEquivalence (loopMap q).map := by
    apply (Topology.whiteheadCompatibility _).2
    apply P202.Topology.weakHomotopyEquivalence_of_comp (loopMap q).map _
      (P202.Topology.homeomorph_weakHomotopyEquivalence e)
    rw [← H]
    exact (Topology.whiteheadCompatibility _).1 hw
  have := pathPullback_pathConnected f g
  exact weak_of_loopMap_weak q hweak

end ConnectedPullbacks


section SpectrumPullbacks

variable [RelativeSModels.{u}]
variable {E : Type u} [Category.{u} E] [Preadditive E] [HasFiniteBiproducts E]
  {A : Type u'} [Category.{v'} A] [Abelian A] {D : ExactStructure E} {i : E ⥤ A} [i.Additive]

variable (S : WaldhausenSpectrumStructure.{u}) (Q : ComplexSquare i D)

include S in
private theorem squareLevelComm (r : ℕ) (x : spectrumSpace (WaldhausenCat.of Q.acyclicIso) r) :
    (spectrumMap Q.right r).map ((spectrumMap Q.top r).map x) =
      (spectrumMap Q.bottom r).map ((spectrumMap Q.left r).map x) :=
  congrArg (fun k => (OmegaSpectrum.Hom.level k r).map x) (localizationSpectrumSquare_comm S Q)

/-- The levelwise comparison using the four canonical maps of the spectrum. -/
def LocalizationLevelCartesian (r : ℕ) : Prop :=
  IsWeakEquivalence (squareComparison
    (spectrumMap Q.top r).map (spectrumMap Q.left r).map
    (spectrumMap Q.right r).map (spectrumMap Q.bottom r).map (squareLevelComm S Q r))

include S in
private theorem squareLevelLoopComm (r : ℕ)
    (x : Loops (spectrumBasepoint (WaldhausenCat.of Q.acyclicIso) r)) :
    (loopMap (spectrumMap Q.right r)).map ((loopMap (spectrumMap Q.top r)).map x) =
      (loopMap (spectrumMap Q.bottom r)).map ((loopMap (spectrumMap Q.left r)).map x) :=
  Path.ext (funext fun s => squareLevelComm S Q r (x s))

private theorem cartesian_at_zero (h : LocalizationLevelCartesian S Q 1) :
    LocalizationLevelCartesian S Q 0 :=
  loopSquareComparison_weak (spectrumMap Q.right 1) (spectrumMap Q.bottom 1)
    (spectrumMap Q.top 1) (spectrumMap Q.left 1) (squareLevelComm S Q 1)
    (squareLevelLoopComm S Q 1) h

set_option maxHeartbeats 600000 in
private theorem cartesian_at_succ (r : ℕ)
    (hConn : ∀ C : WaldhausenCat.{u}, PathConnectedSpace (spectrumSpace C (r + 2)))
    (hPi : Subsingleton (PiSucc 0 (spectrumBasepoint (WaldhausenCat.of Q.boundedQuasiIso) (r + 2))))
    (h : LocalizationLevelCartesian S Q (r + 1)) : LocalizationLevelCartesian S Q (r + 2) := by
  let X₀ := WaldhausenCat.of Q.acyclicIso
  let X₁ := WaldhausenCat.of Q.boundedIso
  let Y₀ := WaldhausenCat.of Q.acyclicQuasiIso
  let Y₁ := WaldhausenCat.of Q.boundedQuasiIso
  let a := spectrumMap Q.top (r + 2)
  let b := spectrumMap Q.left (r + 2)
  let f := spectrumMap Q.right (r + 2)
  let g := spectrumMap Q.bottom (r + 2)
  let qP := S.adjoint X₀ (r + 1)
  let qX := S.adjoint X₁ (r + 1)
  let qT := S.adjoint Y₀ (r + 1)
  let qY := S.adjoint Y₁ (r + 1)
  let PP := TopCat.of (Loops (spectrumBasepoint X₀ (r + 2)))
  let XX := TopCat.of (Loops (spectrumBasepoint X₁ (r + 2)))
  let TT := TopCat.of (Loops (spectrumBasepoint Y₀ (r + 2)))
  let YY := TopCat.of (Loops (spectrumBasepoint Y₁ (r + 2)))
  have w : IsWeakEquivalence (squareComparison (P := PP) (X := XX) (T := TT) (Y := YY)
      (loopMap a).map (loopMap b).map (loopMap f).map (loopMap g).map
      (squareLevelLoopComm S Q (r + 2))) := by
    apply (squareComparison_weak_iff_of_weakEquivalences
      (P' := PP) (X' := XX) (T' := TT) (Y' := YY)
      (a' := (loopMap a).map) (b' := (loopMap b).map)
      (f' := (loopMap f).map) (g' := (loopMap g).map)
      (squareLevelComm S Q (r + 1)) (squareLevelLoopComm S Q (r + 2))
      qP.map qX.map qT.map qY.map
      (ContinuousMap.ext (fun x => (S.natural Q.top (r + 1) x).symm))
      (ContinuousMap.ext (fun x => (S.natural Q.left (r + 1) x).symm))
      (ContinuousMap.ext (fun x => (S.natural Q.right (r + 1) x).symm))
      (ContinuousMap.ext (fun x => (S.natural Q.bottom (r + 1) x).symm))
      (S.weak X₀ (r + 1)) (S.weak X₁ (r + 1))
      (S.weak Y₀ (r + 1)) (S.weak Y₁ (r + 1))).mp h
  have := hConn X₀
  have := hConn X₁
  have := hConn Y₀
  have := hConn Y₁
  have hs : SimplyConnectedSpace (spectrumSpace Y₁ (r + 2)) :=
    simplyConnected_of_piOne_subsingleton hPi
  exact squareComparison_weak_of_loop f g a b (squareLevelComm S Q (r + 2))
    (squareLevelLoopComm S Q (r + 2)) w

/-- A comparison at the first unlooped realization gives the canonical
localization square at every spectrum level. -/
theorem localizationSquare_of_firstLevel
    (hconn : ∀ (C : WaldhausenCat.{u}) (r : ℕ),
      PathConnectedSpace (spectrumSpace C (r + 1)) ∧
      ∀ d, d < r → Subsingleton (PiSucc d (spectrumBasepoint C (r + 1))))
    (h : LocalizationLevelCartesian S Q 1) : LocalizationSquare Q S := by
  apply localizationSquare_of_levelPullbacks Q S
  change ∀ r, LocalizationLevelCartesian S Q r
  have hpos : ∀ n, LocalizationLevelCartesian S Q (n + 1) := by
    intro n
    induction n with
    | zero => exact h
    | succ n ih =>
      exact cartesian_at_succ S Q n (fun C => (hconn C (n + 1)).1)
        ((hconn _ (n + 1)).2 0 (Nat.zero_lt_succ n)) ih
  intro r
  cases r with
  | zero => exact cartesian_at_zero S Q h
  | succ r => exact hpos r

end SpectrumPullbacks


section RelativeFlagSquares

/-- The constant-flags argument also works with equivalent quotient bases.
Postcomposing the paths in the first fiber with the base comparison makes
the two fiber maps use the same distinguished basepoint. -/
theorem squareComparison_weak_of_equivalentBases
    {P X T Y Z₀ Z₁ : TopCat.{u}}
    (a : C(P, X)) (b : C(P, T)) (f : C(X, Y)) (g : C(T, Y))
    (h : ∀ x, f (a x) = g (b x))
    (p : C(T, Z₀)) (q : C(Y, Z₁)) (β : C(Z₀, Z₁))
    (hbase : β.comp p = q.comp g) (hβ : IsWeakEquivalence β)
    (z₀ : Z₀) (z₁ : Z₁) (hz : β z₀ = z₁)
    (c : C(P, HomotopyFiber p z₀)) (d : C(X, HomotopyFiber q z₁))
    (hc : IsWeakEquivalence c) (hd : IsWeakEquivalence d)
    (hc' : ∀ x, (c x).val = (b x, ContinuousMap.const I z₀))
    (hd' : ∀ x, (d x).val = (f x, ContinuousMap.const I z₁)) :
    IsWeakEquivalence (squareComparison a b f g h) := by
  subst z₁
  let H := fiberMap (f := p) (g := β.comp p) (ContinuousMap.id T) β
    (ContinuousMap.comp_id _).symm z₀
  have hH : IsWeakEquivalence H :=
    CoherentDiagramRestriction.isWeakEquivalence_fiberMap (ContinuousMap.id T) β _ z₀
      ((Topology.whiteheadCompatibility _).2
        (P202.Topology.homeomorph_weakHomotopyEquivalence (Homeomorph.refl T))) hβ
  refine squareComparison_weak_of_commonBase a b f g h (β.comp p) q hbase (β z₀)
    (H.comp c) d ?_ hd ?_ hd'
  · exact (Topology.whiteheadCompatibility _).2
      (P202.Topology.weakHomotopyEquivalence_comp _ _
        ((Topology.whiteheadCompatibility _).1 hc) ((Topology.whiteheadCompatibility _).1 hH))
  · intro x
    change ((c x).val.1, β.comp (c x).val.2) = _
    rw [hc']
    rfl

open Specs.RelativeFlagFibers (RelativeModels VerticalConstruction VerticalFibers)
open HomotopyColimitSpec (realizeSimplicialSpace realizedStageInclusion realizedStageInclusion_naturality)
open private iteratedRealization_preserves_degreewise_weakEquivalences
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.HomotopyColimit

variable {V₀ V₁ : Type u} [Category.{u} V₀] [Category.{u} V₁]
  [Preadditive V₀] [Preadditive V₁] [HasFiniteBiproducts V₀] [HasFiniteBiproducts V₁]
  {B₀ : ExactStructureData V₀} {B₁ : ExactStructureData V₁}
  {U₀ : ObjectProperty V₀} {U₁ : ObjectProperty V₁}

/-- The canonical inclusion of constant flags into the ordinarily realized
relative space, using the horizontal vertex. -/
abbrev realizedConstants (R : RelativeModels B₀ U₀) (L : VerticalConstruction.{u}) (k : ℕ) :
    (L.space k).obj (Specs.RelativeFlagFibers.WaldhausenCat.of R.ambient) ⟶
      realizeSimplicialSpace.obj (R.relative ⋙ L.space k) :=
  (L.space k).map (R.constants.app (op ⦋0⦌)) ≫
    realizedStageInclusion (R.relative ⋙ L.space k) ⦋0⦌

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
/-- A map of the relative flag models with equivalent quotients makes the
square of constant-flag inclusions homotopy cartesian. This comparison uses
the actual ordinary realizations of the two relative projections. -/
theorem realizedRelativeSquare
    (R₀ : RelativeModels B₀ U₀) (R₁ : RelativeModels B₁ U₁)
    (L : VerticalConstruction.{u}) (k : ℕ)
    (hf₀ : VerticalFibers R₀ L k) (hf₁ : VerticalFibers R₁ L k)
    (a : Specs.RelativeFlagFibers.WaldhausenCat.of R₀.ambient ⟶
      Specs.RelativeFlagFibers.WaldhausenCat.of R₁.ambient)
    (b : R₀.relative ⟶ R₁.relative) (β : R₀.quotients ⟶ R₁.quotients)
    (hb : b ≫ R₁.projection = R₀.projection ≫ β)
    (ha : ∀ n, R₀.constants.app n ≫ b.app n = a ≫ R₁.constants.app n)
    (hβ : ∀ n, IsWeakEquivalence ((L.space k).map (β.app n)).hom) :
    let a' := (L.space k).map a
    let b' := realizeSimplicialSpace.map (Functor.whiskerRight b (L.space k))
    ∃ e : realizedConstants R₀ L k ≫ b' = a' ≫ realizedConstants R₁ L k,
      IsWeakEquivalence (squareComparison a'.hom (realizedConstants R₀ L k).hom
        (realizedConstants R₁ L k).hom b'.hom
        (fun x => congrArg (fun v => v x) e.symm)) := by
  let N := L.nerve k
  let T := L.space k
  let F := realizeSimplicialSpace.{u}
  let n := op ⦋0⦌
  let m := (⦋0⦌ : SimplexCategory)
  let a' := T.map a
  let b' := Functor.whiskerRight b T
  let β' := Functor.whiskerRight β T
  let p := Functor.whiskerRight R₀.projection T
  let q := Functor.whiskerRight R₁.projection T
  let z₀ := realizedStageInclusion (R₀.quotients ⋙ T) m (L.basepoint k (R₀.quotients.obj n))
  let z₁ := realizedStageInclusion (R₁.quotients ⋙ T) m (L.basepoint k (R₁.quotients.obj n))
  have hB : IsWeakEquivalence (F.map β').hom := by
    apply iteratedRealization_preserves_degreewise_weakEquivalences (Functor.whiskerRight β N)
    exact hβ
  have hz : F.map β' z₀ = z₁ := by
    calc
      _ = realizedStageInclusion (R₁.quotients ⋙ T) m
          (T.map (β.app n) (L.basepoint k (R₀.quotients.obj n))) :=
        congrArg (fun (g : (R₀.quotients ⋙ T).obj n ⟶ _) =>
          g (L.basepoint k (R₀.quotients.obj n))) (realizedStageInclusion_naturality β' m)
      _ = _ := congrArg (realizedStageInclusion (R₁.quotients ⋙ T) m)
        (RelativeFlagFibers.map_basepoint L k (β.app n))
  have hc : realizedConstants R₀ L k ≫ F.map b' = a' ≫ realizedConstants R₁ L k := by
    change T.map (R₀.constants.app n) ≫ realizedStageInclusion (R₀.relative ⋙ T) m ≫
      F.map b' = T.map a ≫ T.map (R₁.constants.app n) ≫ _
    rw [realizedStageInclusion_naturality b' m, ← Category.assoc, ← Category.assoc]
    change (T.map (R₀.constants.app n) ≫ T.map (b.app n)) ≫ _ =
      (T.map a ≫ T.map (R₁.constants.app n)) ≫ _
    rw [← T.map_comp, ← T.map_comp, ha n]
  have hbase : F.map p ≫ F.map β' = F.map b' ≫ F.map q := by
    rw [← F.map_comp, ← F.map_comp]
    congr 1
    ext d : 1
    change T.map (R₀.projection.app d) ≫ T.map (β.app d) =
      T.map (b.app d) ≫ T.map (R₁.projection.app d)
    rw [← T.map_comp, ← T.map_comp]
    exact congrArg T.map (NatTrans.congr_app hb d).symm
  obtain ⟨c, hwc, hc'⟩ := realizedConstantFlagFiber R₀ L k hf₀
  obtain ⟨d, hwd, hd'⟩ := realizedConstantFlagFiber R₁ L k hf₁
  refine ⟨hc, ?_⟩
  exact squareComparison_weak_of_equivalentBases a'.hom (realizedConstants R₀ L k).hom
    (realizedConstants R₁ L k).hom (F.map b').hom
    (fun x => congrArg (fun v => v x) hc.symm)
    (F.map p).hom (F.map q).hom (F.map β').hom (congrArg TopCat.Hom.hom hbase)
    hB z₀ z₁ hz c d hwc hwd
    (fun x => Prod.ext (hc' x).1 (hc' x).2) (fun x => Prod.ext (hd' x).1 (hd' x).2)

end RelativeFlagSquares


section NormalizeZero

open Waldhausen (WaldhausenStructure)
open Waldhausen.SConstructionSpec (normalizeZeros normalizedObj normalizationIso normalize_isExact)
open private normalizationNaturalIso from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Complexes.RelativeFlags

/-- A chosen zero in the source can be normalized before applying a functor
and normalizing in its target. -/
theorem normalizeZeros_absorb_source {C D : Type u} [Category.{u} C] [Category.{u} D]
    (W : WaldhausenStructure C) (V : WaldhausenStructure D) (F : C ⥤ D)
    (hz : ∀ X, IsZero X → IsZero (F.obj X)) :
    normalizeZeros W ⋙ F ⋙ normalizeZeros V = F ⋙ normalizeZeros V := by
  let G := F ⋙ normalizeZeros V
  let e := Functor.isoWhiskerRight (normalizationNaturalIso W).symm G ≪≫ Functor.leftUnitor G
  have h (X : C) : (normalizeZeros W ⋙ G).obj X = G.obj X := by
    change normalizedObj V (F.obj (normalizedObj W X)) = normalizedObj V (F.obj X)
    by_cases hX : IsZero X
    · rw [show normalizedObj W X = W.zero from ite_eq_left hX]
      exact (show normalizedObj V (F.obj W.zero) = V.zero from ite_eq_left (hz _ W.zeroIsZero)).trans
        (show normalizedObj V (F.obj X) = V.zero from ite_eq_left (hz _ hX)).symm
    · rw [show normalizedObj W X = X from ite_eq_right hX]
  have hc (X : C) : e.hom.app X = eqToHom (h X) := by
    change G.map (normalizationIso W X).inv ≫ 𝟙 _ = _
    rw [Category.comp_id]
    by_cases hX : IsZero X
    · have hg : IsZero (G.obj X) :=
        (hz _ hX).of_iso (normalizationIso V (F.obj X)).symm
      exact hg.eq_of_tgt _ _
    · rw [normalizationIso, dite_eq_right hX]
      have hg {X Y : C} (p : X = Y) : G.map (eqToHom p) = eqToHom (congrArg G.obj p) := by
        cases p
        simp
      exact hg (ite_eq_right hX)
  refine CategoryTheory.Functor.ext h fun X Y f => ?_
  rw [← Category.assoc]
  change (normalizeZeros W ⋙ G).map f = (eqToHom (h X) ≫ G.map f) ≫ eqToHom (h Y).symm
  apply (CategoryTheory.comp_eqToHom_iff (h Y) _ _).mp
  simpa only [hc] using e.hom.naturality f

private theorem exact_identity_of_properties {C : Type u} [Category.{u} C]
    (W V : WaldhausenStructure C) (hcof : W.cofibrations = V.cofibrations)
    (hweak : W.weakEquivalences = V.weakEquivalences) : Exact W V (𝟭 C) := by
  refine ⟨W.zeroIsZero, ?_, ?_, fun {_ _ _ _ _ _ _ _} _ H => H⟩
  · intro X Y f hf
    exact hcof ▸ hf
  · intro X Y f hf
    exact hweak ▸ hf

open Specs.RelativeFlagFibers (VerticalConstruction)
open RelativeFlagFibers (HasExactInverse verticalEquivalence)

private theorem normalizeZeros_hasExactInverse {C : Type u} [Category.{u} C]
    (W V : WaldhausenStructure C) (hcof : W.cofibrations = V.cofibrations)
    (hweak : W.weakEquivalences = V.weakEquivalences) :
    let X := Specs.RelativeFlagFibers.WaldhausenCat.of W
    let Y := Specs.RelativeFlagFibers.WaldhausenCat.of V
    let a : X ⟶ Y := ⟨normalizeZeros V,
      Waldhausen.SConstructionSpec.exactComposite
        (exact_identity_of_properties W V hcof hweak) (normalize_isExact V),
      ite_eq_left W.zeroIsZero⟩
    HasExactInverse a := by
  let X := Specs.RelativeFlagFibers.WaldhausenCat.of W
  let Y := Specs.RelativeFlagFibers.WaldhausenCat.of V
  let b : Y ⟶ X := ⟨normalizeZeros W,
    Waldhausen.SConstructionSpec.exactComposite
      (exact_identity_of_properties V W hcof.symm hweak.symm) (normalize_isExact W),
    ite_eq_left V.zeroIsZero⟩
  exact ⟨b,
    ⟨(Functor.isoWhiskerRight (normalizationNaturalIso V).symm _ ≪≫ Functor.leftUnitor _) ≪≫
      (normalizationNaturalIso W).symm⟩,
    ⟨(Functor.isoWhiskerRight (normalizationNaturalIso W).symm _ ≪≫ Functor.leftUnitor _) ≪≫
      (normalizationNaturalIso V).symm⟩⟩

/-- Changing the chosen zero while preserving the two morphism classes
induces a weak equivalence in the vertical realization. -/
theorem normalizeZeros_vertical_weak {C : Type u} [Category.{u} C]
    (W V : WaldhausenStructure C) (hcof : W.cofibrations = V.cofibrations)
    (hweak : W.weakEquivalences = V.weakEquivalences) (L : VerticalConstruction.{u}) (k : ℕ) :
    let X := Specs.RelativeFlagFibers.WaldhausenCat.of W
    let Y := Specs.RelativeFlagFibers.WaldhausenCat.of V
    let a : X ⟶ Y := ⟨normalizeZeros V,
      Waldhausen.SConstructionSpec.exactComposite
        (exact_identity_of_properties W V hcof hweak) (normalize_isExact V),
      ite_eq_left W.zeroIsZero⟩
    IsWeakEquivalence ((L.space k).map a).hom :=
  verticalEquivalence L k _ (normalizeZeros_hasExactInverse W V hcof hweak)

end NormalizeZero

section FirstRealization

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open Specs.RelativeFlagFibers (RelativeModels VerticalConstruction VerticalFibers)
open Specs.LocalizationCylinderNerves
open Specs.LocalizationSGrid
open TopologyBisimplicialSpec (realizedRows iteratedChart iteratedRealization)
open HomotopyColimitSpec (realizeSimplicialSpace realizedStageInclusion realizationInclusion)
open CategoryTheory.MonoidalCategory Convexity
open private weakTop_iso weak_comp weak_iso simplexMap_naturality_apply
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization
open private simplicialSpaceRealizationIso simplicialSpaceRealizationIso_onCharts
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.HomotopyColimit

private def Cartesian {P X T Y : TopCat.{u}}
    (a : P ⟶ X) (b : P ⟶ T) (f : X ⟶ Y) (g : T ⟶ Y) : Prop :=
  ∃ h : a ≫ f = b ≫ g,
    IsWeakEquivalence (squareComparison a.hom b.hom f.hom g.hom
      (ConcreteCategory.congr_hom h))

private theorem cartesian_iff {P X T Y P' X' T' Y' : TopCat.{u}}
    {a : P ⟶ X} {b : P ⟶ T} {f : X ⟶ Y} {g : T ⟶ Y}
    {a' : P' ⟶ X'} {b' : P' ⟶ T'} {f' : X' ⟶ Y'} {g' : T' ⟶ Y'}
    (h : a ≫ f = b ≫ g) (h' : a' ≫ f' = b' ≫ g')
    (p : P ⟶ P') (x : X ⟶ X') (t : T ⟶ T') (y : Y ⟶ Y')
    (ha : a ≫ x = p ≫ a') (hb : b ≫ t = p ≫ b')
    (hf : f ≫ y = x ≫ f') (hg : g ≫ y = t ≫ g')
    (hp : IsWeakEquivalence p.hom) (hx : IsWeakEquivalence x.hom)
    (ht : IsWeakEquivalence t.hom) (hy : IsWeakEquivalence y.hom) :
    Cartesian a b f g ↔ Cartesian a' b' f' g' := by
  have e := squareComparison_weak_iff_of_weakEquivalences
    (ConcreteCategory.congr_hom h) (ConcreteCategory.congr_hom h')
    p.hom x.hom t.hom y.hom (congrArg TopCat.Hom.hom ha) (congrArg TopCat.Hom.hom hb)
    (congrArg TopCat.Hom.hom hf) (congrArg TopCat.Hom.hom hg) hp hx ht hy
  exact ⟨fun ⟨_, hw⟩ => ⟨h', e.mp hw⟩, fun ⟨_, hw⟩ => ⟨h, e.mpr hw⟩⟩

private abbrev RealizedCartesian {P X T Y : SSet.{u}}
    (a : P ⟶ X) (b : P ⟶ T) (f : X ⟶ Y) (g : T ⟶ Y) : Prop :=
  Cartesian (realization.map a) (realization.map b) (realization.map f) (realization.map g)

private theorem realizedCartesian_iff {P X T Y P' X' T' Y' : SSet.{u}}
    {a : P ⟶ X} {b : P ⟶ T} {f : X ⟶ Y} {g : T ⟶ Y}
    {a' : P' ⟶ X'} {b' : P' ⟶ T'} {f' : X' ⟶ Y'} {g' : T' ⟶ Y'}
    (h : a ≫ f = b ≫ g) (h' : a' ≫ f' = b' ≫ g')
    (p : P ⟶ P') (x : X ⟶ X') (t : T ⟶ T') (y : Y ⟶ Y')
    (ha : a ≫ x = p ≫ a') (hb : b ≫ t = p ≫ b')
    (hf : f ≫ y = x ≫ f') (hg : g ≫ y = t ≫ g')
    (hp : IsWeakEquivalence (realization.map p).hom)
    (hx : IsWeakEquivalence (realization.map x).hom)
    (ht : IsWeakEquivalence (realization.map t).hom)
    (hy : IsWeakEquivalence (realization.map y).hom) :
    RealizedCartesian a b f g ↔ RealizedCartesian a' b' f' g' := by
  apply cartesian_iff (by simpa only [Functor.map_comp] using congrArg realization.map h)
    (by simpa only [Functor.map_comp] using congrArg realization.map h')
    (realization.map p) (realization.map x) (realization.map t) (realization.map y)
    (by simpa only [Functor.map_comp] using congrArg realization.map ha)
    (by simpa only [Functor.map_comp] using congrArg realization.map hb)
    (by simpa only [Functor.map_comp] using congrArg realization.map hf)
    (by simpa only [Functor.map_comp] using congrArg realization.map hg) hp hx ht hy

private theorem realizedCartesian_iff_endpoints {P X T Y : SSet.{u}}
    (a : P ⟶ X) (g : T ⟶ Y) (b : P ⊗ Δ[1] ⟶ T) (f : X ⊗ Δ[1] ⟶ Y)
    (h : (a ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ f = b ≫ g)
    (hp₀ : IsWeakEquivalence (realization.map (SSet.ι₀ : P ⟶ P ⊗ Δ[1])).hom)
    (hx₀ : IsWeakEquivalence (realization.map (SSet.ι₀ : X ⟶ X ⊗ Δ[1])).hom)
    (hp₁ : IsWeakEquivalence (realization.map (SSet.ι₁ : P ⟶ P ⊗ Δ[1])).hom)
    (hx₁ : IsWeakEquivalence (realization.map (SSet.ι₁ : X ⟶ X ⊗ Δ[1])).hom) :
    RealizedCartesian a (SSet.ι₀ ≫ b) (SSet.ι₀ ≫ f) g ↔
      RealizedCartesian a (SSet.ι₁ ≫ b) (SSet.ι₁ ≫ f) g := by
  have e₀ : a ≫ SSet.ι₀ = SSet.ι₀ ≫ (a ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) := by
    rw [tensorHom_id, SSet.ι₀_comp]
  have e₁ : a ≫ SSet.ι₁ = SSet.ι₁ ≫ (a ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) := by
    rw [tensorHom_id, SSet.ι₁_comp]
  have h₀ : a ≫ SSet.ι₀ ≫ f = (SSet.ι₀ ≫ b) ≫ g := by
    rw [← Category.assoc a, e₀, Category.assoc, h, Category.assoc]
  have h₁ : a ≫ SSet.ι₁ ≫ f = (SSet.ι₁ ≫ b) ≫ g := by
    rw [← Category.assoc a, e₁, Category.assoc, h, Category.assoc]
  exact (realizedCartesian_iff h₀ h SSet.ι₀ SSet.ι₀ (𝟙 T) (𝟙 Y)
    e₀ (Category.comp_id _) (Category.comp_id _) (by simp)
    hp₀ hx₀ (weak_iso (Iso.refl T)) (weak_iso (Iso.refl Y))).trans
    (realizedCartesian_iff h₁ h SSet.ι₁ SSet.ι₁ (𝟙 T) (𝟙 Y)
    e₁ (Category.comp_id _) (Category.comp_id _) (by simp)
    hp₁ hx₁ (weak_iso (Iso.refl T)) (weak_iso (Iso.refl Y))).symm

private abbrev RCat := Specs.RelativeFlagFibers.WaldhausenCat.{u}
private abbrev relativeCat {V : Type u} [Category.{u} V]
    (W : Waldhausen.WaldhausenStructure V) : RCat.{u} :=
  Specs.RelativeFlagFibers.WaldhausenCat.of W

private abbrev firstNerve (L : VerticalConstruction.{u}) := L.nerve 1

private abbrev actualRelativeNerve {V : Type u} [Category.{u} V] [Preadditive V]
    [HasFiniteBiproducts V] {B : ExactStructureData V} {U : ObjectProperty V}
    (L : VerticalConstruction.{u}) (R : RelativeModels B U) :=
  nerveOfRows.{u,u} (actualRelativeRows L R)

private abbrev actualConstantMap {V : Type u} [Category.{u} V] [Preadditive V]
    [HasFiniteBiproducts V] {B : ExactStructureData V} {U : ObjectProperty V}
    (L : VerticalConstruction.{u}) (R : RelativeModels B U) :
    (firstNerve L).obj (.of R.ambient) ⟶ bisimplicialDiagonal.obj (actualRelativeNerve L R) :=
  let f := diagonalMap (nerveOfRowsMap.{u,u} (actualConstants L R))
  f

private def actualRelativeMap {V V' : Type u} [Category.{u} V] [Category.{u} V']
    [Preadditive V] [Preadditive V'] [HasFiniteBiproducts V] [HasFiniteBiproducts V']
    {B : ExactStructureData V} {B' : ExactStructureData V'} {U : ObjectProperty V}
    {U' : ObjectProperty V'} {R : RelativeModels B U} {R' : RelativeModels B' U'}
    (L : VerticalConstruction.{u}) (b : R.relative ⟶ R'.relative) :
    actualRelativeRows L R ⟶ actualRelativeRows L R' :=
  Functor.uncurry.map (Functor.whiskerRight b (verticalStages L))

section RelativeRealization

variable {V : Type u} [Category.{u} V] [Preadditive V] [HasFiniteBiproducts V]
  {B : ExactStructureData V} {U : ObjectProperty V}

private def ordinaryRealizationIso
    (e : bisimplicialRealization.{u} ≅ iteratedRealization.{u}) :
    bisimplicialRealization.{u} ≅ realizedRows ⋙ realizeSimplicialSpace :=
  e ≪≫ Functor.isoWhiskerLeft realizedRows simplicialSpaceRealizationIso.symm

private def relativeRealizationIso (L : VerticalConstruction.{u}) (R : RelativeModels B U)
    (e : bisimplicialRealization.{u} ≅ iteratedRealization.{u}) :
    bisimplicialRealization.obj (actualRelativeNerve L R) ≅
      realizeSimplicialSpace.obj (R.relative ⋙ L.space 1) :=
  (ordinaryRealizationIso e).app _ ≪≫
    realizeSimplicialSpace.mapIso (Functor.isoWhiskerRight (actualRelativeRowsIso L R) realization)

private theorem relativeRealizationIso_natural
    {V' : Type u} [Category.{u} V'] [Preadditive V'] [HasFiniteBiproducts V']
    {B' : ExactStructureData V'} {U' : ObjectProperty V'}
    {R : RelativeModels B U} {R' : RelativeModels B' U'}
    (L : VerticalConstruction.{u}) (e : bisimplicialRealization.{u} ≅ iteratedRealization.{u})
    (b : R.relative ⟶ R'.relative) :
    bisimplicialRealization.map (nerveOfRowsMap.{u,u} (actualRelativeMap L b)) ≫
        (relativeRealizationIso L R' e).hom =
      (relativeRealizationIso L R e).hom ≫
        realizeSimplicialSpace.map (Functor.whiskerRight b (L.space 1)) := by
  let X := actualRelativeNerve L R
  let Y := actualRelativeNerve L R'
  let f : X ⟶ Y := nerveOfRowsMap.{u,u} (actualRelativeMap L b)
  let e' := ordinaryRealizationIso e
  let φ : realizedRows.obj X ⟶ R.relative ⋙ L.space 1 :=
    Functor.whiskerRight (actualRelativeRowsIso L R).hom realization
  let ψ : realizedRows.obj Y ⟶ R'.relative ⋙ L.space 1 :=
    Functor.whiskerRight (actualRelativeRowsIso L R').hom realization
  let β := Functor.whiskerRight b (L.space 1)
  let F := realizeSimplicialSpace.{u}
  have he' : bisimplicialRealization.map f ≫ e'.hom.app Y =
      e'.hom.app X ≫ F.map (realizedRows.map f) := e'.hom.naturality f
  have hφ : realizedRows.map f ≫ ψ = φ ≫ β := by
    let realizeRows := (Functor.whiskeringRight SimplexCategoryᵒᵖ SSet.{u} TopCat.{u}).obj
      realization
    change realizeRows.map (TopologyBisimplicialSpec.rows.map f) ≫
        realizeRows.map (actualRelativeRowsIso L R').hom =
      realizeRows.map (actualRelativeRowsIso L R).hom ≫
        realizeRows.map (Functor.whiskerRight b (L.nerve 1))
    rw [← realizeRows.map_comp, ← realizeRows.map_comp]
    exact congrArg realizeRows.map (actualRelativeRowsIso_natural L R R' b)
  change bisimplicialRealization.map f ≫ e'.hom.app Y ≫ F.map ψ =
    (e'.hom.app X ≫ F.map φ) ≫ F.map β
  rw [← Category.assoc (bisimplicialRealization.map f), he', Category.assoc, Category.assoc,
    ← F.map_comp, hφ, F.map_comp]

private theorem constantChart (L : VerticalConstruction.{u}) (R : RelativeModels B U)
    (n : SimplexCategory) (t : SimplexCategory.toTop.{u}.obj n)
    (x : (L.space 1).obj (.of R.ambient)) :
    realizationInclusion (R.relative ⋙ L.space 1) n ((L.space 1).map (R.constants.app (op n)) x, t) =
      realizedConstants R L 1 x := by
  let F := R.relative ⋙ L.space 1
  let α : n ⟶ ⦋0⦌ := default
  have hn := R.constants.naturality α.op
  change 𝟙 _ ≫ R.constants.app (op n) = R.constants.app (op ⦋0⦌) ≫ R.relative.map α.op at hn
  rw [Category.id_comp] at hn
  have ht : SimplexCategory.toTop.{u}.map α t = HomotopyColimitSpec.simplexFirstVertex ⦋0⦌ := by
    apply ULift.ext
    exact Subsingleton.elim (α := StdSimplex ℝ (Fin 1)) _ _
  have hc := ConcreteCategory.congr_hom
    (coend.condition (HomotopyColimitSpec.realizationIntegrand F) α)
    ((L.space 1).map (R.constants.app (op ⦋0⦌)) x, t)
  change realizationInclusion F n
    (F.map α.op ((L.space 1).map (R.constants.app (op ⦋0⦌)) x), t) =
    realizationInclusion F ⦋0⦌
      ((L.space 1).map (R.constants.app (op ⦋0⦌)) x, SimplexCategory.toTop.map α t) at hc
  change realizationInclusion F n _ =
    realizationInclusion F ⦋0⦌ (_, HomotopyColimitSpec.simplexFirstVertex ⦋0⦌)
  rw [ht] at hc
  rw [hn, Functor.map_comp]
  exact hc

private theorem relativeRealizationIso_constants (L : VerticalConstruction.{u}) (R : RelativeModels B U)
    (e : bisimplicialRealization.{u} ≅ iteratedRealization.{u})
    (he : ∀ (X : BisimplicialSet.{u}) (n : SimplexCategory)
      (x : X.obj (op n, op n)) (t : SimplexCategory.toTop.{u}.obj n),
      e.hom.app X (simplexMap (X := bisimplicialDiagonal.obj X) x t) =
        iteratedChart X n (simplexMap (X := (TopologyBisimplicialSpec.rows.obj X).obj (op n)) x t, t)) :
    realization.map (actualConstantMap L R) ≫ (relativeRealizationIso L R e).hom =
      realizedConstants R L 1 := by
  let X := actualRelativeNerve L R
  let F := realizedRows.obj X
  let φ : F ⟶ R.relative ⋙ L.space 1 :=
    Functor.whiskerRight (actualRelativeRowsIso L R).hom realization
  ext y : 1
  obtain ⟨n, x, t, rfl⟩ := Topology.exists_simplexMap_eq ((firstNerve L).obj (.of R.ambient)) y
  let z : X.obj (op n, op n) := (actualConstantMap L R).app (op n) x
  change realizeSimplicialSpace.map φ (simplicialSpaceRealizationIso.inv.app F
    (e.hom.app X (realization.map (actualConstantMap L R) (simplexMap x t)))) = _
  rw [simplexMap_naturality_apply (actualConstantMap L R) x t, he X n z t]
  have hchart (q : F.obj (op n)) :
      simplicialSpaceRealizationIso.inv.app F (iteratedChart X n (q, t)) =
        realizationInclusion F n (q, t) :=
    (ConcreteCategory.congr_hom
      ((Iso.comp_inv_eq (simplicialSpaceRealizationIso.app F)).mpr
        (simplicialSpaceRealizationIso_onCharts F n).symm) (q, t))
  rw [hchart]
  let y := simplexMap (X := (TopologyBisimplicialSpec.rows.obj X).obj (op n)) z t
  have hmap : realizeSimplicialSpace.map φ (realizationInclusion F n (y, t)) =
      realizationInclusion (R.relative ⋙ L.space 1) n ((φ.app (op n)) y, t) :=
    ConcreteCategory.congr_hom (HomotopyColimitSpec.realizationInclusion_naturality φ n) (y, t)
  rw [hmap]
  change realizationInclusion (R.relative ⋙ L.space 1) n
    ((φ.app (op n)) (simplexMap (X := (TopologyBisimplicialSpec.rows.obj X).obj (op n)) z t), t) = _
  change realizationInclusion (R.relative ⋙ L.space 1) n
    (realization.map ((actualRelativeRowsIso L R).hom.app (op n))
      (simplexMap (X := (TopologyBisimplicialSpec.rows.obj X).obj (op n)) z t), t) = _
  rw [simplexMap_naturality_apply ((actualRelativeRowsIso L R).hom.app (op n)) z t,
    actualRelativeRowsIso_hom]
  change realizationInclusion (R.relative ⋙ L.space 1) n
      (simplexMap (X := (L.nerve 1).obj (R.relative.obj (op n))) z t, t) = _
  have hz : z = ((firstNerve L).map (R.constants.app (op n))).app (op n) x := rfl
  rw [hz, ← simplexMap_naturality_apply ((firstNerve L).map (R.constants.app (op n))) x t]
  exact constantChart L R n t (simplexMap x t)

end RelativeRealization


section GridComparison

open Waldhausen (WaldhausenStructure)

variable {V V' : Type u} [Category.{u} V] [Category.{u} V'] [Preadditive V] [Preadditive V']
  [HasFiniteBiproducts V] [HasFiniteBiproducts V']
  {B : ExactStructureData V} {B' : ExactStructureData V'}
  {U : ObjectProperty V} {U' : ObjectProperty V'}
  {W : WaldhausenStructure V} {W' : WaldhausenStructure V'}
  {R : RelativeModels B U} {R' : RelativeModels B' U'}
  {F : Entrywise B U W B' U' W'}

/-- The two stages of the cylinder comparison preserve the constant-flag
square, with the endpoint maps identified by the natural simplicial cylinders. -/
private theorem grid_cartesian_iff (C : Comparison B U W) (C' : Comparison B' U' W')
    (h : Comparison.Natural F C C') :
    RealizedCartesian (diagonalMap (nerveOfRowsMap.{u,u} F.isoRows))
      (diagonalMap (nerveOfRowsMap.{u,u} C.constantRows))
      (diagonalMap (nerveOfRowsMap.{u,u} C'.constantRows))
      (diagonalMap (nerveOfRowsMap.{u,u} F.relativeRows)) ↔
    RealizedCartesian (diagonalMap (nerveOfRowsMap.{u,u} F.isoRows))
      (enlarge B W) (enlarge B' W') (diagonalMap F.weakNerve) := by
  obtain ⟨hc, hr, he, hi, hv, hw, hm, hfirst, hsecond⟩ := h
  let α := diagonalMap (nerveOfRowsMap.{u,u} F.isoRows)
  let β := diagonalMap (nerveOfRowsMap.{u,u} F.relativeRows)
  let γ := diagonalMap (F.cylinder false)
  let δ := diagonalMap F.weakNerve
  let p := diagonalMap (nerveOfRowsMap.{u,u} C.constantRows)
  let q := diagonalMap (nerveOfRowsMap.{u,u} C'.constantRows)
  let k := diagonalMap (nerveOfRowsMap.{u,u} C.firstRow ≫ C.exchange.hom ≫ cylinderInclusion B W)
  let k' := diagonalMap (nerveOfRowsMap.{u,u} C'.firstRow ≫ C'.exchange.hom ≫ cylinderInclusion B' W')
  let l := diagonalMap (constantVertical B W)
  let l' := diagonalMap (constantVertical B' W')
  have mapRows {S T Z : Degrees ⥤ Cat.{u,u}} (f : S ⟶ T) (g : T ⟶ Z) :
      nerveOfRowsMap.{u,u} (f ≫ g) = nerveOfRowsMap.{u,u} f ≫ nerveOfRowsMap.{u,u} g := rfl
  have h₁ : p ≫ β = α ≫ q := by
    simpa only [α, β, p, q, mapRows, Functor.map_comp]
      using congrArg (fun s => diagonalMap (nerveOfRowsMap.{u,u} s)) hc
  have hk : k ≫ γ = β ≫ k' := by
    have h₀ := congrArg (fun s => nerveOfRowsMap.{u,u} s) hr
    simp only [mapRows] at h₀
    simp only [k, k', γ, β, Functor.map_comp, Category.assoc]
    simp only [← Functor.map_comp, ← Category.assoc]
    congr 1
    rw [Category.assoc _ _ (F.cylinder false), hi, ← Category.assoc,
      Category.assoc (nerveOfRowsMap.{u,u} C.firstRow), he, ← Category.assoc,
      h₀]
  have hl : l ≫ γ = δ ≫ l' := by
    simpa only [l, γ, δ, l', Functor.map_comp] using congrArg diagonalMap hv
  have h₂ : (p ≫ k) ≫ γ = α ≫ q ≫ k' := by
    rw [Category.assoc, hk, ← Category.assoc, h₁, Category.assoc]
  have h₃ : (enlarge B W ≫ l) ≫ γ = α ≫ enlarge B' W' ≫ l' := by
    rw [Category.assoc, hl, ← Category.assoc]
    exact (congrArg (· ≫ l') hw).trans (Category.assoc _ _ _)
  have hkw : IsWeakEquivalence (realization.map k).hom :=
    weak_comp C.firstRow_weak (weak_comp (weak_iso (bisimplicialDiagonal.mapIso C.exchange))
      C.inclusion_weak)
  have hkw' : IsWeakEquivalence (realization.map k').hom :=
    weak_comp C'.firstRow_weak (weak_comp (weak_iso (bisimplicialDiagonal.mapIso C'.exchange))
      C'.inclusion_weak)
  have first := realizedCartesian_iff h₁.symm h₂.symm (𝟙 _) (𝟙 _) k k'
    (by simp) (Category.id_comp _).symm (Category.id_comp _).symm hk.symm
    (weak_iso (Iso.refl _)) (weak_iso (Iso.refl _)) hkw hkw'
  have last := realizedCartesian_iff hw.symm h₃.symm (𝟙 _) (𝟙 _) l l'
    (by simp [α]) (Category.id_comp _).symm (Category.id_comp _).symm hl.symm
    (weak_iso (Iso.refl _)) (weak_iso (Iso.refl _)) C.constantVertical_weak C'.constantVertical_weak
  have hfirstEnd : SSet.ι₁ ≫ C.compatibility.toFirst = p ≫ k := by
    simpa only [p, k, Functor.map_comp] using C.compatibility.first_one
  have hfirstEnd' : SSet.ι₁ ≫ C'.compatibility.toFirst = q ≫ k' := by
    simpa only [q, k', Functor.map_comp] using C'.compatibility.first_one
  have firstEndpoints := realizedCartesian_iff_endpoints α γ
    C.compatibility.toFirst C'.compatibility.toFirst hfirst.symm
    C.compatibility.zero_weak C'.compatibility.zero_weak
    C.compatibility.one_weak C'.compatibility.one_weak
  rw [C.compatibility.first_zero, C'.compatibility.first_zero, hfirstEnd, hfirstEnd']
    at firstEndpoints
  have secondEndpoints := realizedCartesian_iff_endpoints α γ
    C.compatibility.toSecond C'.compatibility.toSecond hsecond.symm
    C.compatibility.zero_weak C'.compatibility.zero_weak
    C.compatibility.one_weak C'.compatibility.one_weak
  rw [C.compatibility.second_zero, C'.compatibility.second_zero, C.compatibility.second_one,
    C'.compatibility.second_one] at secondEndpoints
  exact first.trans (firstEndpoints.symm.trans (secondEndpoints.trans last.symm))

private theorem actualConstants_natural (L : VerticalConstruction.{u})
    (a : (relativeCat R.ambient) ⟶ relativeCat R'.ambient)
    (b : R.relative ⟶ R'.relative)
    (hab : ∀ n, R.constants.app n ≫ b.app n = a ≫ R'.constants.app n) :
    actualConstants L R ≫ actualRelativeMap L b =
      repeatRowsMap ((verticalStages L).map a) ≫ actualConstants L R' := by
  apply NatTrans.ext
  funext p
  exact congrArg (fun k => k.app p.2) ((verticalStages L).congr_map (hab p.1))

private theorem realizedRowMaps_comm {P X T Y : Degrees ⥤ Cat.{u,u}}
    {a : P ⟶ X} {b : P ⟶ T} {f : X ⟶ Y} {g : T ⟶ Y} (h : a ≫ f = b ≫ g) :
    bisimplicialRealization.map (nerveOfRowsMap.{u,u} a) ≫
        bisimplicialRealization.map (nerveOfRowsMap.{u,u} f) =
      bisimplicialRealization.map (nerveOfRowsMap.{u,u} b) ≫
        bisimplicialRealization.map (nerveOfRowsMap.{u,u} g) := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (fun k => bisimplicialRealization.map (nerveOfRowsMap.{u,u} k)) h

/-- The ordinary relative realization and the diagonal grid comparison
induce the same square on the actual constant flags. -/
private theorem relative_cartesian_to_grid (L : VerticalConstruction.{u})
    (C : Comparison B U W) (C' : Comparison B' U' W')
    (G : GridComparison L R W) (G' : GridComparison L R' W')
    (hC : G.Constants C) (hC' : G'.Constants C')
    (a : relativeCat R.ambient ⟶ relativeCat R'.ambient)
    (b : R.relative ⟶ R'.relative)
    (ha : ∀ n, R.constants.app n ≫ b.app n = a ≫ R'.constants.app n)
    (hnr : G.relative ≫ F.relativeRows = actualRelativeMap L b ≫ G'.relative)
    (hni : stageNerveMap G.iso ≫ (let φ := diagonalMap (nerveOfRowsMap.{u,u} F.isoRows); φ) =
      stageNerveMap ((verticalStages L).map a) ≫ stageNerveMap G'.iso)
    (hcc : C.constantRows ≫ F.relativeRows = F.isoRows ≫ C'.constantRows)
    (h : Cartesian ((L.space 1).map a) (realizedConstants R L 1) (realizedConstants R' L 1)
      (realizeSimplicialSpace.map (Functor.whiskerRight b (L.space 1)))) :
    RealizedCartesian (diagonalMap (nerveOfRowsMap.{u,u} F.isoRows))
      (diagonalMap (nerveOfRowsMap.{u,u} C.constantRows))
      (diagonalMap (nerveOfRowsMap.{u,u} C'.constantRows))
      (diagonalMap (nerveOfRowsMap.{u,u} F.relativeRows)) := by
  obtain ⟨e, he⟩ := Topology.diagonalIteratedComparison.{u}
  let r := realization.map (actualConstantMap L R)
  let r' := realization.map (actualConstantMap L R')
  let s := bisimplicialRealization.map (nerveOfRowsMap.{u,u} (actualRelativeMap L b))
  let i := realization.map (stageNerveMap G.iso)
  let i' := realization.map (stageNerveMap G'.iso)
  let j := bisimplicialRealization.map (nerveOfRowsMap.{u,u} G.relative)
  let j' := bisimplicialRealization.map (nerveOfRowsMap.{u,u} G'.relative)
  have hDiag : ((L.space 1).map a) ≫ r' = r ≫ s :=
    realizedRowMaps_comm (actualConstants_natural L a b ha).symm
  have sourceCartesian : Cartesian ((L.space 1).map a) r r' s :=
    (cartesian_iff hDiag h.choose (𝟙 _) (𝟙 _)
      (relativeRealizationIso L R e).hom (relativeRealizationIso L R' e).hom
      (by simp) (by rw [Category.id_comp]; exact relativeRealizationIso_constants L R e he)
      (by rw [Category.id_comp]; exact relativeRealizationIso_constants L R' e he)
      (relativeRealizationIso_natural L e b)
      (weakTop_iso (Iso.refl _)) (weakTop_iso (Iso.refl _))
      (weakTop_iso (relativeRealizationIso L R e))
      (weakTop_iso (relativeRealizationIso L R' e))).mpr h
  refine (cartesian_iff hDiag ?_ i i' j j' ?_ ?_ ?_ ?_
    G.iso_realized G'.iso_realized G.relative_diagonal G'.relative_diagonal).mp sourceCartesian
  · exact realizedRowMaps_comm hcc.symm
  · have hn := congrArg realization.map hni.symm
    simp only [Functor.map_comp] at hn
    exact hn
  · exact realizedRowMaps_comm hC
  · exact realizedRowMaps_comm hC'
  · exact realizedRowMaps_comm hnr.symm

private theorem grid_cartesian_to_stages (L : VerticalConstruction.{u})
    (G : GridComparison L R W) (G' : GridComparison L R' W')
    (a : relativeCat R.ambient ⟶ relativeCat R'.ambient)
    (d : relativeCat W ⟶ relativeCat W')
    (b : relativeCat R.ambient ⟶ relativeCat W)
    (f : relativeCat R'.ambient ⟶ relativeCat W')
    (h : a ≫ f = b ≫ d)
    (ha : stageNerveMap G.iso ≫ (let φ := diagonalMap (nerveOfRowsMap.{u,u} F.isoRows); φ) =
      stageNerveMap ((verticalStages L).map a) ≫ stageNerveMap G'.iso)
    (hd : stageNerveMap G.weak ≫ (let φ := diagonalMap F.weakNerve; φ) =
      stageNerveMap ((verticalStages L).map d) ≫ stageNerveMap G'.weak)
    (hb : stageNerveMap G.iso ≫ enlarge B W =
      stageNerveMap ((verticalStages L).map b) ≫ stageNerveMap G.weak)
    (hf : stageNerveMap G'.iso ≫ enlarge B' W' =
      stageNerveMap ((verticalStages L).map f) ≫ stageNerveMap G'.weak)
    (hc : enlarge B W ≫ diagonalMap F.weakNerve =
      diagonalMap (nerveOfRowsMap.{u,u} F.isoRows) ≫ enlarge B' W') :
    RealizedCartesian (diagonalMap (nerveOfRowsMap.{u,u} F.isoRows))
      (enlarge B W) (enlarge B' W') (diagonalMap F.weakNerve) →
    Cartesian ((L.space 1).map a) ((L.space 1).map b) ((L.space 1).map f)
      ((L.space 1).map d) := by
  have h' : (firstNerve L).map a ≫ (firstNerve L).map f =
      (firstNerve L).map b ≫ (firstNerve L).map d := by
    rw [← Functor.map_comp, ← Functor.map_comp, h]
  exact (realizedCartesian_iff h' hc.symm
    (stageNerveMap G.iso) (stageNerveMap G'.iso) (stageNerveMap G.weak) (stageNerveMap G'.weak)
    ha.symm hb.symm hf.symm hd.symm G.iso_realized G'.iso_realized
    G.weak_realized G'.weak_realized).mpr

end GridComparison

section BoundedComparison

open Waldhausen (WaldhausenStructure)
open Waldhausen.SConstructionSpec (normalizeZeros normalize_isExact normalizedObj exactComposite)
open Specs.ComplexCylinder (acyclicObjects)
open Specs.LocalizationRelativeInclusion (inclusionOfAcyclic)

variable {E : Type u} [Category.{u} E] [Preadditive E] [HasFiniteBiproducts E]
  {A : Type u'} [Category.{v'} A] [Abelian A] {D : ExactStructure E} {i : E ⥤ A}
  [i.Additive]

private theorem normalizeZeros_eq_of_zero_eq {C : Type u} [Category.{u} C]
    {W V : WaldhausenStructure C} (h : W.zero = V.zero) :
    normalizeZeros W = normalizeZeros V := by
  cases W
  cases V
  cases h
  rfl

private def normalizeBetween {C : Type u} [Category.{u} C]
    (W V : WaldhausenStructure C) (hc : W.cofibrations = V.cofibrations)
    (hw : W.weakEquivalences = V.weakEquivalences) : relativeCat W ⟶ relativeCat V :=
  ⟨normalizeZeros V, exactComposite (exact_identity_of_properties W V hc hw) (normalize_isExact V),
    ite_eq_left W.zeroIsZero⟩

private def relativeExactMap {C D : Type u} [Category.{u} C] [Category.{u} D]
    {W : WaldhausenStructure C} {V : WaldhausenStructure D}
    (f : WaldhausenCat.of W ⟶ WaldhausenCat.of V) : relativeCat W ⟶ relativeCat V :=
  ⟨f.functor, f.exactness, f.zero⟩

private def normalizedWeakInclusion (h : Embedding D i) [i.Full] [i.Faithful]
    {W : WaldhausenStructure (BoundedAcyclic i)} {V : WaldhausenStructure (Bounded i)}
    (hc : W.cofibrations = cofibrations D) (hc' : V.cofibrations = cofibrations D)
    (hw : W.weakEquivalences = w) (hw' : V.weakEquivalences = w) :
    relativeCat W ⟶ relativeCat V := by
  let Q := localizationComplexSquare h
  let incl := inclusionOfAcyclic i
  refine ⟨incl ⋙ normalizeZeros V, ?_, ite_eq_left (incl.map_isZero W.zeroIsZero)⟩
  have h₀ := exact_identity_of_properties W Q.acyclicQuasiIso
    (hc.trans Q.acyclicQuasiIso_cof.symm) (hw.trans Q.acyclicQuasiIso_weak.symm)
  have h₁ := exact_identity_of_properties Q.boundedQuasiIso V
    (Q.boundedQuasiIso_cof.trans hc'.symm) (Q.boundedQuasiIso_weak.trans hw'.symm)
  have hI : Exact Q.acyclicQuasiIso Q.boundedQuasiIso incl := Q.bottom.exactness
  have hMap := exactComposite h₀ (exactComposite hI (exactComposite h₁ (normalize_isExact V)))
  simpa only [Functor.id_comp, Functor.comp_id] using hMap

/-- Compare the square with normalized entries to the literal inclusion
and identity functors of the localization square. -/
private theorem normalizedCartesian_to_firstLevel
    [RelativeSModels.{u}] (S : WaldhausenSpectrumStructure.{u}) (Q : ComplexSquare i D)
    {V₀ : WaldhausenStructure (BoundedAcyclic i)} {V₁ : WaldhausenStructure (Bounded i)}
    {W₀ : WaldhausenStructure (BoundedAcyclic i)} {W₁ : WaldhausenStructure (Bounded i)}
    (hc₀ : V₀.cofibrations = cofibrations D) (hc₁ : V₁.cofibrations = cofibrations D)
    (hc₂ : W₀.cofibrations = cofibrations D) (hc₃ : W₁.cofibrations = cofibrations D)
    (hv₀ : V₀.weakEquivalences = v) (hv₁ : V₁.weakEquivalences = v)
    (hw₀ : W₀.weakEquivalences = w) (hw₁ : W₁.weakEquivalences = w)
    (hz₀ : W₀.zero = V₀.zero) (hz₁ : W₁.zero = V₁.zero)
    (a : relativeCat V₀ ⟶ relativeCat V₁) (b : relativeCat V₀ ⟶ relativeCat W₀)
    (f : relativeCat V₁ ⟶ relativeCat W₁) (g : relativeCat W₀ ⟶ relativeCat W₁)
    (ha : a.val = inclusionOfAcyclic i ⋙ normalizeZeros V₁)
    (hb : b.val = 𝟭 _) (hf : f.val = 𝟭 _)
    (hg : g.val = inclusionOfAcyclic i ⋙ normalizeZeros W₁)
    (hs : a ≫ f = b ≫ g)
    (hcart : let T := RelativeFlagFibers.verticalConstruction.{u}.space 1
      Cartesian (T.map a) (T.map b) (T.map f) (T.map g)) :
    LocalizationLevelCartesian S Q 1 := by
  let L := RelativeFlagFibers.verticalConstruction.{u}
  let T := L.space 1
  let A := relativeExactMap Q.top
  let B := relativeExactMap Q.left
  let F := relativeExactMap Q.right
  let G := relativeExactMap Q.bottom
  let np := normalizeBetween Q.acyclicIso V₀ (Q.acyclicIso_cof.trans hc₀.symm)
    (Q.acyclicIso_weak.trans hv₀.symm)
  let nx := normalizeBetween Q.boundedIso V₁ (Q.boundedIso_cof.trans hc₁.symm)
    (Q.boundedIso_weak.trans hv₁.symm)
  let nt := normalizeBetween Q.acyclicQuasiIso W₀ (Q.acyclicQuasiIso_cof.trans hc₂.symm)
    (Q.acyclicQuasiIso_weak.trans hw₀.symm)
  let ny := normalizeBetween Q.boundedQuasiIso W₁ (Q.boundedQuasiIso_cof.trans hc₃.symm)
    (Q.boundedQuasiIso_weak.trans hw₁.symm)
  have ha' : A ≫ nx = np ≫ a := by
    apply Subtype.ext
    change Q.top.functor ⋙ normalizeZeros V₁ = normalizeZeros V₀ ⋙ a.val
    rw [Q.top_functor, ha]
    exact (normalizeZeros_absorb_source _ _ _ (fun _ => (inclusionOfAcyclic i).map_isZero)).symm
  have hb' : B ≫ nt = np ≫ b := by
    apply Subtype.ext
    change Q.left.functor ⋙ normalizeZeros W₀ = normalizeZeros V₀ ⋙ b.val
    rw [Q.left_functor, hb, Functor.id_comp, Functor.comp_id, normalizeZeros_eq_of_zero_eq hz₀]
  have hf' : F ≫ ny = nx ≫ f := by
    apply Subtype.ext
    change Q.right.functor ⋙ normalizeZeros W₁ = normalizeZeros V₁ ⋙ f.val
    rw [Q.right_functor, hf, Functor.id_comp, Functor.comp_id, normalizeZeros_eq_of_zero_eq hz₁]
  have hg' : G ≫ ny = nt ≫ g := by
    apply Subtype.ext
    change Q.bottom.functor ⋙ normalizeZeros W₁ = normalizeZeros W₀ ⋙ g.val
    rw [Q.bottom_functor, hg]
    exact (normalizeZeros_absorb_source _ _ _ (fun _ => (inclusionOfAcyclic i).map_isZero)).symm
  have hsrc : A ≫ F = B ≫ G :=
    Subtype.ext (congrArg StrictExact.functor (localizationComplexSquare_comm Q))
  have hcart' : Cartesian (T.map A) (T.map B) (T.map F) (T.map G) := by
    have Hmap {X Y Z V : RCat} {p : X ⟶ Y} {q : Y ⟶ Z} {r : X ⟶ V} {s : V ⟶ Z}
        (e : p ≫ q = r ≫ s) : T.map p ≫ T.map q = T.map r ≫ T.map s := by
      rw [← T.map_comp, ← T.map_comp, e]
    apply (cartesian_iff (Hmap hsrc) (Hmap hs) (T.map np) (T.map nx) (T.map nt) (T.map ny)
      (Hmap ha') (Hmap hb') (Hmap hf') (Hmap hg') ?_ ?_ ?_ ?_).mpr hcart
    · exact normalizeZeros_vertical_weak _ _ (Q.acyclicIso_cof.trans hc₀.symm)
        (Q.acyclicIso_weak.trans hv₀.symm) L 1
    · exact normalizeZeros_vertical_weak _ _ (Q.boundedIso_cof.trans hc₁.symm)
        (Q.boundedIso_weak.trans hv₁.symm) L 1
    · exact normalizeZeros_vertical_weak _ _ (Q.acyclicQuasiIso_cof.trans hc₂.symm)
        (Q.acyclicQuasiIso_weak.trans hw₀.symm) L 1
    · exact normalizeZeros_vertical_weak _ _ (Q.boundedQuasiIso_cof.trans hc₃.symm)
        (Q.boundedQuasiIso_weak.trans hw₁.symm) L 1
  change Cartesian ((L.space 1).map A) ((L.space 1).map B)
    ((L.space 1).map F) ((L.space 1).map G) at hcart'
  have hL : L.space 1 = toSpectrumWaldhausen ⋙ iteratedRealization 1 :=
    congrArg (fun N => N ⋙ realization) (verticalNerve_eq_iteratedNerve 1)
  rw [hL] at hcart'
  exact hcart'.choose_spec

set_option maxHeartbeats 1200000 in
private theorem localizationFirstLevel (h : Embedding D i)
    [RelativeSModels.{u}] (S : WaldhausenSpectrumStructure.{u}) :
    LocalizationLevelCartesian S (localizationComplexSquare h) 1 := by
  let := h.full
  let := h.faithful
  let := hasFiniteBiproducts (window := none) (acyclic := true) h
  let := hasFiniteBiproducts (window := none) (acyclic := false) h
  let B₀ := exactStructure (window := none) (acyclic := true) h
  let B₁ := exactStructure (window := none) (acyclic := false) h
  let L := RelativeFlagFibers.verticalConstruction.{u}
  obtain ⟨ext₀, ext₁, z₀, z₁, a, r, β, ha, hr, _, hβ, hconst, hwβ, h₀, h₁⟩ :=
    localizationRelativeInclusion D i h
  let R₀ := RelativeFlagFibers.relativeModels B₀ (acyclicObjects i true) ext₀ z₀
  let R₁ := RelativeFlagFibers.relativeModels B₁ (acyclicObjects i false) ext₁ z₁
  let W₀ := waldhausenQuasiIso (window := none) (acyclic := true) h
  let W₁ := waldhausenQuasiIso (window := none) (acyclic := false) h
  have hz₀ : W₀.zero = R₀.ambient.zero := R₀.ambient_model.1.symm
  have hz₁ : W₁.zero = R₁.ambient.zero := R₁.ambient_model.1.symm
  have hcof₀ : (fun _ _ f => ExactStructureData.IsFirstLeg B₀.IsConflation f) = cofibrations D :=
    funext fun _ => funext fun _ => funext fun f => propext (cofibrations_iff h f).symm
  have hcof₁ : (fun _ _ f => ExactStructureData.IsFirstLeg B₁.IsConflation f) = cofibrations D :=
    funext fun _ => funext fun _ => funext fun f => propext (cofibrations_iff h f).symm
  let d := normalizedWeakInclusion h (W := W₀) (V := W₁) rfl rfl rfl rfl
  let F := Complexes.LocalizationCylinderNerves.canonicalAcyclicEntrywise h B₀ B₁ rfl rfl
    W₀ W₁ rfl rfl
  have hda : d.val = F.val.functor := F.property.symm
  have haa : a.val = F.val.functor := by
    rw [ha, F.property, normalizeZeros_eq_of_zero_eq hz₁]
  obtain ⟨P, hP⟩ := Complexes.LocalizationCylinderNerves.naturalBoundedComparison.{u,u,u',v'}
  let C₀ := P h true B₀ rfl W₀ rfl
  let C₁ := P h false B₁ rfl W₁ rfl
  have hC : Comparison.Natural F.val C₀ C₁ :=
    hP h h true false B₀ B₁ rfl rfl W₀ W₁ rfl rfl F.val
  obtain ⟨J, hJ⟩ := Complexes.LocalizationSGrid.comparison.{u,u',v'} L
  let G₀ := J h true B₀ rfl R₀ W₀ rfl hcof₀.symm hz₀
  let G₁ := J h false B₁ rfl R₁ W₁ rfl hcof₁.symm hz₁
  have hG₀ := hJ h h true false B₀ B₁ rfl rfl R₀ R₁ W₀ W₁ rfl rfl hcof₀.symm hcof₁.symm hz₀ hz₁
  have hG₁ := hJ h h false false B₁ B₁ rfl rfl R₁ R₁ W₁ W₁ rfl rfl hcof₁.symm hcof₁.symm hz₁ hz₁
  obtain ⟨b, hb, hbgrid⟩ := hG₀.2.2.1
  obtain ⟨f, hf, hfgrid⟩ := hG₁.2.2.1
  have hs : a ≫ f = b ≫ d := by
    apply Subtype.ext
    change a.val ⋙ f.val = b.val ⋙ d.val
    rw [haa, hf, hb, hda, Functor.comp_id, Functor.id_comp]
  obtain ⟨hnr, hni, hnd⟩ := hG₀.2.2.2 F.val a d r haa hda
    (fun n => (hr n).trans (by rw [haa]))
  have hrel : Cartesian ((L.space 1).map a) (realizedConstants R₀ L 1) (realizedConstants R₁ L 1)
      (realizeSimplicialSpace.map (Functor.whiskerRight r (L.space 1))) := by
    obtain ⟨e, he⟩ := realizedRelativeSquare R₀ R₁ L 1 h₀ h₁ a r β hβ hconst hwβ
    exact ⟨e.symm, he⟩
  have hgrid := relative_cartesian_to_grid (F := F.val) L C₀ C₁ G₀ G₁
    (hG₀.2.1 C₀) (hG₁.2.1 C₁) a r hconst hnr hni hC.1 hrel
  have hwgrid := (grid_cartesian_iff C₀ C₁ hC).mp hgrid
  have hstage := grid_cartesian_to_stages (F := F.val) L G₀ G₁ a d b f hs hni hnd
    hbgrid hfgrid hC.2.2.2.2.2.1 hwgrid
  exact normalizedCartesian_to_firstLevel S (localizationComplexSquare h)
    (R₀.ambient_model.2.1.trans hcof₀) (R₁.ambient_model.2.1.trans hcof₁) rfl rfl
    R₀.ambient_model.2.2 R₁.ambient_model.2.2 rfl rfl hz₀ hz₁ a b f d ha hb hf rfl hs hstage

end BoundedComparison

end FirstRealization

/-- Localization of bounded complexes for ambient quasi-isomorphisms. -/
theorem boundedComplexLocalization : Statement.{u,u',v'} := by
  obtain ⟨M, _, _, _, _, hconn, _, _, S, _⟩ := Waldhausen.connectiveSpectrumConstruction.{u}
  let := M
  obtain ⟨_, _, _, hpath, hpi, _⟩ := hconn
  have hpositive (C : WaldhausenCat.{u}) (r : ℕ) :
      PathConnectedSpace (spectrumSpace C (r + 1)) ∧
      ∀ d, d < r → Subsingleton (PiSucc d (spectrumBasepoint C (r + 1))) :=
    ⟨hpath C r, hpi C r⟩
  refine ⟨M, S, hpositive, ?_⟩
  intro E _ _ _ A _ _ D i h
  let := h.additive
  exact ⟨localizationComplexSquare h,
    localizationSquare_of_firstLevel S _ hpositive (localizationFirstLevel h S)⟩

end KTheoryFoundations.BoundedComplexes
