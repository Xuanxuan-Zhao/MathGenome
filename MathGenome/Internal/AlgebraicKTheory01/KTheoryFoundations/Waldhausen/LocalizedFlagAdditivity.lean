import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Waldhausen.LocalizedFlagAdditivity
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.FlagAdditivity
import Batteries.Tactic.OpenPrivate

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u uL vL

namespace KTheoryFoundations.Waldhausen

open LocalizedFlagAdditivitySpec
open RelativeCofibrationSpec
open SConstructionSpec (normalize_isExact)
open _root_.Specs.KTheoryFoundations.Waldhausen (exactFunctor)

local notation "Exact" => _root_.Specs.KTheoryFoundations.Waldhausen.isExact

open private family_pushout from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.RelativeCofibrations

theorem pairedFunctorExact : PairedFunctorExact.{u} := by
  intro C D _ _ W V P hP F G hF hG
  have h (j : Fin 2) : Exact W V (if j = 0 then F else G) := by
    split <;> assumption
  refine ⟨P.zeroIsZero.of_iso ?_, ?_, ?_, ?_⟩
  · apply Pi.isoMk
    intro j
    apply (h j).1.iso
    rw [hP.1]
    exact V.zeroIsZero
  · intro X Y f hf
    exact (hP.2.1 _ _ _).mpr fun j => (h j).2.1 f hf
  · intro X Y f hf
    exact (hP.2.2 _ _ _).mpr fun j => (h j).2.2.1 f hf
  · intro X Y Z T i f j k hi hp
    exact family_pushout fun t => (h t).2.2.2 hi hp

section Assignment

variable {L : Type uL} [Category.{vL} L]
variable (A : StrictExactAssignment.{u, uL, vL} L)
variable {C D E : Type u} [Category.{u} C] [Category.{u} D] [Category.{u} E]
variable {W : WaldhausenStructure C} {V : WaldhausenStructure D} {U : WaldhausenStructure E}

/-- Naturality of the canonical isomorphism from an exact functor to its normalized form. -/
private def normalizationOf (F : C ⥤ D) (V : WaldhausenStructure D) :
    F ≅ F ⋙ normalizeZeros V :=
  NatIso.ofComponents (fun X => normalizationIso V (F.obj X)) (fun f => by
    change F.map f ≫ _ = _ ≫ ((normalizationIso V _).inv ≫ F.map f ≫ _)
    simp)

private theorem ordinaryMap_eq_strict (hIso : RespectsNaturalIso A)
    {F : C ⥤ D} (hF : Exact W V F) (z : F.obj W.zero = V.zero) :
    ordinaryMap A hF = A.map hF z :=
  hIso (exactComposite hF (normalize_isExact V)) hF (ite_eq_left hF.1) z
    (normalizationOf F V).symm

private theorem ordinaryMap_id (hIso : RespectsNaturalIso A) (h : Exact W W (𝟭 C)) :
    ordinaryMap A h = 𝟙 (A.obj W) :=
  (ordinaryMap_eq_strict A hIso h rfl).trans (A.map_id W h)

private theorem ordinaryMap_comp (hIso : RespectsNaturalIso A)
    {F : C ⥤ D} {G : D ⥤ E} (hF : Exact W V F) (hG : Exact V U G) :
    ordinaryMap A (exactComposite hF hG) = ordinaryMap A hF ≫ ordinaryMap A hG := by
  let F' := F ⋙ normalizeZeros V
  let G' := G ⋙ normalizeZeros U
  have hF' : Exact W V F' := exactComposite hF (normalize_isExact V)
  have hG' : Exact V U G' := exactComposite hG (normalize_isExact U)
  have zF : F'.obj W.zero = V.zero := ite_eq_left hF.1
  have zG : G'.obj V.zero = U.zero := ite_eq_left hG.1
  have e : (F ⋙ G) ⋙ normalizeZeros U = F' ⋙ G' :=
    (congrArg (fun T => F ⋙ T) (normalize_comp hG)).symm
  exact (hIso _ (exactComposite hF' hG') _ ((congrArg G'.obj zF).trans zG)
    (eqToIso e)).trans (A.map_comp hF' hG' zF zG)

private theorem ordinaryMap_iso (hIso : RespectsNaturalIso A)
    {F G : C ⥤ D} (hF : Exact W V F) (hG : Exact W V G) (e : F ≅ G) :
    ordinaryMap A hF = ordinaryMap A hG :=
  hIso (exactComposite hF (normalize_isExact V)) (exactComposite hG (normalize_isExact V))
    (ite_eq_left hF.1) (ite_eq_left hG.1) (Functor.isoWhiskerRight e (normalizeZeros V))

private theorem splitEquations (hIso : RespectsNaturalIso A) {n : ℕ} (M : FlagModel W n)
    (hQ : IsIso (strictQuotientsMap A M)) :
    ordinaryMap A M.quotientsExact ≫ ordinaryMap A M.splitExact = 𝟙 _ ∧
      ordinaryMap A M.splitExact ≫ ordinaryMap A M.quotientsExact = 𝟙 _ := by
  let q := ordinaryMap A M.quotientsExact
  let s := ordinaryMap A M.splitExact
  have hs : s ≫ q = 𝟙 _ :=
    (ordinaryMap_comp A hIso M.splitExact M.quotientsExact).symm.trans
      ((ordinaryMap_iso A hIso _ (exactIdentity M.family)
        (splitFlagQuotientsIso W M.splitData).symm).trans (ordinaryMap_id A hIso _))
  have : IsIso q := by
    change IsIso (ordinaryMap A M.quotientsExact)
    rwa [ordinaryMap_eq_strict A hIso M.quotientsExact
      (FlagAdditivitySpec.successiveQuotients_zero W n _ _ M.isRelative M.isPointwise)]
  refine ⟨(cancel_mono q).mp ?_, hs⟩
  change (q ≫ s) ≫ q = 𝟙 _ ≫ q
  simp only [Category.assoc, hs, Category.comp_id, Category.id_comp]

/-- The end evaluations of a realized sequence are its successive-quotient pair. -/
private def pairedQuotientsIso {F G : C ⥤ D} {H : C ⥤ S V 2}
    (e₁ : F ≅ H ⋙ source V) (e₃ : G ≅ H ⋙ quotient V) :
    pairedFunctor F G ≅ H ⋙ successiveQuotients V 2 := by
  apply NatIso.pi'
  intro j
  refine Fin.cases ?_ (fun j => ?_) j
  · change (if (0 : Fin 2) = 0 then F else G) ≅ H ⋙ source V
    simpa only [ite_true] using e₁
  · have hj : j = 0 := Subsingleton.elim _ _
    subst j
    change (if (1 : Fin 2) = 0 then F else G) ≅ H ⋙ quotient V
    simpa only [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] using e₃

private theorem ordinaryMap_of_sequence (hIso : RespectsNaturalIso A) (M : FlagModel V 2)
    (hQ : IsIso (strictQuotientsMap A M)) {F₁ F₂ F₃ : exactFunctor W V}
    (i : F₁.val ⟶ F₂.val) (p : F₂.val ⟶ F₃.val)
    (hp : _root_.Specs.KTheoryFoundations.Waldhausen.isExactNaturalCofibrationSequence W V i p) :
    ∃ h : Exact W V (sumFunctors M F₁.val F₃.val),
      ordinaryMap A F₂.property = ordinaryMap A h := by
  obtain ⟨H, ⟨e₁, e₂, e₃, _, _⟩, hH⟩ := (exactSequence_iff W V M.relative M.isRelative i p).mp hp
  have hM : Exact M.relative V (middle V) := evalS_exact V 2 M.relative M.isRelative (row 2)
  have hpair := pairedFunctorExact M.isPointwise F₁.property F₃.property
  refine ⟨exactComposite hpair (exactComposite M.splitExact hM), ?_⟩
  let a := ordinaryMap A hH
  let m := ordinaryMap A hM
  let q := ordinaryMap A M.quotientsExact
  let s := ordinaryMap A M.splitExact
  have hmiddle : ordinaryMap A F₂.property = a ≫ m :=
    (ordinaryMap_iso A hIso F₂.property (exactComposite hH hM) e₂).trans
      (ordinaryMap_comp A hIso hH hM)
  have hends : ordinaryMap A hpair = a ≫ q :=
    (ordinaryMap_iso A hIso hpair (exactComposite hH M.quotientsExact)
      (pairedQuotientsIso e₁ e₃)).trans (ordinaryMap_comp A hIso hH M.quotientsExact)
  have hsplit : q ≫ s = 𝟙 _ := (splitEquations A hIso M hQ).1
  calc
    ordinaryMap A F₂.property = a ≫ m := hmiddle
    _ = a ≫ ((q ≫ s) ≫ m) := by rw [hsplit, Category.id_comp]
    _ = (a ≫ q) ≫ (s ≫ m) := by simp only [Category.assoc]
    _ = ordinaryMap A hpair ≫ (s ≫ m) := congrArg (· ≫ (s ≫ m)) hends.symm
    _ = ordinaryMap A (exactComposite hpair (exactComposite M.splitExact hM)) :=
      (congrArg (ordinaryMap A hpair ≫ ·) (ordinaryMap_comp A hIso M.splitExact hM).symm).trans
        (ordinaryMap_comp A hIso hpair (exactComposite M.splitExact hM)).symm

end Assignment

theorem localizedFlagAdditivity : LocalizedFlagAdditivity.{u, uL, vL} := by
  intro L _ A models hIso hQ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro C _ W h
    exact ordinaryMap_id A hIso h
  · intro C D E _ _ _ W V U F G hF hG
    exact ordinaryMap_comp A hIso hF hG
  · intro C D _ _ W V F G hF hG e
    exact ordinaryMap_iso A hIso hF hG e
  · intro C _ W n
    exact splitEquations A hIso (models W n) (hQ W n)
  · intro C D _ _ W V F₁ F₂ F₃ i p hp
    exact ordinaryMap_of_sequence A hIso (models V 2) (hQ V 2) i p hp

/-- The model supplied by the relative (S)-construction and its chosen split flag. -/
def localizedFlagModel {C : Type u} [Category.{u} C] (W : WaldhausenStructure C)
    (n : ℕ) : FlagModel W n :=
  let R := sWaldhausen W n
  let P := familyWaldhausen W (Fin n)
  let hR : IsRelativeStructure W n R := ⟨rfl, rfl, rfl⟩
  let hP : pointwiseFamily W n P := ⟨rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
  ⟨R, P, hR, hP, splitFlag W n, splitFlag_isExact P R hP hR,
    splitFlag_data W n, quotientFunctorExact W n R P hR hP⟩

theorem localizedFlagAdditivityForSplitFlag {L : Type uL} [Category.{vL} L]
    (A : StrictExactAssignment.{u, uL, vL} L) (hIso : RespectsNaturalIso A)
    (hQ : ∀ {C : Type u} [Category.{u} C] (W : WaldhausenStructure C) (n : ℕ),
      IsIso (strictQuotientsMap A (localizedFlagModel W n))) :
    Laws A localizedFlagModel :=
  localizedFlagAdditivity A localizedFlagModel hIso hQ

end KTheoryFoundations.Waldhausen
