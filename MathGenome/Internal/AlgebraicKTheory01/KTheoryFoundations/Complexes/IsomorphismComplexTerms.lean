import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Complexes.IsomorphismComplexTerms
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Complexes.BoundedExactComplexes
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.ExactStructure
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.FlagAdditivity
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BarDelooping
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.ConnectiveSpectrum
noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u u' v'

namespace KTheoryFoundations.BoundedComplexes

open Waldhausen (WaldhausenStructure)
open Waldhausen.ConnectiveSpectrumSpec
open Waldhausen.FlagAdditivitySpec (familyProjection)
open Specs.C10Terms (ExactIsoModel SpectrumFamilyProduct)
open private iso_gluing from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Complexes.BoundedExactComplexes
open private family_pushout family_pushout_app from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.RelativeCofibrations

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false

local notation "Exact" => _root_.Specs.KTheoryFoundations.Waldhausen.isExact

variable {E : Type u} [Category.{u} E] [Preadditive E] [HasFiniteBiproducts E]
variable {A : Type u'} [Category.{v'} A] [Abelian A]
variable {D : ExactStructure E} {i : E ⥤ A} [i.Additive]

private theorem admissibleMono_from_zero (h : Embedding D i)
    {X Y : E} (hz : IsZero X) (f : X ⟶ Y) : D.AdmissibleMono f := by
  refine ⟨Y, 𝟙 Y, hz.eq_of_src _ _, (h.exact_iff _).mpr ?_⟩
  let H := i.map_isZero hz
  apply ShortComplex.Splitting.shortExact
  exact { r := 0
          s := 𝟙 _
          f_r := H.eq_of_src _ _
          s_g := by simp
          id := by simp }

/-- The isomorphism model of the exact category in the embedding. -/
def exactCategoryWaldhausenIso (h : Embedding D i) : WaldhausenStructure E where
  zero := 0
  zeroIsZero := isZero_zero _
  cofibrations := fun _ _ f => D.AdmissibleMono f
  weakEquivalences := MorphismProperty.isomorphisms E
  cofibrations_comp := ⟨fun _ _ h₁ h₂ => D.admissibleMono_comp h₁ h₂⟩
  weakEquivalences_comp := inferInstance
  isomorphisms_le_cofibrations := fun _ _ f hf => by
    haveI : IsIso f := hf
    exact D.admissibleMono_of_iso (D.admissibleMono_id _) (Iso.refl _) (asIso f) (by simp)
  isomorphisms_le_weakEquivalences := le_rfl
  cofibration_from_zero := fun _ f => admissibleMono_from_zero h (isZero_zero E) f
  hasPushout := fun _ f hi => D.hasPushout hi f
  cofibration_of_isPushout := fun sq hf => D.admissibleMono_of_isPushout hf sq
  gluing := fun sq sq' _ _ _ hb hx _ _ ha hv hw => by
    haveI : IsIso _ := ha
    haveI : IsIso _ := hv
    haveI : IsIso _ := hw
    exact iso_gluing sq sq' hb hx (sq.inl_desc _ _ _) (sq.inr_desc _ _ _)

private abbrev termEval (i : E ⥤ A) [i.Additive] (a b j : ℤ) :=
  evaluation i (some (a, b)) false j

private def intervalW (h : Embedding D i) (a b : ℤ) :
    WaldhausenStructure (Interval i a b) :=
  letI := h.full
  letI := h.faithful
  waldhausenIso h

private lemma identity_isExact {C : Type*} [Category* C] (W : WaldhausenStructure C) :
    Exact W W (𝟭 C) :=
  ⟨W.zeroIsZero, fun {_ _} _ h => h, fun {_ _} _ h => h, fun {_ _ _ _ _ _ _ _} _ h => h⟩

private theorem constantZeroExact {C B : Type*} [Category* C] [Category* B]
    (W : WaldhausenStructure C) (V : WaldhausenStructure B) (Z : B) (hZ : IsZero Z) :
    Exact W V ((Functor.const C).obj Z) := by
  refine ⟨hZ, fun {_ _} _ _ => V.cofibrations.id_mem _, fun {_ _} _ _ => V.weakEquivalences.id_mem _, ?_⟩
  intro U X Y P f g p q _ _
  exact IsPushout.id_horiz (𝟙 Z)

private theorem intervalIsZero_of_terms {a b : ℤ} {X : Interval i a b}
    (hX : ∀ j : ℤ, IsZero (X.obj.X j)) : IsZero X := by
  apply (IsZero.iff_id_eq_zero X).mpr
  apply ObjectProperty.hom_ext
  apply HomologicalComplex.Hom.ext
  exact funext fun j => (hX j).eq_of_src _ _

private theorem intervalPushout_of_terms {a b : ℤ}
    {U X Y P : Interval i a b} {f : U ⟶ X} {g : U ⟶ Y} {p : X ⟶ P} {q : Y ⟶ P}
    (hs : ∀ j : ℤ, IsPushout (f.hom.f j) (g.hom.f j) (p.hom.f j) (q.hom.f j)) :
    IsPushout f g p q := by
  apply IsPushout.of_map_of_faithful (objects i (some (a, b)) false).ι
  have w : f.hom ≫ p.hom = g.hom ≫ q.hom :=
    HomologicalComplex.Hom.ext (funext fun j => (hs j).w)
  refine IsPushout.of_isColimit' ⟨w⟩ (HomologicalComplex.isColimitOfEval _ _ fun j => ?_)
  exact (PushoutCocone.isColimitMapCoconeEquiv _ _).symm (hs j).isColimit

private theorem evaluationWaldhausenExact (h : Embedding D i)
    (W : WaldhausenStructure E) (hW : ExactIsoModel D W) (a b j : ℤ) :
    Exact (intervalW h a b) W (termEval i a b j) := by
  let F := termEval i a b j
  letI := h.full
  letI := h.faithful
  refine ⟨F.map_isZero (intervalW h a b).zeroIsZero, ?_, ?_, ?_⟩
  · intro X Y f hf
    rw [hW.1]
    exact (show cofibrations D f from hf) j
  · intro X Y f hf
    haveI : IsIso f := show v f from hf
    exact W.isomorphisms_le_weakEquivalences _ (MorphismProperty.isomorphisms.infer_property _)
  · intro U X Y P f g p q hf hs
    apply IsPushout.of_map_of_faithful i
    exact (map_pushout h hs hf).map (HomologicalComplex.eval A (ComplexShape.up ℤ) j)

/-- Exactness into the interval model can be checked term by term. -/
private theorem exact_into_interval {C : Type*} [Category* C] (WC : WaldhausenStructure C)
    (h : Embedding D i) (W : WaldhausenStructure E) (hW : ExactIsoModel D W)
    {a b : ℤ} (F : C ⥤ Interval i a b)
    (hF : ∀ j, Exact WC W (F ⋙ termEval i a b j)) :
    Exact WC (intervalW h a b) F := by
  refine ⟨intervalIsZero_of_terms (fun j => (hF j).1), ?_, ?_, ?_⟩
  · intro X Y f hf
    change cofibrations D (F.map f)
    intro j
    have hj := (hF j).2.1 f hf
    rw [hW.1] at hj
    exact hj
  · intro X Y f hf
    letI : ∀ j, IsIso ((F.map f).hom.f j) := fun j => by
      have hj := (hF j).2.2.1 f hf
      rw [hW.2] at hj
      exact hj
    haveI : IsIso ((objects i (some (a, b)) false).ι.map (F.map f)) :=
      HomologicalComplex.Hom.isIso_of_components (F.map f).hom
    change IsIso (F.map f)
    exact isIso_of_reflects_iso (F.map f) (objects i (some (a, b)) false).ι
  · intro U X Y P f g p q hf hp
    exact intervalPushout_of_terms fun j => (hF j).2.2.2 hf hp

private theorem exact_into_family [RelativeSModels.{u}] {B : Type u} [Category.{u} B]
    {C : WaldhausenCat.{u}} {W : WaldhausenStructure B} {n : ℕ} {F : B ⥤ (Fin n → C.carrier)}
    (hF : ∀ k, Exact W C.waldhausen (F ⋙ familyProjection C.carrier k)) :
    Exact W (family C n).waldhausen F := by
  refine ⟨?_, fun {_ _} f hf k => (hF k).2.1 f hf, fun {_ _} f hf k => (hF k).2.2.1 f hf, ?_⟩
  · exact { unique_to := fun X => ⟨⟨⟨fun k => (hF k).1.to_ (X k)⟩, fun _ =>
              funext fun k => (hF k).1.eq_of_src _ _⟩⟩
            unique_from := fun X => ⟨⟨⟨fun k => (hF k).1.from_ (X k)⟩, fun _ =>
              funext fun k => (hF k).1.eq_of_tgt _ _⟩⟩ }
  · intro U X Y P f g p q hf hp
    exact family_pushout fun k => (hF k).2.2.2 hf hp

variable [M : RelativeSModels.{u}]

private theorem familyProjection_exact (C : WaldhausenCat.{u}) {n : ℕ} (k : Fin n) :
    Exact (family C n).waldhausen C.waldhausen (familyProjection C.carrier k) := by
  refine ⟨C.waldhausen.zeroIsZero, fun {_ _} _ hf => hf k, fun {_ _} _ hf => hf k, ?_⟩
  intro U X Y P f g p q hf hp
  exact family_pushout_app hf hp k

private theorem placedDegree_exact (C : WaldhausenCat.{u}) (a b j : ℤ)
    [Preadditive C.carrier] [HasFiniteBiproducts C.carrier] :
    Exact (family C (termCount a b)).waldhausen C.waldhausen (placedDegree j) := by
  unfold placedDegree
  split
  · exact familyProjection_exact C _
  · exact constantZeroExact _ _ _ (isZero_zero _)

private theorem termEvaluations_exact (h : Embedding D i) (W : WaldhausenStructure E)
    (hW : ExactIsoModel D W) (a b : ℤ) :
    Exact (intervalW h a b) (family (.of W) (termCount a b)).waldhausen (termEvaluations i a b) :=
  exact_into_family (C := .of W) fun k => evaluationWaldhausenExact h W hW a b (termDegree k)

private theorem placeTerms_exact (h : Embedding D i) (W : WaldhausenStructure E)
    (hW : ExactIsoModel D W) (a b : ℤ) :
    Exact (family (.of W) (termCount a b)).waldhausen (intervalW h a b) (placeTerms i a b) :=
  exact_into_interval _ h W hW _ fun j => placedDegree_exact (.of W) a b j

private theorem extendInterval_exact (h : Embedding D i) (W : WaldhausenStructure E)
    (hW : ExactIsoModel D W) {a b c d : ℤ} (hl : c ≤ a) (hr : b ≤ d) :
    Exact (intervalW h a b) (intervalW h c d) (extendInterval i hl hr) :=
  exact_into_interval _ h W hW _ fun j => evaluationWaldhausenExact h W hW a b j

private theorem padTerms_exact (W : WaldhausenStructure E) (a b c d : ℤ) :
    Exact (family (.of W) (termCount a b)).waldhausen
      (family (.of W) (termCount c d)).waldhausen padTerms :=
  exact_into_family (C := .of W) fun k => placedDegree_exact (.of W) a b (termDegree k)

private theorem oneTermFamily_exact (W : WaldhausenStructure E) (j : ℤ) :
    Exact W (family (.of W) (termCount j j)).waldhausen (oneTermFamily j) :=
  exact_into_family (C := .of W) fun _ => identity_isExact W

private def familyNatIso {B : Type*} [Category* B] {n : ℕ}
    {F G : B ⥤ (Fin n → E)}
    (e : ∀ k, F ⋙ familyProjection E k ≅ G ⋙ familyProjection E k) : F ≅ G :=
  NatIso.ofComponents (fun X => CategoryTheory.Pi.isoMk (fun k => (e k).app X))
    (fun f => funext fun k => (e k).hom.naturality f)

private def placedTermsEvaluationIso (a b : ℤ) :
    placeTerms i a b ⋙ termEvaluations i a b ≅ 𝟭 (Fin (termCount a b) → E) := by
  apply familyNatIso
  intro k
  apply eqToIso
  change placedDegree (termDegree k) = familyProjection E k
  simp [placedDegree, termDegree_mem, familyProjection]

private def placeDegreeIso (a b j : ℤ) :
    termEval i a b j ≅ termEvaluations i a b ⋙ placedDegree j := by
  by_cases hj : a ≤ j ∧ j ≤ b
  · rw [placedDegree, dite_eq_left hj]
    apply eqToIso
    change termEval i a b j = termEval i a b (termDegree (termIndex hj))
    rw [termDegree_termIndex]
  · rw [placedDegree, dite_eq_right hj]
    have hzero (X : Interval i a b) : IsZero ((termEval i a b j).obj X) :=
      X.property.1 j (by omega)
    exact NatIso.ofComponents (fun X => (hzero X).iso (isZero_zero E))
      (fun f => (isZero_zero E).eq_of_tgt _ _)

private def extendIntervalEvaluationIso {a b c d : ℤ} (hl : c ≤ a) (hr : b ≤ d) :
    extendInterval i hl hr ⋙ termEvaluations i c d ≅ termEvaluations i a b ⋙ padTerms :=
  familyNatIso fun k => placeDegreeIso a b (termDegree k)

private def singleEvaluationIso (j : ℤ) :
    single i (some (j, j)) j ⟨le_rfl, le_rfl⟩ ⋙ termEvaluations i j j ≅ oneTermFamily j := by
  apply familyNatIso
  intro k
  have hk : termDegree k = j := le_antisymm (termDegree_mem k).2 (termDegree_mem k).1
  change (HomologicalComplex.single E (ComplexShape.up ℤ) j ⋙
    HomologicalComplex.eval E (ComplexShape.up ℤ) (termDegree k)) ≅ 𝟭 E
  rw [hk]
  exact HomologicalComplex.singleCompEvalIsoSelf E (ComplexShape.up ℤ) j

section Filtration

variable {a b : ℤ}

private def selectedEvaluation (select : ℤ → Prop) [DecidablePred select] (j : ℤ) :
    Interval i a b ⥤ E :=
  if select j then termEval i a b j else (Functor.const (Interval i a b)).obj 0

private def selectedIso (select : ℤ → Prop) [DecidablePred select]
    (j : ℤ) (hj : select j) :
    selectedEvaluation (i := i) (a := a) (b := b) select j ≅ termEval i a b j :=
  eqToIso (ite_eq_left hj)

private def selectedDifferential (select : ℤ → Prop) [DecidablePred select]
    (keep : ℤ → ℤ → Prop) [∀ j k, Decidable (keep j k)]
    (X : Interval i a b) (j k : ℤ) :
    (selectedEvaluation select j).obj X ⟶ (selectedEvaluation select k).obj X :=
  if hj : select j then
    if hk : select k then
      if keep j k then
        ((selectedIso select j hj).app X).hom ≫ X.obj.d j k ≫
          ((selectedIso select k hk).app X).inv
      else 0
    else 0
  else 0

/-- Cut off the terms selected for removal and erase the specified differentials. -/
private def selectTerms (select : ℤ → Prop) [DecidablePred select]
    (keep : ℤ → ℤ → Prop) [∀ j k, Decidable (keep j k)] :
    Interval i a b ⥤ Interval i a b where
  obj X := ⟨{
    X := fun j => (selectedEvaluation select j).obj X
    d := selectedDifferential select keep X
    shape := by
      intro j k hjk
      by_cases hj : select j <;> by_cases hk : select k <;>
        by_cases h : keep j k <;> simp only [selectedDifferential, hj, hk, h, dite_true, dite_false, ite_true, ite_false,
          X.obj.shape _ _ hjk, zero_comp, comp_zero]
    d_comp_d' := by
      intro j k l _ _
      by_cases hj : select j <;> by_cases hk : select k <;> by_cases hl : select l <;>
        by_cases hjk : keep j k <;> by_cases hkl : keep k l <;>
        simp only [selectedDifferential, hj, hk, hl, hjk, hkl, dite_true, dite_false,
          ite_true, ite_false, Category.assoc, Iso.inv_hom_id_assoc, comp_zero, zero_comp,
          HomologicalComplex.d_comp_d_assoc]
  }, ⟨fun j hj => by
        change IsZero ((selectedEvaluation select j).obj X)
        by_cases hs : select j
        · exact (X.property.1 j hj).of_iso ((selectedIso select j hs).app X)
        · simp [selectedEvaluation, hs, isZero_zero],
      by simp⟩⟩
  map {X Y} f := ObjectProperty.homMk {
    f := fun j => (selectedEvaluation select j).map f
    comm' := by
      intro j k _
      change (selectedEvaluation select j).map f ≫ selectedDifferential select keep Y j k =
        selectedDifferential select keep X j k ≫ (selectedEvaluation select k).map f
      by_cases hj : select j <;> by_cases hk : select k <;> by_cases h : keep j k
      all_goals simp only [selectedDifferential, hj, hk, h, dite_true, dite_false,
        ite_true, ite_false, zero_comp, comp_zero]
      have e₁ := (selectedIso (i := i) (a := a) (b := b) select j hj).hom.naturality_assoc f
        (Y.obj.d j k ≫ ((selectedIso select k hk).app Y).inv)
      have e₂ := (selectedIso (i := i) (a := a) (b := b) select k hk).inv.naturality f
      simp only [Category.assoc]
      rw [show (selectedEvaluation select j).map f ≫
            ((selectedIso select j hj).app Y).hom ≫
              Y.obj.d j k ≫ ((selectedIso select k hk).app Y).inv = _ from
          e₁]
      rw [show ((selectedIso select k hk).app X).inv ≫
          (selectedEvaluation select k).map f =
            f.hom.f k ≫ ((selectedIso select k hk).app Y).inv from e₂.symm]
      congr 1
      exact HomologicalComplex.Hom.comm_assoc f.hom j k _
  }
  map_id X := by
    apply ObjectProperty.hom_ext
    ext j
    exact (selectedEvaluation select j).map_id X
  map_comp f g := by
    apply ObjectProperty.hom_ext
    ext j
    exact (selectedEvaluation select j).map_comp f g

private abbrev truncation (j : ℤ) : Interval i a b ⥤ Interval i a b :=
  selectTerms (fun k => j ≤ k) (fun _ _ => True)

private abbrev lowerTerms (j : ℤ) : Interval i a b ⥤ Interval i a b :=
  selectTerms (fun k => k < j) (fun _ _ => False)

private abbrev retainDifferentials (j : ℤ) : Interval i a b ⥤ Interval i a b :=
  selectTerms (fun _ => True) (fun k _ => j ≤ k)

private theorem selectTerms_exact (h : Embedding D i) (W : WaldhausenStructure E)
    (hW : ExactIsoModel D W) (select : ℤ → Prop) [DecidablePred select]
    (keep : ℤ → ℤ → Prop) [∀ j k, Decidable (keep j k)] :
    Exact (intervalW h a b) (intervalW h a b) (selectTerms select keep) := by
  apply exact_into_interval _ h W hW
  intro j
  change Exact (intervalW h a b) W (selectedEvaluation select j)
  unfold selectedEvaluation
  split
  · exact evaluationWaldhausenExact h W hW a b j
  · exact constantZeroExact _ _ _ (isZero_zero E)

private lemma selectedIso_true_app (X : Interval i a b) (k : ℤ) :
    ((selectedIso (fun _ => True) k trivial).app X) = Iso.refl _ := rfl

private def truncationInclusion (j t : ℤ) (ht : t ≤ j) :
    truncation (i := i) (a := a) (b := b) j ⟶ retainDifferentials t where
  app X := ObjectProperty.homMk {
    f := fun k => if hk : j ≤ k then ((selectedIso (fun l => j ≤ l) k hk).app X).hom else 0
    comm' := by
      intro k l hkl
      have hl : k + 1 = l := by simpa [ComplexShape.up] using hkl
      by_cases hk : j ≤ k
      · have hL : j ≤ l := by omega
        have hT : t ≤ k := ht.trans hk
        simp only [truncation, retainDifferentials, selectTerms, selectedDifferential,
          hk, hL, hT, dite_true, ite_true, selectedIso_true_app, Iso.refl_hom, Iso.refl_inv,
          Category.assoc, Category.id_comp, Category.comp_id, Iso.inv_hom_id]
        exact congrArg (((selectedIso (fun l => j ≤ l) k hk).app X).hom ≫ ·)
          (Category.comp_id (X.obj.d k l))
      · simp only [truncation, retainDifferentials, selectTerms, selectedDifferential, hk,
          dite_true, dite_false, zero_comp]
  }
  naturality X Y f := by
    apply ObjectProperty.hom_ext
    ext k
    change (selectedEvaluation (fun l => j ≤ l) k).map f ≫
        (if hk : j ≤ k then ((selectedIso (fun l => j ≤ l) k hk).app Y).hom else 0) =
      (if hk : j ≤ k then ((selectedIso (fun l => j ≤ l) k hk).app X).hom else 0) ≫
        (termEval i a b k).map f
    by_cases hk : j ≤ k
    · simp only [dite_eq_left hk]
      exact (selectedIso (fun l => j ≤ l) k hk).hom.naturality f
    · simp only [hk, dite_false, zero_comp, comp_zero]

private def lowerProjection (j t : ℤ) (ht : j ≤ t + 1) :
    retainDifferentials (i := i) (a := a) (b := b) t ⟶ lowerTerms j where
  app X := ObjectProperty.homMk {
    f := fun k => if hk : k < j then ((selectedIso (fun l => l < j) k hk).app X).inv else 0
    comm' := by
      intro k l hkl
      have hl : k + 1 = l := by simpa [ComplexShape.up] using hkl
      by_cases hL : l < j
      · have hT : ¬ t ≤ k := by omega
        have hK : k < j := by omega
        simp only [retainDifferentials, lowerTerms, selectTerms, selectedDifferential, hL, hT,
          hK, dite_true, ite_false, dite_false, comp_zero, zero_comp]
      · by_cases hK : k < j <;> simp only [retainDifferentials, lowerTerms, selectTerms,
          selectedDifferential, hL, hK, dite_true, ite_false, dite_false, comp_zero, zero_comp]
  }
  naturality X Y f := by
    apply ObjectProperty.hom_ext
    ext k
    change (termEval i a b k).map f ≫
        (if hk : k < j then ((selectedIso (fun l => l < j) k hk).app Y).inv else 0) =
      (if hk : k < j then ((selectedIso (fun l => l < j) k hk).app X).inv else 0) ≫
        (selectedEvaluation (fun l => l < j) k).map f
    by_cases hk : k < j
    · simp only [dite_eq_left hk]
      exact (selectedIso (fun l => l < j) k hk).inv.naturality f
    · simp only [hk, dite_false, zero_comp, comp_zero]

private theorem truncationInclusion_isIso (X : Interval i a b)
    {j t k : ℤ} (ht : t ≤ j) (hk : j ≤ k) :
    IsIso (((truncationInclusion j t ht).app X).hom.f k) := by
  change IsIso (if h : j ≤ k then ((selectedIso (fun l => j ≤ l) k h).app X).hom else 0)
  rw [dite_eq_left hk]
  infer_instance

private theorem lowerProjection_isIso (X : Interval i a b)
    {j t k : ℤ} (ht : j ≤ t + 1) (hk : k < j) :
    IsIso (((lowerProjection j t ht).app X).hom.f k) := by
  change IsIso (if h : k < j then ((selectedIso (fun l => l < j) k h).app X).inv else 0)
  rw [dite_eq_left hk]
  infer_instance

private theorem unselected_isZero (X : Interval i a b) (select : ℤ → Prop) [DecidablePred select]
    (k : ℤ) (hk : ¬ select k) : IsZero ((selectedEvaluation select k).obj X) := by
  rw [selectedEvaluation, ite_eq_right hk]
  exact isZero_zero E

private theorem shortExact_of_iso_left {B : Type*} [Category* B] [Preadditive B] [HasZeroObject B]
    (Q : ShortComplex B) [IsIso Q.f] (h : IsZero Q.X₃) : Q.ShortExact :=
  ShortComplex.Splitting.shortExact
    { r := inv Q.f
      s := 0
      f_r := IsIso.hom_inv_id _
      s_g := h.eq_of_src _ _
      id := by simp }

private theorem shortExact_of_iso_right {B : Type*} [Category* B] [Preadditive B] [HasZeroObject B]
    (Q : ShortComplex B) [IsIso Q.g] (h : IsZero Q.X₁) : Q.ShortExact :=
  ShortComplex.Splitting.shortExact
    { r := 0
      s := inv Q.g
      f_r := h.eq_of_src _ _
      s_g := IsIso.inv_hom_id _
      id := by simp }

private theorem truncationSequence_pointwise (h : Embedding D i) (X : Interval i a b)
    (j t : ℤ) (ht : t ≤ j) (ht' : j ≤ t + 1) :
    _root_.Specs.KTheoryFoundations.Waldhausen.isCofibrationSequence (intervalW h a b)
      ((truncationInclusion j t ht).app X) ((lowerProjection j t ht').app X) := by
  letI := h.full
  letI := h.faithful
  let f := (truncationInclusion j t ht).app X
  let p := (lowerProjection j t ht').app X
  have hz : f ≫ p = 0 := by
    apply ObjectProperty.hom_ext
    ext k
    change (if hk : j ≤ k then ((selectedIso (fun l => j ≤ l) k hk).app X).hom else 0) ≫
      (if hk : k < j then ((selectedIso (fun l => l < j) k hk).app X).inv else 0) = 0
    by_cases hk : k < j
    · rw [dite_eq_right (not_le.mpr hk), zero_comp]
    · rw [dite_eq_right hk, comp_zero]
  apply (cofibrationSequence_iff h _ rfl hz).mpr
  intro k
  apply (h.exact_iff _).mpr
  let Q := ((ShortComplex.mk f p hz).map (termEval i a b k)).map i
  change Q.ShortExact
  by_cases hk : j ≤ k
  · letI : IsIso (f.hom.f k) := truncationInclusion_isIso X ht hk
    letI : IsIso Q.f := by change IsIso (i.map (f.hom.f k)); infer_instance
    exact shortExact_of_iso_left Q
      (i.map_isZero (unselected_isZero X (fun l => l < j) k (not_lt.mpr hk)))
  · letI : IsIso (p.hom.f k) := lowerProjection_isIso X ht' (not_le.mp hk)
    letI : IsIso Q.g := by change IsIso (i.map (p.hom.f k)); infer_instance
    exact shortExact_of_iso_right Q
      (i.map_isZero (unselected_isZero X (fun l => j ≤ l) k hk))

private theorem truncationSequence_exact (h : Embedding D i)
    (W : WaldhausenStructure E) (hW : ExactIsoModel D W)
    (j t : ℤ) (ht : t ≤ j) (ht' : j ≤ t + 1) :
    _root_.Specs.KTheoryFoundations.Waldhausen.isExactNaturalCofibrationSequence
      (intervalW h a b) (intervalW h a b)
      (F' := ⟨truncation j, selectTerms_exact h W hW _ _⟩)
      (F := ⟨retainDifferentials t, selectTerms_exact h W hW _ _⟩)
      (F'' := ⟨lowerTerms j, selectTerms_exact h W hW _ _⟩)
      (truncationInclusion j t ht) (lowerProjection j t ht') := by
  refine ⟨fun X => truncationSequence_pointwise h X j t ht ht', ?_⟩
  intro X Y g hg
  let ι := truncationInclusion (i := i) (a := a) (b := b) j t ht
  let hι := (truncationSequence_pointwise h X j t ht ht').1
  letI := (intervalW h a b).hasPushout (ι.app X) ((truncation j).map g) hι
  let sq := IsPushout.of_hasPushout (ι.app X) ((truncation j).map g)
  refine ⟨_, _, _, sq, ?_⟩
  let d := sq.desc ((retainDifferentials t).map g) (ι.app Y) (ι.naturality g).symm
  change cofibrations D d
  intro k
  let F := termEval i a b k
  have hp := (evaluationWaldhausenExact h W hW a b k).2.2.2 hι sq
  change D.AdmissibleMono (F.map d)
  by_cases hk : j ≤ k
  · have hLeft : IsIso (F.map (ι.app X)) := truncationInclusion_isIso X ht hk
    have hRight : IsIso (F.map (ι.app Y)) := truncationInclusion_isIso Y ht hk
    letI := hp.isIso_inr_of_isIso hLeft
    have hcomp : F.map (pushout.inr (ι.app X) ((truncation j).map g)) ≫ F.map d =
        F.map (ι.app Y) := by
      rw [← F.map_comp, sq.inr_desc]
    letI : IsIso (F.map (pushout.inr (ι.app X) ((truncation j).map g)) ≫ F.map d) := by
      rw [hcomp]
      exact hRight
    have hIso : IsIso (F.map d) :=
      IsIso.of_isIso_comp_left (F.map (pushout.inr (ι.app X) ((truncation j).map g))) _
    have hcof := W.isomorphisms_le_cofibrations (F.map d) (show IsIso _ from hIso)
    rw [hW.1] at hcof
    exact hcof
  · have hgzero : IsIso (F.map ((truncation j).map g)) :=
      (unselected_isZero X (fun l => j ≤ l) k hk).isIso
        (unselected_isZero Y (fun l => j ≤ l) k hk) _
    letI := hp.isIso_inl_of_isIso hgzero
    have e : F.map (pushout.inl (ι.app X) ((truncation j).map g)) ≫ F.map d =
        F.map ((retainDifferentials t).map g) := by
      rw [← F.map_comp, sq.inl_desc]
    have hcof : W.cofibrations (F.map ((retainDifferentials t).map g)) :=
      (evaluationWaldhausenExact h W hW a b k).2.1 _
        ((selectTerms_exact h W hW (fun _ => True) (fun l _ => t ≤ l)).2.1 _ hg)
    rw [hW.1] at hcof
    exact D.admissibleMono_of_iso hcof
      (asIso (F.map (pushout.inl (ι.app X) ((truncation j).map g)))) (Iso.refl _) (by simpa using e)

private def retainDifferentialsIsoId :
    retainDifferentials (i := i) (a := a) (b := b) a ≅ 𝟭 (Interval i a b) := by
  let J := objects i (some (a, b)) false
  refine NatIso.ofComponents (fun X => ?_) ?_
  · apply J.fullyFaithfulι.preimageIso
    refine HomologicalComplex.Hom.isoOfComponents
      (C₁ := (retainDifferentials a).obj X |>.obj) (C₂ := X.obj)
      (fun k => Iso.refl (X.obj.X k)) ?_
    intro k l _
    change 𝟙 _ ≫ X.obj.d k l = selectedDifferential (fun _ => True) (fun k _ => a ≤ k)
      X k l ≫ 𝟙 _
    by_cases hk : a ≤ k
    · simp only [selectedDifferential, dite_true, ite_eq_left hk, selectedIso_true_app,
        Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id]
      exact (Category.comp_id (X.obj.d k l)).symm
    · have hz := X.property.1 k (Or.inl (not_le.mp hk))
      simp only [selectedDifferential, dite_true, ite_eq_right hk, Category.id_comp, zero_comp]
      exact hz.eq_of_src _ _
  · intro X Y f
    apply ObjectProperty.hom_ext
    ext k
    exact (Category.comp_id _).trans (Category.id_comp _).symm

private def retainDifferentialsIsoPlace :
    retainDifferentials (i := i) (a := a) (b := b) b ≅ termEvaluations i a b ⋙ placeTerms i a b := by
  let J := objects i (some (a, b)) false
  refine NatIso.ofComponents (fun X => ?_) ?_
  · apply J.fullyFaithfulι.preimageIso
    refine HomologicalComplex.Hom.isoOfComponents (fun k => (placeDegreeIso a b k).app X) ?_
    intro k l hkl
    change _ ≫ (0 : (placedDegree k).obj ((termEvaluations i a b).obj X) ⟶ _) =
      selectedDifferential (fun _ => True) (fun k _ => b ≤ k) X k l ≫ _
    have hl : k + 1 = l := by simpa [ComplexShape.up] using hkl
    by_cases hk : b ≤ k
    · have hz := X.property.1 l (Or.inr (by omega))
      have hd : X.obj.d k l = 0 := hz.eq_of_tgt _ _
      simp only [selectedDifferential, dite_true, ite_eq_left hk, hd, zero_comp, comp_zero]
    · simp only [selectedDifferential, dite_true, ite_eq_right hk, zero_comp, comp_zero]
  · intro X Y f
    apply ObjectProperty.hom_ext
    ext k
    exact (placeDegreeIso a b k).hom.naturality f

open Waldhausen.SConstructionSpec (exactComposite)

private theorem stableMap_retainDifferentials (S : WaldhausenSpectrumStructure.{u})
    (laws : StableSpectrumLaws S) (h : Embedding D i)
    (W : WaldhausenStructure E) (hW : ExactIsoModel D W)
    (j : ℤ) :
    let I := WaldhausenCat.of (intervalW h a b)
    let hF (t : ℤ) : Exact I.waldhausen I.waldhausen (retainDifferentials t) :=
      selectTerms_exact h W hW _ _
    stableMap S (C := I) (D := I) (retainDifferentials j) (hF j) =
      stableMap S (C := I) (D := I) (retainDifferentials (j + 1)) (hF (j + 1)) := by
  dsimp only
  let I := WaldhausenCat.of (intervalW h a b)
  let truncF t : _root_.Specs.KTheoryFoundations.Waldhausen.exactFunctor I.waldhausen I.waldhausen :=
    ⟨truncation t, selectTerms_exact h W hW _ _⟩
  let lowF t : _root_.Specs.KTheoryFoundations.Waldhausen.exactFunctor I.waldhausen I.waldhausen :=
    ⟨lowerTerms t, selectTerms_exact h W hW _ _⟩
  let retF t : _root_.Specs.KTheoryFoundations.Waldhausen.exactFunctor I.waldhausen I.waldhausen :=
    ⟨retainDifferentials t, selectTerms_exact h W hW _ _⟩
  obtain ⟨_, eq⟩ := laws.2.2.2.2 (C := I) (D := I)
    (F₁ := truncF (j + 1)) (F₂ := retF j) (F₃ := lowF (j + 1))
    (truncationInclusion (j + 1) j (by omega)) (lowerProjection (j + 1) j le_rfl)
    (truncationSequence_exact (a := a) (b := b) h W hW (j + 1) j (by omega) le_rfl)
  obtain ⟨_, eq'⟩ := laws.2.2.2.2 (C := I) (D := I)
    (F₁ := truncF (j + 1)) (F₂ := retF (j + 1)) (F₃ := lowF (j + 1))
    (truncationInclusion (j + 1) (j + 1) le_rfl) (lowerProjection (j + 1) (j + 1) (by omega))
    (truncationSequence_exact (a := a) (b := b) h W hW (j + 1) (j + 1) le_rfl (by omega))
  exact eq.trans eq'.symm

private theorem stableMap_terms_inverse (S : WaldhausenSpectrumStructure.{u})
    (laws : StableSpectrumLaws S) (h : Embedding D i) (W : WaldhausenStructure E)
    (hW : ExactIsoModel D W) (hab : a ≤ b) :
    let I := WaldhausenCat.of (intervalW h a b)
    let P := family (WaldhausenCat.of W) (termCount a b)
    let q := stableMap S (C := I) (D := P) (termEvaluations i a b)
      (termEvaluations_exact h W hW a b)
    let z := stableMap S (C := P) (D := I) (placeTerms i a b) (placeTerms_exact h W hW a b)
    q ≫ z = 𝟙 _ ∧ z ≫ q = 𝟙 _ := by
  let I := WaldhausenCat.of (intervalW h a b)
  let P := family (WaldhausenCat.of W) (termCount a b)
  let hQ := termEvaluations_exact h W hW a b
  let hZ := placeTerms_exact h W hW a b
  let hF (j : ℤ) : Exact I.waldhausen I.waldhausen (retainDifferentials j) :=
    selectTerms_exact h W hW _ _
  let K (j : ℤ) := stableMap S (C := I) (D := I) (retainDifferentials j) (hF j)
  have hstep (n : ℕ) : K a = K (a + n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have he : a + (n + 1 : ℕ) = a + (n : ℕ) + 1 := by omega
      rw [he]
      exact ih.trans (stableMap_retainDifferentials S laws h W hW _)
  have hK : K a = K b := by
    simpa only [Int.toNat_of_nonneg (show 0 ≤ b - a by omega), add_sub_cancel] using
      hstep (b - a).toNat
  change stableMap S (C := I) (D := P) _ hQ ≫ stableMap S (C := P) (D := I) _ hZ = 𝟙 _ ∧
    stableMap S (C := P) (D := I) _ hZ ≫ stableMap S (C := I) (D := P) _ hQ = 𝟙 _
  constructor
  · rw [← laws.2.1 _ _ hQ hZ]
    calc
      _ = K b := (laws.2.2.1 _ _ _ _ retainDifferentialsIsoPlace).symm
      _ = K a := hK.symm
      _ = stableMap S (C := I) (D := I) (𝟭 I.carrier) (identity_isExact I.waldhausen) :=
        laws.2.2.1 _ _ _ _ retainDifferentialsIsoId
      _ = _ := laws.1 I
  · rw [← laws.2.1 _ _ hZ hQ]
    exact (laws.2.2.1 _ _ _ _ (placedTermsEvaluationIso a b)).trans (laws.1 P)

end Filtration

open Waldhausen.SConstructionSpec (exactComposite)

set_option maxHeartbeats 1200000 in
private theorem termSpectrumEquivalence_of_products
    (S : WaldhausenSpectrumStructure.{u}) (laws : StableSpectrumLaws S)
    (hProduct : ∀ (C : WaldhausenCat.{u}) (n : ℕ), SpectrumFamilyProduct S C n) :
    Specs.C10Terms.TermSpectrumEquivalence.{u, u', v'} := by
  refine ⟨M, S, laws, ?_⟩
  intro E _ _ _ A _ _ D i h
  letI := h.additive
  letI := h.full
  letI := h.faithful
  let W := exactCategoryWaldhausenIso h
  let V := intervalW h
  let C := WaldhausenCat.of W
  let I (a b : ℤ) := WaldhausenCat.of (V a b)
  let P (a b : ℤ) := family C (termCount a b)
  have hW : ExactIsoModel D W := ⟨rfl, rfl⟩
  let hQ := termEvaluations_exact h W hW
  let hZ := placeTerms_exact h W hW
  refine ⟨W, V, hW, fun _ _ => ⟨rfl, rfl⟩, fun a b _ => hProduct C (termCount a b),
    hQ, hZ, fun _ _ hab => stableMap_terms_inverse S laws h W hW hab, ?_, ?_⟩
  · intro a b c d hab hl hr
    let extF := extendInterval i hl hr
    let hE := extendInterval_exact h W hW hl hr
    let hP := padTerms_exact W a b c d
    let ev (a b : ℤ) := stableMap S (C := I a b) (D := P a b) (termEvaluations i a b) (hQ a b)
    let zp (a b : ℤ) := stableMap S (C := P a b) (D := I a b) (placeTerms i a b) (hZ a b)
    let ex := stableMap S (C := I a b) (D := I c d) extF hE
    let pad := stableMap S (C := P a b) (D := P c d) padTerms hP
    have hcomp : ex ≫ ev c d = ev a b ≫ pad := by
      calc
        ex ≫ ev c d = stableMap S (C := I a b) (D := P c d)
            (extF ⋙ termEvaluations i c d) (exactComposite hE (hQ c d)) :=
          (laws.2.1 (C := I a b) (D := I c d) (E := P c d) extF
            (termEvaluations i c d) hE (hQ c d)).symm
        _ = stableMap S (C := I a b) (D := P c d)
            (termEvaluations i a b ⋙ padTerms) (exactComposite (hQ a b) hP) :=
          laws.2.2.1 (C := I a b) (D := P c d) _ _ _ _ (extendIntervalEvaluationIso hl hr)
        _ = ev a b ≫ pad := laws.2.1 (C := I a b) (D := P a b) (E := P c d)
          (termEvaluations i a b) padTerms (hQ a b) hP
    have hleft : zp a b ≫ ev a b = 𝟙 _ := (stableMap_terms_inverse (a := a) (b := b) S laws h W hW hab).2
    have hright : ev c d ≫ zp c d = 𝟙 _ :=
      (stableMap_terms_inverse (a := c) (b := d) S laws h W hW (hl.trans (hab.trans hr))).1
    refine ⟨hE, hP, hcomp, ?_⟩
    change zp a b ≫ ex = pad ≫ zp c d
    calc
      zp a b ≫ ex = zp a b ≫ (ex ≫ ev c d) ≫ zp c d := by
        rw [Category.assoc, hright, Category.comp_id]
      _ = pad ≫ zp c d := by
        rw [hcomp, Category.assoc (ev a b) pad (zp c d),
          ← Category.assoc (zp a b) (ev a b) (pad ≫ zp c d), hleft, Category.id_comp]
  · intro j
    let hOne := oneTermFamily_exact W j
    let hSingle := single_isWaldhausenExact (window := some (j, j)) h j ⟨le_rfl, le_rfl⟩ W hW.1 hW.2 (V j j) rfl
    refine ⟨hOne, hSingle, ?_⟩
    let s := stableMap S (C := C) (D := I j j)
      (single i (some (j, j)) j ⟨le_rfl, le_rfl⟩) hSingle
    let q := stableMap S (C := I j j) (D := P j j) (termEvaluations i j j) (hQ j j)
    let z := stableMap S (C := P j j) (D := I j j) (placeTerms i j j) (hZ j j)
    let o := stableMap S (C := C) (D := P j j) (oneTermFamily j) hOne
    have he : s ≫ q = o := by
      calc
        s ≫ q = stableMap S (C := C) (D := P j j)
            (_ ⋙ termEvaluations i j j) (exactComposite hSingle (hQ j j)) :=
          (laws.2.1 (C := C) (D := I j j) (E := P j j) _ _ hSingle (hQ j j)).symm
        _ = o := laws.2.2.1 (C := C) (D := P j j) _ _ _ _ (singleEvaluationIso j)
    change o ≫ z = s
    have hi : q ≫ z = 𝟙 _ := (stableMap_terms_inverse S laws h W hW (le_refl j)).1
    rw [← he, Category.assoc, hi, Category.comp_id]

section FamilySpectrum

open Opposite TopologyModelSpec
open scoped Simplicial

open Waldhausen.RelativeCofibrationSpec (pointwiseFamily)
open Waldhausen.SConstructionSpec (S KSpace KMapStrict isWeak)
open private assembleFamilyFlag simplicialPower simplicialPowerπ realizationPower
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.FlagAdditivity
open private forgetKification forgetKification_weakEquivalence compareKification
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BarDelooping

private abbrev projection (C : WaldhausenCat.{u}) {n : ℕ} (k : Fin n) :
    family C n ⟶ C :=
  Specs.C10Terms.strictFamilyProjection C k (familyProjection_exact C k)

private def flagFamilyProjection (C : WaldhausenCat.{u}) (n m : ℕ) :
    (sLevel m).obj (family C n) ⟶ family ((sLevel m).obj C) n where
  functor := Functor.pi' fun k : Fin n => ((sLevel m).map (projection C k)).functor
  exactness := exact_into_family (C := (sLevel m).obj C) fun k =>
    ((sLevel m).map (projection C k)).exactness
  zero := funext fun k => ((sLevel m).map (projection C k)).zero

private def assembleFlagFamily (C : WaldhausenCat.{u}) (n m : ℕ) :
    (family ((sLevel m).obj C) n).carrier ⥤ ((sLevel m).obj (family C n)).carrier where
  obj := assembleFamilyFlag C.waldhausen (family C n).waldhausen
    (⟨rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩ : pointwiseFamily C.waldhausen n _)
  map f := ObjectProperty.homMk
    { app := fun p k => (f k).hom.app p
      naturality := fun _ _ g => funext fun k => (f k).hom.naturality g }
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem flagFamilyProjection_reflectsCofibration (C : WaldhausenCat.{u}) (n m : ℕ)
    {A B : ((sLevel m).obj (family C n)).carrier} (f : A ⟶ B)
    (hf : (family ((sLevel m).obj C) n).waldhausen.cofibrations
      ((flagFamilyProjection C n m).functor.map f)) :
    ((sLevel m).obj (family C n)).waldhausen.cofibrations f := by
  refine ⟨fun j k => (hf k).1 j, fun l j hlj => ?_⟩
  choose P ι κ hp hd using fun k => (hf k).2 l j hlj
  let sq := family_pushout hp
  refine ⟨P, ι, κ, sq, fun k => ?_⟩
  have he : sq.desc _ _ (Waldhausen.RelativeCofibrationSpec.horizontalSquare f
      (Fin.zero_le l) hlj.le).w k =
    (hp k).desc _ _ (Waldhausen.RelativeCofibrationSpec.horizontalSquare
      (((flagFamilyProjection C n m).functor.map f) k) (Fin.zero_le l) hlj.le).w := by
    apply (hp k).hom_ext
    · exact (congrFun (sq.inl_desc _ _ _) k).trans ((hp k).inl_desc _ _ _).symm
    · exact (congrFun (sq.inr_desc _ _ _) k).trans ((hp k).inr_desc _ _ _).symm
  exact he.symm ▸ hd k

private def flagFamilyIso (C : WaldhausenCat.{u}) (n m : ℕ) :
    (sLevel m).obj (family C n) ≅ family ((sLevel m).obj C) n := by
  let p := flagFamilyProjection C n m
  let inv := assembleFlagFamily C n m
  have h₁ : p.functor ⋙ inv = 𝟭 _ := rfl
  have h₂ : inv ⋙ p.functor = 𝟭 _ := rfl
  let eqv := CategoryTheory.Equivalence.mk p.functor inv (eqToIso h₁.symm) (eqToIso h₂)
  letI : p.functor.IsEquivalence := eqv.isEquivalence_functor
  have hExact : Exact (family ((sLevel m).obj C) n).waldhausen
      ((sLevel m).obj (family C n)).waldhausen inv := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact ((sLevel m).obj (family C n)).waldhausen.zeroIsZero
    · intro A B f hf
      apply flagFamilyProjection_reflectsCofibration
      exact hf
    · intro A B f hf q k
      exact hf k q
    · intro U X Y P f g a b hf hs
      exact IsPushout.of_map_of_faithful p.functor hs
  let s : family ((sLevel m).obj C) n ⟶ (sLevel m).obj (family C n) :=
    ⟨inv, hExact, rfl⟩
  exact ⟨p, s, StrictExact.ext_functor h₁, StrictExact.ext_functor h₂⟩

private def assembleWeakChain (C : WaldhausenCat.{u}) (n m : ℕ)
    (x : Fin n → ComposableArrows (weakCategory C) m) :
    ComposableArrows (weakCategory (family C n)) m where
  obj j := ⟨fun k => ((x k).obj j).obj⟩
  map f := ⟨fun k => ((x k).map f).hom, fun k => ((x k).map f).property⟩
  map_id j := WideSubcategory.hom_ext _ (funext fun k =>
    congrArg (fun f => f.hom) ((x k).map_id j))
  map_comp f g := WideSubcategory.hom_ext _ (funext fun k =>
    congrArg (fun f => f.hom) ((x k).map_comp f g))

/-- The tuple of projections is a bijection on the simplices of every iterated nerve. -/
private theorem iteratedNerve_family_bijective (r : ℕ) (C : WaldhausenCat.{u}) (n : ℕ)
    (m : SimplexCategoryᵒᵖ) :
    Function.Bijective (fun (x : ((iteratedNerve r).obj (family C n)).obj m) (k : Fin n) =>
      ((iteratedNerve r).map (projection C k)).app m x) := by
  induction r generalizing C with
  | zero =>
    exact (show ((iteratedNerve 0).obj (family C n)).obj m ≃
          (Fin n → ((iteratedNerve 0).obj C).obj m) from
        { toFun := fun x k => ((iteratedNerve 0).map (projection C k)).app m x
          invFun := assembleWeakChain C n m.unop.len
          left_inv _ := rfl
          right_inv _ := rfl }).bijective
  | succ r ih =>
    let C' := (sLevel m.unop.len).obj C
    let e := flagFamilyIso C n m.unop.len
    let p := ((iteratedNerve r).mapIso e).app m
    have hh := (ih C').comp p.toEquiv.bijective
    have he : (fun (x : ((iteratedNerve r).obj ((sLevel m.unop.len).obj (family C n))).obj m)
        (k : Fin n) => ((iteratedNerve (r + 1)).map (projection C k)).app m x) =
        ((fun x k => ((iteratedNerve r).map (projection C' k)).app m x) ∘ p.toEquiv) := by
      funext x k
      have h : e.hom ≫ projection C' k = (sLevel m.unop.len).map (projection C k) :=
        StrictExact.ext_functor rfl
      change ((iteratedNerve r).map ((sLevel m.unop.len).map (projection C k))).app m x =
        ((iteratedNerve r).map (projection C' k)).app m
          (((iteratedNerve r).map e.hom).app m x)
      rw [← h, Functor.map_comp, NatTrans.comp_app]
      rfl
    exact he.symm ▸ hh

private def iteratedNerveFamilyIso (r : ℕ) (C : WaldhausenCat.{u}) (n : ℕ) :
    (iteratedNerve r).obj (family C n) ≅ simplicialPower ((iteratedNerve r).obj C) n := by
  refine NatIso.ofComponents (fun m => (Equiv.ofBijective _
    (iteratedNerve_family_bijective r C n m)).toIso) ?_
  intro m m' α
  apply ConcreteCategory.hom_ext
  intro x
  funext k
  exact ConcreteCategory.congr_hom (((iteratedNerve r).map (projection C k)).naturality α) x

private theorem spectrumFamilyProduct (hadd : SpectrumAdditivity.{u})
    (S : WaldhausenSpectrumStructure.{u}) (C : WaldhausenCat.{u}) (n : ℕ) :
    SpectrumFamilyProduct S C n := by
  refine ⟨familyProjection_exact C, fun r => ?_⟩
  let f : C(spectrumSpace (family C n) r, Fin n → spectrumSpace C r) :=
    ⟨fun x k => (spectrumMap (projection C k) r).map x,
      continuous_pi fun k => (spectrumMap (projection C k) r).map.continuous⟩
  change IsWeakEquivalence f
  cases r with
  | zero =>
    let X := TopCat.of (KSpace (family C n).waldhausen)
    let Y := TopCat.of (Fin n → KSpace C.waldhausen)
    obtain ⟨_, _, e, he⟩ := hadd.2.2.1 C.waldhausen n (family C n).waldhausen
      ⟨rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
    apply compareKification (A := X) (B := Y) f (e : C(kification X, kification Y))
    · apply ContinuousMap.ext
      intro x
      exact funext (he x)
    · exact (Topology.whiteheadCompatibility _).mpr
        (P202.Topology.homeomorph_weakHomotopyEquivalence e)
  | succ r =>
    let X := (iteratedNerve (r + 1)).obj C
    let s := iteratedNerveFamilyIso (r + 1) C n
    obtain ⟨p, hp⟩ := realizationPower X n
    let e := (TopCat.homeoOfIso (realization.mapIso s)).trans p
    have hf : f = (forgetKification (TopCat.of (Fin n → realization.obj X))).comp
        (e : C(realization.obj ((iteratedNerve (r + 1)).obj (family C n)),
          kification (TopCat.of (Fin n → realization.obj X)))) := by
      apply ContinuousMap.ext
      intro x
      funext k
      change (realization.map ((iteratedNerve (r + 1)).map (projection C k))) x =
        p (realization.map s.hom x) k
      rw [hp]
      have h : s.hom ≫ simplicialPowerπ X k = (iteratedNerve (r + 1)).map (projection C k) := rfl
      exact congrArg
        (fun g : realization.obj ((iteratedNerve (r + 1)).obj (family C n)) ⟶
          realization.obj X => g x)
        ((congrArg realization.map h).symm.trans (realization.map_comp s.hom (simplicialPowerπ X k)))
    rw [hf]
    exact (Topology.whiteheadCompatibility _).mpr (P202.Topology.weakHomotopyEquivalence_comp _ _
      (P202.Topology.homeomorph_weakHomotopyEquivalence e)
      ((Topology.whiteheadCompatibility _).mp (forgetKification_weakEquivalence _)))

end FamilySpectrum

omit M in
/-- The C10 term comparison derived from the two spectrum premises. -/
theorem termSpectrumEquivalence_conditional
    (hConstruction : ConnectiveSpectrumConstruction.{u}) (hAdditivity : SpectrumAdditivity.{u}) :
    Specs.C10Terms.TermSpectrumEquivalence.{u, u', v'} := by
  obtain ⟨model, _, _, _, _, _, _, _, hStable⟩ := hConstruction
  letI : RelativeSModels.{u} := model
  obtain ⟨S, hLaws⟩ := hStable
  exact termSpectrumEquivalence_of_products S hLaws (spectrumFamilyProduct hAdditivity S)

end KTheoryFoundations.BoundedComplexes

universe v8_closure_e1aae5ac52db9c78_u0 v8_closure_e1aae5ac52db9c78_u1 v8_closure_e1aae5ac52db9c78_u2
theorem _root_.«KTheoryFoundations».«BoundedComplexes».«termSpectrumEquivalence» : _root_.«KTheoryFoundations».«Specs».«C10Terms».«TermSpectrumEquivalence».{v8_closure_e1aae5ac52db9c78_u0, v8_closure_e1aae5ac52db9c78_u1, v8_closure_e1aae5ac52db9c78_u2} :=
  @_root_.«KTheoryFoundations».«BoundedComplexes».«termSpectrumEquivalence_conditional».{v8_closure_e1aae5ac52db9c78_u0, v8_closure_e1aae5ac52db9c78_u1, v8_closure_e1aae5ac52db9c78_u2} (@_root_.«KTheoryFoundations».«Waldhausen».«connectiveSpectrumConstruction».{v8_closure_e1aae5ac52db9c78_u0}) (@_root_.«KTheoryFoundations».«Waldhausen».«spectrumAdditivity».{v8_closure_e1aae5ac52db9c78_u0})
