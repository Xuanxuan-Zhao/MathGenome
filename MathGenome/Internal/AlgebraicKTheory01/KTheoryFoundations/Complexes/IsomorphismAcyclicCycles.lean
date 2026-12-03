import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Complexes.IsomorphismAcyclicCycles
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Complexes.BoundedExactComplexes
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.FlagAdditivity
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.ShortComplex.Preadditive
import Mathlib.CategoryTheory.Abelian.CommSq
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Localization.FiniteProducts
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.ConnectiveSpectrum
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category
open scoped ZeroObject

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

universe u v u' v'

namespace KTheoryFoundations.BoundedComplexes

open HomologicalComplex CycleSpec Waldhausen.ConnectiveSpectrumSpec

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
  {A : Type u'} [Category.{v'} A] [Abelian A] {D : ExactStructureData E}
  {i : E ⥤ A} [i.Additive] {a b : ℤ}

private theorem next_eq_add_one (j : ℤ) : (ComplexShape.up ℤ).next j = j + 1 :=
  (ComplexShape.up ℤ).next_eq' (by change j + 1 = j + 1; rfl)

private theorem prev_eq_sub_one (j : ℤ) : (ComplexShape.up ℤ).prev j = j - 1 :=
  (ComplexShape.up ℤ).prev_eq' (by change j - 1 + 1 = j; omega)

private theorem epi_to_next_cycles (K : CochainComplex A ℤ) (hK : K.Acyclic) (j : ℤ) :
    Epi (K.toCycles j (j + 1)) := by
  have hj : (ComplexShape.up ℤ).prev (j + 1) = j :=
    (prev_eq_sub_one _).trans (by omega)
  have h :
      K.toCycles j (j + 1) =
        eqToHom (show K.X j = (K.sc (j + 1)).X₁ from congrArg K.X hj.symm) ≫ (K.sc (j + 1)).toCycles := by
    simp only [← cancel_mono (K.iCycles (j + 1)), toCycles_i, assoc]
    change K.d j (j + 1) = _ ≫ (K.sc (j + 1)).toCycles ≫ (K.sc (j + 1)).iCycles
    rw [ShortComplex.toCycles_i]
    have hr : (ComplexShape.up ℤ).Rel j (j + 1) := by
      change j + 1 = j + 1
      rfl
    have hr' : (ComplexShape.up ℤ).Rel ((ComplexShape.up ℤ).prev (j + 1)) (j + 1) :=
      hj.symm ▸ hr
    exact (K.eqToHom_comp_d hr hr').symm
  have : Epi (K.sc (j + 1)).toCycles := (hK (j + 1)).epi_toCycles
  rw [h]
  infer_instance

private abbrev ambientCycleSequence (K : CochainComplex A ℤ) (j : ℤ) : ShortComplex A :=
  ShortComplex.mk (K.iCycles j) (K.toCycles j (j + 1)) (by
    simp only [← cancel_mono (K.iCycles (j + 1)), assoc, toCycles_i, iCycles_d, zero_comp])

private theorem ambientCycleSequence_shortExact
    (K : CochainComplex A ℤ) (hK : K.Acyclic) (j : ℤ) :
    (ambientCycleSequence K j).ShortExact := by
  let S := ambientCycleSequence K j
  have hk := K.cyclesIsKernel j (j + 1) (next_eq_add_one j)
  letI : Mono S.f := inferInstanceAs (Mono (K.iCycles j))
  have hker : IsLimit (KernelFork.ofι S.f S.zero) := by
    refine KernelFork.IsLimit.ofι' _ _ fun k hk' => ?_
    refine KernelFork.IsLimit.lift' hk k ?_
    change k ≫ K.toCycles j (j + 1) = 0 at hk'
    rw [← toCycles_i, reassoc_of% hk', zero_comp]
  exact ShortComplex.ShortExact.mk' (S.exact_of_f_is_kernel hker) (by dsimp [S, ambientCycleSequence]; infer_instance)
    (epi_to_next_cycles K hK j)

private theorem ambientCycles_zero_of_term_zero (K : CochainComplex A ℤ) (j : ℤ)
    (hz : IsZero (K.X j)) : IsZero (K.cycles j) :=
  IsZero.of_mono (K.iCycles j) hz

private theorem ambientCycles_in_image (h : Embedding D i)
    (X : IntervalAcyclic i a b) (j : ℤ) :
    i.essImage (((ambient i).obj X.obj).cycles j) := by
  letI := h.full
  letI := h.faithful
  let K := (ambient i).obj X.obj
  have hK : K.Acyclic := X.property.2 rfl
  have htop (k : ℤ) (hk : b ≤ k) : i.essImage (K.cycles k) := by
    have hz : IsZero (K.X (k + 1)) := i.map_isZero (X.property.1 _ (Or.inr (by omega)))
    exact ⟨X.obj.X k, ⟨(K.iCyclesIso k (k + 1) (next_eq_add_one k)
      (hz.eq_of_tgt _ _)).symm⟩⟩
  refine Int.inductionOn' (motive := fun j => i.essImage (K.cycles j)) j b (htop b le_rfl)
    (fun k hk _ => htop (k + 1) (by omega)) ?_
  intro k _ hk
  let m := k - 1
  have hmk : m + 1 = k := by dsimp [m]; omega
  have hnext : i.essImage (K.cycles (m + 1)) := hmk.symm ▸ hk
  let e := hnext.getIso
  let p : X.obj.X m ⟶ hnext.witness := i.preimage (K.toCycles m (m + 1) ≫ e.inv)
  have hp : i.map p = K.toCycles m (m + 1) ≫ e.inv := i.map_preimage _
  have hepi : Epi (i.map p) := by
    rw [hp]
    have := epi_to_next_cycles K hK m
    infer_instance
  obtain ⟨Y, f, w, hf⟩ := h.admissibleEpi_of_epi p hepi
  let S := ShortComplex.mk f p w
  have hS := (h.exact_iff S).mp hf
  have hcomp : i.map p ≫ e.hom = K.toCycles m (m + 1) := by rw [hp, assoc, e.inv_hom_id, comp_id]
  let T := ambientCycleSequence K m
  have hT : T.ShortExact := ambientCycleSequence_shortExact K hK m
  have hlim : IsLimit (KernelFork.ofι (K.iCycles m)
      (show K.iCycles m ≫ i.map p = 0 by
        rw [hp]
        change T.f ≫ T.g ≫ e.inv = 0
        rw [reassoc_of% T.zero, zero_comp])) := by
    exact IsKernel.ofCompIso T.g (i.map p) e hcomp hT.fIsKernel
  exact ⟨Y, ⟨hS.fIsKernel.conePointUniqueUpToIso hlim⟩⟩

private def liftIntervalCycles (h : Embedding D i) : CycleFunctors i a b := by
  letI := h.full
  letI := h.faithful
  let G (j : ℤ) := inclusion i (some (a, b)) true ⋙ cyclesFunctor A (ComplexShape.up ℤ) j
  have hG (j : ℤ) (X : IntervalAcyclic i a b) : i.essImage ((G j).obj X) :=
    ambientCycles_in_image h X j
  exact ⟨fun j => Functor.essImage.liftFunctor (G j) i (hG j),
    fun j => Functor.essImage.liftFunctorCompIso (G j) i (hG j)⟩

private theorem cyclesFunctor_additive (j : ℤ) :
    (cyclesFunctor A (ComplexShape.up ℤ) j).Additive := by
  constructor
  intro K L f g
  change cyclesMap (f + g) j = cyclesMap f j + cyclesMap g j
  rw [← cancel_mono (L.iCycles j), Preadditive.add_comp]
  simp [cyclesMap_i, Preadditive.comp_add]

private theorem shortExact_ambient_cycles (S : ShortComplex (CochainComplex A ℤ))
    (hs : S.ShortExact) (h₃ : S.X₃.Acyclic) (j : ℤ) :
    (S.map (cyclesFunctor A (ComplexShape.up ℤ) j)).ShortExact := by
  let hrel : (ComplexShape.up ℤ).Rel (j - 1) j := by change j - 1 + 1 = j; omega
  let B := HomologySequence.snakeInput hs (j - 1) j hrel
  have hzero : IsZero B.L₃.X₃ := (h₃ j).isZero_homology
  let T := ShortComplex.mk B.v₁₂.τ₃ B.v₂₃.τ₃
    (by rw [← ShortComplex.comp_τ₃, B.w₁₃, ShortComplex.zero_τ₃])
  have he : Epi T.f := (T.exact_iff_epi (hzero.eq_of_tgt T.g 0)).mp B.exact_C₃_down
  letI : Epi B.v₁₂.τ₃ := he
  have := B.epi_L₁_g
  have hcomp : Epi (B.L₁.g ≫ B.v₁₂.τ₃) := inferInstance
  rw [← B.v₁₂.comm₂₃] at hcomp
  exact ShortComplex.ShortExact.mk' B.L₂_exact B.mono_L₂_f
    (epi_of_epi B.v₁₂.τ₂ B.L₂.g)

private theorem liftIntervalCycles_exact (h : Embedding D i) (Z : CycleFunctors i a b) :
    Z.ExactData (D := D) := by
  letI := h.full
  letI := h.faithful
  refine ⟨?_, ?_, ?_⟩
  · intro j
    letI := cyclesFunctor_additive (A := A) j
    letI : (Z.cycle j ⋙ i).Additive := Functor.additive_of_iso (Z.ambientIso j).symm
    letI := Functor.additive_of_comp_faithful (Z.cycle j) i
    refine ⟨inferInstance, fun S hs => (h.exact_iff _).mpr ?_⟩
    have hS := (conflation_iff h S).mp hs
    exact (ShortComplex.shortExact_iff_of_iso (S.mapNatIso (Z.ambientIso j))).mpr
      (shortExact_ambient_cycles _ hS (S.X₃.property.2 rfl) j)
  · intro X
    let K := (ambient i).obj X.obj
    have hK : K.Acyclic := X.property.2 rfl
    have hz : IsZero (K.cycles a) := by
      letI : Epi (K.toCycles (a - 1) a) := by
        have hh : a - 1 + 1 = a := by omega
        exact Eq.mp (congrArg (fun j => Epi (K.toCycles (a - 1) j)) hh)
          (epi_to_next_cycles K hK (a - 1))
      exact IsZero.of_epi (K.toCycles (a - 1) a)
        (i.map_isZero (X.property.1 _ (Or.inl (by omega))))
    have hz' : IsZero (K.cycles (b + 1)) :=
      ambientCycles_zero_of_term_zero K _ (i.map_isZero (X.property.1 _ (Or.inr (by omega))))
    exact ⟨IsZero.of_full_of_faithful_of_isZero i _
        (hz.of_iso ((Z.ambientIso a).app X)),
      IsZero.of_full_of_faithful_of_isZero i _
        (hz'.of_iso ((Z.ambientIso (b + 1)).app X))⟩
  · intro X j
    let K := (ambient i).obj X.obj
    let e := (Z.ambientIso j).app X
    let e' := (Z.ambientIso (j + 1)).app X
    let S := ambientCycleSequence K j
    let f : (Z.cycle j).obj X ⟶ X.obj.X j := i.preimage (e.hom ≫ S.f)
    let g : X.obj.X j ⟶ (Z.cycle (j + 1)).obj X := i.preimage (S.g ≫ e'.inv)
    have hf : i.map f = e.hom ≫ S.f := i.map_preimage _
    have hg : i.map g = S.g ≫ e'.inv := i.map_preimage _
    have hfg : f ≫ g = 0 := i.map_injective (by
      rw [i.map_comp, i.map_zero, hf, hg, assoc, reassoc_of% S.zero, zero_comp, comp_zero])
    refine ⟨f, g, hfg, (h.exact_iff _).mpr ?_, hf, hg⟩
    refine (ShortComplex.shortExact_iff_of_iso
      (ShortComplex.isoMk (S₁ := (ShortComplex.mk f g hfg).map i) (S₂ := S)
        e (Iso.refl _) e' ?_ ?_)).mpr (ambientCycleSequence_shortExact K (X.property.2 rfl) j)
    · change e.hom ≫ S.f = i.map f ≫ 𝟙 _
      rw [comp_id, hf]
    · change 𝟙 _ ≫ S.g = i.map g ≫ e'.hom
      rw [hg]
      simp only [id_comp, assoc, Iso.inv_hom_id, comp_id]

theorem exactCycles_conditional
    (_ : ConnectiveSpectrumConstruction.{u}) (_ : SpectrumAdditivity.{u}) :
    ExactCycles.{u,v,u',v'} := by
  intro E _ _ _ A _ _ D i h a b _
  letI := h.additive
  exact ⟨liftIntervalCycles h, liftIntervalCycles_exact h _⟩


open Waldhausen in
theorem extendInterval_exact (h : Embedding D i) {c d : ℤ}
    (ha : c ≤ a) (hb : b ≤ d)
    (W : WaldhausenStructure (IntervalAcyclic i a b))
    (V : WaldhausenStructure (IntervalAcyclic i c d))
    (hW : IsIntervalStructure D W) (hV : IsIntervalStructure D V) :
    _root_.Specs.KTheoryFoundations.Waldhausen.isExact W V (extendInterval ha hb) := by
  letI := h.full
  letI := h.faithful
  have hcomp : extendInterval (i := i) ha hb ⋙ inclusion i (some (c, d)) true =
      inclusion i (some (a, b)) true := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply IsZero.of_full_of_faithful_of_isZero (inclusion i (some (c, d)) true)
    change IsZero ((extendInterval ha hb ⋙ inclusion i (some (c, d)) true).obj W.zero)
    rw [hcomp]
    exact (inclusion i (some (a, b)) true).map_isZero W.zeroIsZero
  · intro X Y f hf
    rw [hW.1] at hf
    rw [hV.1]
    exact hf
  · intro X Y f hf
    rw [hW.2] at hf
    letI : IsIso f := hf
    exact V.isomorphisms_le_weakEquivalences _ (MorphismProperty.isomorphisms.infer_property _)
  · intro X Y Z P f g j k hf sq
    rw [hW.1] at hf
    apply IsPushout.of_map_of_faithful (inclusion i (some (c, d)) true)
    exact map_pushout (window := some (a, b)) (acyclic := true) h sq hf

private theorem goodTruncation_in_image (h : Embedding D i) (hab : a < b)
    (X : IntervalAcyclic i a b) :
    (inclusion i (some (a, b - 1)) true).essImage
      (((ambient i).obj X.obj).truncLE (b - 1)) := by
  letI := h.full
  letI := h.faithful
  let K := (ambient i).obj X.obj
  have hK : K.Acyclic := X.property.2 rfl
  apply (inclusion_essImage_iff _).mpr
  refine ⟨?_, ?_, fun _ => (K.acyclic_truncLE_iff (b - 1) b (by omega)).mpr
    ((K.isGE_iff b).mpr (fun j _ => hK j))⟩
  · intro j
    rcases lt_trichotomy j (b - 1) with hj | rfl | hj
    · exact ⟨X.obj.X j, ⟨(K.truncLEXIso (b - 1) j hj).symm⟩⟩
    · exact (ambientCycles_in_image h X (b - 1)).ofIso (K.truncLEXIsoCycles (b - 1)).symm
    · exact ⟨0, ⟨(i.map_isZero (isZero_zero E)).iso
        ((K.truncLE (b - 1)).isZero_of_isStrictlyLE (b - 1) j hj)⟩⟩
  · intro j hj
    rcases hj with hj | hj
    · exact (i.map_isZero (X.property.1 j (Or.inl hj))).of_iso
        (K.truncLEXIso (b - 1) j (by omega))
    · exact (K.truncLE (b - 1)).isZero_of_isStrictlyLE (b - 1) j hj

/-- The good truncation at the penultimate degree takes values in the shorter
interval after lifting from the abelian category. -/
theorem existsLiftedTopTruncation (h : Embedding D i) (hab : a < b) :
    ∃ T : IntervalAcyclic i a b ⥤ IntervalAcyclic i a (b - 1),
      Nonempty (T ⋙ inclusion i (some (a, b - 1)) true ≅
        inclusion i (some (a, b)) true ⋙
          (ComplexShape.embeddingUpIntLE (b - 1)).truncLEFunctor A) := by
  letI := h.full
  letI := h.faithful
  let G := inclusion i (some (a, b)) true ⋙
    (ComplexShape.embeddingUpIntLE (b - 1)).truncLEFunctor A
  let J := inclusion i (some (a, b - 1)) true
  have hG (X : IntervalAcyclic i a b) : J.essImage (G.obj X) :=
    goodTruncation_in_image h hab X
  exact ⟨Functor.essImage.liftFunctor G J hG,
    ⟨Functor.essImage.liftFunctorCompIso G J hG⟩⟩

/-- All lifts of the same cycle agree upon enlarging the interval. -/
theorem cycleIso_extendInterval (h : Embedding D i) {c d : ℤ}
    (ha : c ≤ a) (hb : b ≤ d) (Z : CycleFunctors i a b) (Z' : CycleFunctors i c d) (j : ℤ) :
    Nonempty (extendInterval ha hb ⋙ Z'.cycle j ≅ Z.cycle j) := by
  letI := h.full
  letI := h.faithful
  let w := (Functor.FullyFaithful.ofFullyFaithful (F := i)).whiskeringRight (IntervalAcyclic i a b)
  let l := extendInterval (i := i) ha hb
  exact ⟨w.preimageIso ((Functor.associator l (Z'.cycle j) i) ≪≫
    Functor.isoWhiskerLeft l (Z'.ambientIso j) ≪≫ (Z.ambientIso j).symm)⟩


section WaldhausenExactness

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

open Waldhausen

local notation "WExact" => _root_.Specs.KTheoryFoundations.Waldhausen.isExact

variable {L₁ : Type*} [Category* L₁] [Preadditive L₁] [HasFiniteBiproducts L₁]
  {L₂ : Type*} [Category* L₂] [Preadditive L₂]
  {B₁ : Type*} [Category* B₁] [Abelian B₁]
  {B₂ : Type*} [Category* B₂] [Abelian B₂]

private def HasShortExactCokernel (J : L₁ ⥤ B₁) [J.Additive] {X Y : L₁} (f : X ⟶ Y) : Prop :=
  ∃ (Z : L₁) (g : Y ⟶ Z) (hz : f ≫ g = 0), ((ShortComplex.mk f g hz).map J).ShortExact

private def mapPushoutComplexIso (J : L₁ ⥤ B₁) [J.Additive]
    {X Y Z P : L₁} {j : X ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ P} {k : Z ⟶ P}
    (S : CommSq j f g k) :
    S.shortComplex.map J ≅ (S.map J).shortComplex := by
  letI : PreservesBinaryBiproducts J := preservesBinaryBiproducts_of_preservesBiproducts J
  refine ShortComplex.isoMk (.refl _) (J.mapBiprod Y Z) (.refl _) ?_ ?_
  · change 𝟙 _ ≫ biprod.lift (J.map j) (-(J.map f)) =
      J.map (biprod.lift j (-f)) ≫ (J.mapBiprod Y Z).hom
    rw [id_comp, biprod.map_lift_mapBiprod, J.map_neg]
  · change (J.mapBiprod Y Z).hom ≫ biprod.desc (J.map g) (J.map k) =
      J.map (biprod.desc g k) ≫ 𝟙 _
    rw [comp_id, biprod.mapBiprod_hom_desc]

private theorem waldhausenExact_of_shortExact
    (W : WaldhausenStructure L₁) (V : WaldhausenStructure L₂)
    (J : L₁ ⥤ B₁) [J.Additive] (L : L₂ ⥤ B₂) [L.Additive] [L.Full] [L.Faithful]
    (h₁ : ∀ {X Y : L₁} (f : X ⟶ Y), W.cofibrations f ↔ HasShortExactCokernel J f)
    (h₂ : ∀ {X Y : L₂} (f : X ⟶ Y), V.cofibrations f ↔ HasShortExactCokernel L f)
    (hw : W.weakEquivalences = MorphismProperty.isomorphisms L₁)
    (hJ : ∀ {X Y Z P : L₁} {j : X ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ P} {k : Z ⟶ P},
      W.cofibrations j → IsPushout j f g k →
        IsPushout (J.map j) (J.map f) (J.map g) (J.map k))
    (F : L₁ ⥤ L₂) [F.Additive]
    (hF : ∀ S : ShortComplex L₁, (S.map J).ShortExact → ((S.map F).map L).ShortExact) :
    WExact W V F := by
  refine ⟨F.map_isZero W.zeroIsZero, ?_, ?_, ?_⟩
  · intro X Y j hj
    obtain ⟨Z, g, hz, hs⟩ := (h₁ j).mp hj
    let S := ShortComplex.mk j g hz
    exact (h₂ _).mpr ⟨F.obj Z, F.map g, (S.map F).zero, hF S hs⟩
  · intro X Y f hf
    rw [hw] at hf
    letI : IsIso f := hf
    exact V.isomorphisms_le_weakEquivalences _ (MorphismProperty.isomorphisms.infer_property _)
  · intro X Y Z P j f g k hj sq
    let R := sq.toCommSq
    have hp := hJ hj sq
    obtain ⟨Q, q, hz, hs⟩ := (h₁ j).mp hj
    letI : Mono (J.map j) := hs.mono_f
    have hmono : Mono hp.shortComplex.f := mono_of_mono_fac (biprod.lift_fst (J.map j) (-(J.map f)))
    have hR := ShortComplex.ShortExact.mk' hp.exact_shortComplex hmono hp.epi_shortComplex_g
    have hh := hF R.shortComplex (ShortComplex.shortExact_of_iso (mapPushoutComplexIso J R).symm hR)
    let e := mapPushoutComplexIso (F ⋙ L) R
    let T := (R.map (F ⋙ L)).shortComplex
    have hT : T.ShortExact := ShortComplex.shortExact_of_iso e hh
    refine IsPushout.of_map_of_faithful L ⟨R.map (F ⋙ L), ⟨?_⟩⟩
    exact (R.map (F ⋙ L)).isColimitEquivIsColimitCokernelCofork.symm hT.gIsCokernel

private theorem interval_cofibration_iff (h : Embedding D i)
    {W : WaldhausenStructure (IntervalAcyclic i a b)} (hW : IsIntervalStructure D W)
    {X Y : IntervalAcyclic i a b} (j : X ⟶ Y) :
    W.cofibrations j ↔ HasShortExactCokernel (inclusion i (some (a, b)) true) j := by
  letI := h.full
  letI := h.faithful
  rw [hW.1, cofibrations_iff h]
  exact exists_congr (fun _ => exists_congr (fun _ =>
    exists_congr (fun _ => conflation_iff h _)))

private theorem cycleWaldhausenExact (h : Embedding D i) (Z : CycleFunctors i a b)
    (V : WaldhausenStructure E) (hV : V.cofibrations = fun _ _ f =>
      ExactStructureData.IsFirstLeg D.IsConflation f)
    (W : WaldhausenStructure (IntervalAcyclic i a b)) (hW : IsIntervalStructure D W)
    (j : ℤ) : WExact W V (Z.cycle j) := by
  letI := h.full
  letI := h.faithful
  letI := hasFiniteBiproducts (window := some (a, b)) (acyclic := true) h
  obtain ⟨hAdd, hZ⟩ := (liftIntervalCycles_exact h Z).1 j
  letI := hAdd
  refine waldhausenExact_of_shortExact W V (inclusion i (some (a, b)) true) i
    (interval_cofibration_iff h hW) ?_ hW.2 (fun hc hp => map_pushout h hp (hW.1 ▸ hc)) (Z.cycle j) ?_
  · intro X Y f
    rw [hV]
    exact exists_congr (fun _ => exists_congr (fun _ => exists_congr (fun _ => h.exact_iff _)))
  · intro S hs
    exact (h.exact_iff _).mp (hZ S ((conflation_iff h _).mpr hs))

end WaldhausenExactness



section GoodTruncation

open ComplexShape

private theorem isIso_iotaTruncLE_at_lt (K : CochainComplex A ℤ) {n j : ℤ} (hj : j < n) :
    IsIso ((K.ιTruncLE n).f j) := by
  let e := embeddingUpIntLE n
  let m : ℕ := (n - j).natAbs
  have hm : e.f m = j := by
    change n - ((n - j).natAbs : ℤ) = j
    rw [Int.natAbs_of_nonneg (by omega)]
    omega
  have hmb : ¬ e.BoundaryLE m := by
    rw [boundaryLE_embeddingUpIntLE_iff]
    dsimp [m]
    omega
  change IsIso (((K.op.πTruncGE e.op).f j).unop)
  letI : IsIso ((K.op.πTruncGE e.op).f j) := by
    rw [πTruncGE, e.op.isIso_liftExtend_f_iff _ _ (show e.op.f m = j from hm)]
    exact K.op.isIso_restrictionToTruncGE' e.op m (by simpa using hmb)
  infer_instance

private theorem iotaTruncLE_at_boundary (K : CochainComplex A ℤ) (n : ℤ) :
    (K.ιTruncLE n).f n = (K.truncLEXIsoCycles n).hom ≫ K.iCycles n := by
  let e := embeddingUpIntLE n
  have hm : e.op.f 0 = n := by change n - 0 = n; omega
  have hmb : e.op.BoundaryGE 0 := by
    have h : e.BoundaryLE 0 := (boundaryLE_embeddingUpIntLE_iff n 0).mpr rfl
    simpa using h
  apply Quiver.Hom.op_inj
  change (K.op.πTruncGE e.op).f n =
    (K.iCycles n).op ≫ ((K.opcyclesOpIso n).inv ≫ (K.op.truncGEXIsoOpcycles e.op hm hmb).inv)
  have hw : K.op.pOpcycles n ≫ (K.opcyclesOpIso n).hom = (K.iCycles n).op :=
    (K.sc n).op_pOpcycles_opcyclesOpIso_hom
  rw [← hw, assoc, Iso.hom_inv_id_assoc, πTruncGE,
    e.op.liftExtend_f _ _ hm, K.op.restrictionToTruncGE'_f_eq_iso_hom_pOpcycles_iso_inv e.op hm hmb]
  simp [truncGEXIsoOpcycles]

private theorem truncLEFunctor_additive (n : ℤ) : ((embeddingUpIntLE n).truncLEFunctor A).Additive where
  map_add {X Y} f g := by
    letI : Mono (CochainComplex.ιTruncLE Y n) :=
      inferInstanceAs (Mono (HomologicalComplex.ιTruncLE Y (embeddingUpIntLE n)))
    apply (cancel_mono (CochainComplex.ιTruncLE Y n)).mp
    change CochainComplex.truncLEMap (f + g) n ≫ CochainComplex.ιTruncLE Y n =
      (CochainComplex.truncLEMap f n + CochainComplex.truncLEMap g n) ≫ CochainComplex.ιTruncLE Y n
    simp only [Preadditive.add_comp, CochainComplex.ιTruncLE_naturality, Preadditive.comp_add]

private theorem goodTruncation_shortExact (S : ShortComplex (CochainComplex A ℤ))
    (hs : S.ShortExact) (h₃ : S.X₃.Acyclic) (n : ℤ) :
    letI := truncLEFunctor_additive (A := A) n
    (S.map ((embeddingUpIntLE n).truncLEFunctor A)).ShortExact := by
  letI := truncLEFunctor_additive (A := A) n
  letI := cyclesFunctor_additive (A := A) n
  let T := S.map ((embeddingUpIntLE n).truncLEFunctor A)
  apply (shortExact_iff_degreewise_shortExact T).mpr
  intro j
  rcases lt_trichotomy j n with hj | rfl | hj
  · haveI (K : CochainComplex A ℤ) : IsIso ((K.ιTruncLE n).f j) :=
      isIso_iotaTruncLE_at_lt K hj
    let e : T.map (eval A (ComplexShape.up ℤ) j) ≅ S.map (eval A (ComplexShape.up ℤ) j) :=
      ShortComplex.isoMk (asIso ((S.X₁.ιTruncLE n).f j)) (asIso ((S.X₂.ιTruncLE n).f j))
        (asIso ((S.X₃.ιTruncLE n).f j))
        (congrArg (fun f => f.f j) (CochainComplex.ιTruncLE_naturality S.f n)).symm
        (congrArg (fun f => f.f j) (CochainComplex.ιTruncLE_naturality S.g n)).symm
    exact ShortComplex.shortExact_of_iso e.symm ((shortExact_iff_degreewise_shortExact S).mp hs j)
  · have natural {X Y : CochainComplex A ℤ} (f : X ⟶ Y) :
        (X.truncLEXIsoCycles j).hom ≫ cyclesMap f j =
          (CochainComplex.truncLEMap f j).f j ≫ (Y.truncLEXIsoCycles j).hom := by
      apply (cancel_mono (Y.iCycles j)).mp
      rw [assoc, cyclesMap_i, ← assoc, ← iotaTruncLE_at_boundary, assoc, ← iotaTruncLE_at_boundary]
      exact (congrArg (fun f => f.f j) (CochainComplex.ιTruncLE_naturality f j)).symm
    let e : T.map (eval A (ComplexShape.up ℤ) j) ≅ S.map (cyclesFunctor A (ComplexShape.up ℤ) j) :=
      ShortComplex.isoMk (S.X₁.truncLEXIsoCycles j) (S.X₂.truncLEXIsoCycles j)
        (S.X₃.truncLEXIsoCycles j) (natural S.f) (natural S.g)
    exact ShortComplex.shortExact_of_iso e.symm (shortExact_ambient_cycles S hs h₃ j)
  · have hzero (K : CochainComplex A ℤ) : IsZero ((K.truncLE n).X j) :=
      (K.truncLE n).isZero_of_isStrictlyLE n j hj
    exact ShortComplex.ShortExact.mk'
      (ShortComplex.exact_of_isZero_X₂ _ (hzero S.X₂))
      ((hzero S.X₁).mono _) ((hzero S.X₃).epi _)

open Waldhausen in
private theorem liftedTopTruncation_exact (h : Embedding D i)
    (T : IntervalAcyclic i a b ⥤ IntervalAcyclic i a (b - 1))
    (e : T ⋙ inclusion i (some (a, b - 1)) true ≅
      inclusion i (some (a, b)) true ⋙ (embeddingUpIntLE (b - 1)).truncLEFunctor A)
    (W : WaldhausenStructure (IntervalAcyclic i a b))
    (W' : WaldhausenStructure (IntervalAcyclic i a (b - 1)))
    (hW : IsIntervalStructure D W) (hW' : IsIntervalStructure D W') :
    _root_.Specs.KTheoryFoundations.Waldhausen.isExact W W' T := by
  letI := h.full
  letI := h.faithful
  letI := hasFiniteBiproducts (window := some (a, b)) (acyclic := true) h
  letI := truncLEFunctor_additive (A := A) (b - 1)
  let J := inclusion i (some (a, b)) true
  let L := inclusion i (some (a, b - 1)) true
  letI : (T ⋙ L).Additive := Functor.additive_of_iso e.symm
  letI := Functor.additive_of_comp_faithful T L
  apply waldhausenExact_of_shortExact W W' J L (interval_cofibration_iff h hW)
    (interval_cofibration_iff h hW') hW.2 (fun hc hp => map_pushout h hp (hW.1 ▸ hc)) T
  intro S hs
  exact ShortComplex.shortExact_of_iso (S.mapNatIso e).symm
    (goodTruncation_shortExact _ hs (S.X₃.property.2 rfl) (b - 1))

end GoodTruncation



section IdentityDisks

open private CycleSpec.adjacent from MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Complexes.IsomorphismAcyclicCycles

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]

private def diskIsoLower (j : ℤ) (X : C) :
    ((identityDisk C j).obj X).X (j - 1) ≅ X :=
  doubleXIso₀ (𝟙 X) (CycleSpec.adjacent j)

private def diskIsoUpper (j : ℤ) (X : C) :
    ((identityDisk C j).obj X).X j ≅ X :=
  doubleXIso₁ (𝟙 X) (CycleSpec.adjacent j) (by omega)

private theorem disk_zero (j : ℤ) (X : C) {k : ℤ} (hl : k ≠ j - 1) (hr : k ≠ j) :
    IsZero (((identityDisk C j).obj X).X k) :=
  isZero_double_X (𝟙 X) (CycleSpec.adjacent j) k hl hr

@[simp]
private theorem identityDisk_map_lower (j : ℤ) {X Y : C} (f : X ⟶ Y) :
    ((identityDisk C j).map f).f (j - 1) =
      (diskIsoLower j X).hom ≫ f ≫ (diskIsoLower j Y).inv := by
  unfold identityDisk diskIsoLower
  simp

@[simp]
private theorem identityDisk_map_upper (j : ℤ) {X Y : C} (f : X ⟶ Y) :
    ((identityDisk C j).map f).f j =
      (diskIsoUpper j X).hom ≫ f ≫ (diskIsoUpper j Y).inv := by
  unfold identityDisk diskIsoUpper
  simp

private theorem identityDisk_additive (j : ℤ) : (identityDisk C j).Additive where
  map_add {X Y} f g := by
    apply from_double_hom_ext (hi₀₁ := CycleSpec.adjacent j)
    · change ((identityDisk C j).map (f + g)).f (j - 1) =
        ((identityDisk C j).map f).f (j - 1) + ((identityDisk C j).map g).f (j - 1)
      simp [Preadditive.add_comp, Preadditive.comp_add]
    · change ((identityDisk C j).map (f + g)).f j =
        ((identityDisk C j).map f).f j + ((identityDisk C j).map g).f j
      simp [Preadditive.add_comp, Preadditive.comp_add]

private theorem identityDisk_supported (j : ℤ) (X : C) (ha : a < j) (hb : j ≤ b) :
    IsSupported a b ((identityDisk C j).obj X) :=
  fun k hk => disk_zero j X (by omega) (by omega)

private theorem ambient_identityDisk_acyclic (j : ℤ) (X : E) :
    ((ambient i).obj ((identityDisk E j).obj X)).Acyclic := by
  let K := (ambient i).obj ((identityDisk E j).obj X)
  have hzero (n : ℤ) (hl : n ≠ j - 1) (hr : n ≠ j) : IsZero (K.X n) :=
    i.map_isZero (disk_zero j X hl hr)
  have hd : IsIso (K.d (j - 1) j) := by
    change IsIso (i.map (((identityDisk E j).obj X).d (j - 1) j))
    rw [show ((identityDisk E j).obj X).d (j - 1) j =
        (diskIsoLower j X).hom ≫ 𝟙 X ≫ (diskIsoUpper j X).inv from
      double_d _ _ (by omega)]
    infer_instance
  intro n
  by_cases hn : n = j - 1
  · subst n
    refine (K.exactAt_iff' (j - 1 - 1) (j - 1) j (prev_eq_sub_one _) ((next_eq_add_one _).trans (by omega))).mpr ?_
    let S := K.sc' (j - 1 - 1) (j - 1) j
    exact (S.exact_iff_mono ((hzero _ (by omega) (by omega)).eq_of_src _ _)).mpr (inferInstanceAs (Mono (K.d (j - 1) j)))
  · by_cases hn' : n = j
    · subst n
      refine (K.exactAt_iff' (j - 1) j (j + 1) (prev_eq_sub_one j) (next_eq_add_one j)).mpr ?_
      let S := K.sc' (j - 1) j (j + 1)
      exact (S.exact_iff_epi ((hzero _ (by omega) (by omega)).eq_of_tgt _ _)).mpr (inferInstanceAs (Epi (K.d (j - 1) j)))
    · exact ExactAt.of_isZero (hzero n hn hn')

/-- The identity disk, valued in the acyclic interval category. -/
def identityDiskInterval (j : ℤ) (ha : a < j) (hb : j ≤ b) : E ⥤ IntervalAcyclic i a b :=
  (objects i (some (a, b)) true).lift (identityDisk E j)
    (fun X => ⟨identityDisk_supported j X ha hb, fun _ => ambient_identityDisk_acyclic j X⟩)

private def toTopDisk (K : CochainComplex C ℤ) (j : ℤ) :
    K ⟶ (identityDisk C j).obj (K.X j) where
  f k :=
    if hl : k = j - 1 then
      eqToHom (congrArg K.X hl) ≫ K.d (j - 1) j ≫ (diskIsoLower j (K.X j)).inv ≫
        eqToHom (congrArg ((identityDisk C j).obj (K.X j)).X hl.symm)
    else if hr : k = j then
      eqToHom (congrArg K.X hr) ≫ (diskIsoUpper j (K.X j)).inv ≫
        eqToHom (congrArg ((identityDisk C j).obj (K.X j)).X hr.symm)
    else 0
  comm' k l hkl := by
    change k + 1 = l at hkl
    have hlower : j - 1 ≠ j := by omega
    by_cases hk : k = j - 1
    · subst k
      have he : l = j := by omega
      clear hkl
      subst l
      simp [hlower.symm, show ((identityDisk C j).obj (K.X j)).d (j - 1) j =
          (diskIsoLower j (K.X j)).hom ≫ 𝟙 _ ≫ (diskIsoUpper j (K.X j)).inv from
        double_d _ _ hlower]
    · rw [dite_eq_right hk]
      have hz : ((identityDisk C j).obj (K.X j)).d k l = 0 :=
        double_d_eq_zero₀ (𝟙 (K.X j)) (CycleSpec.adjacent j) k l hk
      rw [hz, comp_zero]
      by_cases hl : l = j - 1
      · clear hkl
        subst l
        simp [K.d_comp_d_assoc]
      · rw [dite_eq_right hl]
        rw [dite_eq_right (show l ≠ j by omega), comp_zero]

@[simp]
private theorem toTopDisk_lower (K : CochainComplex C ℤ) (j : ℤ) :
    (toTopDisk K j).f (j - 1) = K.d (j - 1) j ≫ (diskIsoLower j (K.X j)).inv := by
  simp [toTopDisk]

@[simp]
private theorem toTopDisk_upper (K : CochainComplex C ℤ) (j : ℤ) :
    (toTopDisk K j).f j = (diskIsoUpper j (K.X j)).inv := by
  simp [toTopDisk, show j ≠ j - 1 by omega]

private theorem toTopDisk_naturality {K L : CochainComplex C ℤ} (f : K ⟶ L) (j : ℤ) :
    f ≫ toTopDisk L j = toTopDisk K j ≫ (identityDisk C j).map (f.f j) := by
  apply to_double_hom_ext (hi₀₁ := CycleSpec.adjacent j)
  · simp only [comp_f, toTopDisk_lower, identityDisk_map_lower, assoc, Iso.inv_hom_id_assoc,
      Hom.comm_assoc]
  · simp only [comp_f, toTopDisk_upper, identityDisk_map_upper, Iso.inv_hom_id_assoc]



private def diskHomEquiv (j : ℤ) (X : C) (K : CochainComplex C ℤ) :
    ((identityDisk C j).obj X ⟶ K) ≃ (X ⟶ K.X (j - 1)) :=
  (evalCompCoyonedaCorepresentableByDoubleId (CycleSpec.adjacent j) (by omega) X).homEquiv

private def identityDiskAdjunction (j : ℤ) :
    identityDisk C j ⊣ eval C (ComplexShape.up ℤ) (j - 1) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := diskHomEquiv j
      homEquiv_naturality_left_symm := by
        intro X' X K f g
        apply (diskHomEquiv j X' K).injective
        change (diskHomEquiv j X' K) ((diskHomEquiv j X' K).symm (f ≫ g)) = _
        rw [(diskHomEquiv j X' K).apply_symm_apply]
        change f ≫ g = (diskIsoLower j X').inv ≫
          ((identityDisk C j).map f ≫ (diskHomEquiv j X K).symm g).f (j - 1)
        rw [comp_f, identityDisk_map_lower]
        simp only [Iso.inv_hom_id_assoc, assoc]
        change f ≫ g = f ≫ diskHomEquiv j X K ((diskHomEquiv j X K).symm g)
        simp
      homEquiv_naturality_right := by
        intro X K L f g
        change (diskIsoLower j X).inv ≫ (f ≫ g).f (j - 1) =
          ((diskIsoLower j X).inv ≫ f.f (j - 1)) ≫ g.f (j - 1)
        rw [comp_f, assoc] }

private theorem identityDiskInterval_additive (j : ℤ) (ha : a < j) (hb : j ≤ b) :
    (identityDiskInterval (i := i) j ha hb).Additive := by
  let V := (objects i (some (a, b)) true).ι
  letI : (identityDiskInterval (i := i) j ha hb ⋙ V).Additive := identityDisk_additive j
  exact Functor.additive_of_comp_faithful _ V

private def evaluateTopDisk (j : ℤ) (ha : a < j) (hb : j ≤ b) :
    𝟭 (IntervalAcyclic i a b) ⟶ evaluation i (some (a, b)) true j ⋙ identityDiskInterval j ha hb where
  app X := ⟨toTopDisk X.obj j⟩
  naturality _ _ f := ObjectProperty.hom_ext _ (toTopDisk_naturality f.hom j)

end IdentityDisks

section DiskExactness

open Waldhausen
local notation "WExact" => _root_.Specs.KTheoryFoundations.Waldhausen.isExact

private theorem identityDiskInterval_cofibration (j : ℤ) (ha : a < j) (hb : j ≤ b)
    {X Y : E} {f : X ⟶ Y} (hf : ExactStructureData.IsFirstLeg D.IsConflation f) :
    cofibrations D ((identityDiskInterval (i := i) j ha hb).map f) := by
  intro n
  change ExactStructureData.IsFirstLeg D.IsConflation (((identityDisk E j).map f).f n)
  by_cases hl : n = j - 1
  · subst n
    exact ExactStructure.admissibleMono_of_iso D hf (diskIsoLower j X).symm (diskIsoLower j Y).symm (by simp)
  · by_cases hr : n = j
    · subst n
      exact ExactStructure.admissibleMono_of_iso D hf (diskIsoUpper j X).symm (diskIsoUpper j Y).symm (by simp)
    · let q := ((identityDisk E j).map f).f n
      letI : IsIso q := (disk_zero j X hl hr).isIso (disk_zero j Y hl hr) _
      exact ExactStructure.admissibleMono_of_iso D (D.admissibleMono_id _) (.refl _) (asIso q) (by change 𝟙 _ ≫ q = 𝟙 _ ≫ q; rfl)

private theorem diskInterval_exact (j : ℤ) (ha : a < j) (hb : j ≤ b)
    (V : WaldhausenStructure E) (hV : V.cofibrations = fun _ _ f =>
      ExactStructureData.IsFirstLeg D.IsConflation f)
    (hv : V.weakEquivalences = MorphismProperty.isomorphisms E)
    (W : WaldhausenStructure (IntervalAcyclic i a b)) (hW : IsIntervalStructure D W) :
    WExact V W (identityDiskInterval j ha hb) := by
  let F := identityDiskInterval (i := i) j ha hb
  letI := identityDiskInterval_additive (i := i) j ha hb
  refine ⟨F.map_isZero V.zeroIsZero, ?_, ?_, ?_⟩
  · intro X Y f hf
    rw [hV] at hf
    rw [hW.1]
    exact identityDiskInterval_cofibration j ha hb hf
  · intro X Y f hf
    rw [hv] at hf
    letI : IsIso f := hf
    exact W.isomorphisms_le_weakEquivalences _ (MorphismProperty.isomorphisms.infer_property _)
  · intro X Y Z P f g s t _ sq
    letI := (identityDiskAdjunction (C := E) j).isLeftAdjoint
    exact IsPushout.of_map_of_faithful (objects i (some (a, b)) true).ι
      ((identityDisk E j).map_isPushout sq)

private theorem topEval_disk_exact (h : Embedding D i) (hab : a < b)
    (W : WaldhausenStructure (IntervalAcyclic i a b)) (hW : IsIntervalStructure D W) :
    WExact W W (evaluation i (some (a, b)) true b ⋙ identityDiskInterval b hab le_rfl) := by
  let F := evaluation i (some (a, b)) true b ⋙ identityDiskInterval (i := i) b hab le_rfl
  letI := h.full
  letI := h.faithful
  letI := identityDiskInterval_additive (i := i) b hab le_rfl
  refine ⟨F.map_isZero W.zeroIsZero, ?_, ?_, ?_⟩
  · intro X Y f hf
    rw [hW.1] at hf ⊢
    exact identityDiskInterval_cofibration b hab le_rfl (hf b)
  · intro X Y f hf
    rw [hW.2] at hf
    letI : IsIso f := hf
    exact W.isomorphisms_le_weakEquivalences _ (MorphismProperty.isomorphisms.infer_property _)
  · intro X Y Z P f g s t hf sq
    rw [hW.1] at hf
    have hs : IsPushout (f.hom.f b) (g.hom.f b) (s.hom.f b) (t.hom.f b) := by
      apply IsPushout.of_map_of_faithful i
      exact (eval A (ComplexShape.up ℤ) b).map_isPushout (map_pushout h sq hf)
    letI := (identityDiskAdjunction (C := E) b).isLeftAdjoint
    exact IsPushout.of_map_of_faithful (objects i (some (a, b)) true).ι
      ((identityDisk E b).map_isPushout hs)

end DiskExactness

section TopSequence

open Waldhausen
open private pushout_of_cokernel cokernel_of_pushout lift_right from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Complexes.BoundedExactComplexes

local notation "WExactFunctor" => _root_.Specs.KTheoryFoundations.Waldhausen.exactFunctor
local notation "WExactSequence" =>
  _root_.Specs.KTheoryFoundations.Waldhausen.isExactNaturalCofibrationSequence

private theorem shortExact_pushout_comparison {B : Type*} [Category* B] [Abelian B]
    {S T : ShortComplex B} (hS : S.ShortExact) (hT : T.ShortExact)
    (φ : S ⟶ T) {P : B} {j : S.X₂ ⟶ P} {k : T.X₁ ⟶ P} (hp : IsPushout S.f φ.τ₁ j k)
    {Q : B} {q : T.X₃ ⟶ Q} {h : φ.τ₃ ≫ q = 0}
    (hQ : (ShortComplex.mk φ.τ₃ q h).ShortExact) :
    let m := hp.desc φ.τ₂ T.f φ.comm₁₂.symm
    ∃ hz : m ≫ T.g ≫ q = 0, (ShortComplex.mk m (T.g ≫ q) hz).ShortExact := by
  let p := hp.desc S.g 0 (by simp)
  have hj : j ≫ p = S.g := hp.inl_desc _ _ _
  have hk : k ≫ p = 0 := hp.inr_desc _ _ _
  let m := hp.desc φ.τ₂ T.f φ.comm₁₂.symm
  have hm : k ≫ m = T.f := hp.inr_desc _ _ _
  have hsquare : p ≫ φ.τ₃ = m ≫ T.g := by
    apply hp.hom_ext
    · rw [reassoc_of% hj, ← assoc j m, hp.inl_desc]
      exact φ.comm₂₃.symm
    · rw [reassoc_of% hk, hp.inr_desc_assoc, zero_comp, T.zero]
  have hSp := pushout_of_cokernel hS.gIsCokernel (isZero_zero B)
    (0 : S.X₁ ⟶ 0) (0 : (0 : B) ⟶ S.X₃)
  have hTp := pushout_of_cokernel hT.gIsCokernel (isZero_zero B)
    (0 : T.X₁ ⟶ 0) (0 : (0 : B) ⟶ T.X₃)
  have hP : IsPushout k (0 : T.X₁ ⟶ 0) p (0 : (0 : B) ⟶ S.X₃) := by
    have hbig : IsPushout (φ.τ₁ ≫ (0 : T.X₁ ⟶ 0)) S.f 0 (j ≫ p) := by
      simpa only [comp_zero, hj] using hSp.flip
    exact (hbig.of_left (by rw [hk, comp_zero]) hp.flip).flip
  have ht : IsPushout p m φ.τ₃ T.g := by
    have hbig : IsPushout (0 : T.X₁ ⟶ 0) (k ≫ m)
        ((0 : (0 : B) ⟶ S.X₃) ≫ φ.τ₃) T.g := by
      simpa only [hm, zero_comp] using hTp.flip
    exact hbig.of_top hsquare hP.flip
  letI := hS.mono_f
  letI := hT.mono_f
  letI : Mono k := Abelian.mono_inr_of_isColimit S.f φ.τ₁ hp.isColimit
  let U := ShortComplex.mk k p hk
  have hU := U.exact_of_g_is_cokernel (cokernel_of_pushout hP (isZero_zero B))
  let ψ : U ⟶ T := ⟨𝟙 _, m, φ.τ₃, by simpa using hm.symm, hsquare.symm⟩
  letI : Mono ψ.τ₁ := inferInstanceAs (Mono (𝟙 T.X₁))
  letI : Mono ψ.τ₃ := hQ.mono_f
  letI : Mono m := ShortComplex.mono_τ₂_of_exact_of_mono ψ hU
  have qq := pushout_of_cokernel hQ.gIsCokernel (isZero_zero B)
    (0 : S.X₃ ⟶ 0) (0 : (0 : B) ⟶ Q)
  have hMq : IsPushout m (0 : P ⟶ 0) (T.g ≫ q) (0 : (0 : B) ⟶ Q) := by
    simpa only [comp_zero] using ht.flip.paste_vert qq
  have hz : m ≫ T.g ≫ q = 0 := by simpa using hMq.w
  let V := ShortComplex.mk m (T.g ≫ q) hz
  have hV := V.exact_and_epi_g_iff_g_is_cokernel.mpr ⟨cokernel_of_pushout hMq (isZero_zero B)⟩
  exact ⟨hz, ShortComplex.ShortExact.mk' hV.1 (inferInstanceAs (Mono m)) hV.2⟩

private theorem interval_naturalSequence_of_conflations (h : Embedding D i)
    (W : WaldhausenStructure (IntervalAcyclic i a b)) (hW : IsIntervalStructure D W)
    {F G H : WExactFunctor W W} (s : F.val ⟶ G.val) (p : G.val ⟶ H.val)
    (hex : ∀ X, ∃ hz : s.app X ≫ p.app X = 0,
      conflations D (ShortComplex.mk (s.app X) (p.app X) hz)) :
    WExactSequence W W s p := by
  letI := h.full
  letI := h.faithful
  refine ⟨?_, ?_⟩
  · intro X
    obtain ⟨hz, hs⟩ := hex X
    exact (cofibrationSequence_iff h W hW.1 hz).mpr hs
  · intro X Y f hf
    obtain ⟨hX, hs⟩ := hex X
    obtain ⟨hY, ht⟩ := hex Y
    let J := inclusion i (some (a, b)) true
    let S := (ShortComplex.mk (s.app X) (p.app X) hX).map J
    let T := (ShortComplex.mk (s.app Y) (p.app Y) hY).map J
    let φ : S ⟶ T :=
      ⟨J.map (F.val.map f), J.map (G.val.map f), J.map (H.val.map f),
        by
          change J.map (F.val.map f) ≫ J.map (s.app Y) = J.map (s.app X) ≫ J.map (G.val.map f)
          exact (J.map_comp _ _).symm.trans ((J.congr_map (s.naturality f)).trans (J.map_comp _ _)),
        by
          change J.map (G.val.map f) ≫ J.map (p.app Y) = J.map (p.app X) ≫ J.map (H.val.map f)
          exact (J.map_comp _ _).symm.trans ((J.congr_map (p.naturality f)).trans (J.map_comp _ _))⟩
    have hi := (cofibrations_iff h (s.app X)).mpr ⟨_, _, hX, hs⟩
    obtain ⟨P, j, k, hp, _⟩ := exists_pushout h hi (F.val.map f)
    let hp' := hp.of_map_of_faithful J
    let sq : CommSq (s.app X) (F.val.map f) (G.val.map f) (s.app Y) := ⟨(s.naturality f).symm⟩
    let m := hp'.desc (G.val.map f) (s.app Y) sq.w
    have hm : J.map m = hp.desc φ.τ₂ T.f φ.comm₁₂.symm := by
      apply hp.hom_ext
      · rw [← J.map_comp, hp'.inl_desc, hp.inl_desc]
      · rw [← J.map_comp, hp'.inr_desc, hp.inr_desc]
        rfl
    obtain ⟨Q, q, hz, hq⟩ := (interval_cofibration_iff h hW _).mp (H.property.2.1 f hf)
    obtain ⟨hcomp, hExact⟩ := shortExact_pushout_comparison ((conflation_iff h _).mp hs)
      ((conflation_iff h _).mp ht) φ hp hq
    have hw : m ≫ (p.app Y ≫ q) = 0 := J.map_injective (by
      rw [J.map_comp, J.map_comp, J.map_zero, hm]
      exact hcomp)
    exact ⟨P, j, k, hp', (interval_cofibration_iff h hW _).mpr
      ⟨Q, p.app Y ≫ q, hw, by
        let U := (ShortComplex.mk m (p.app Y ≫ q) hw).map J
        let V := ShortComplex.mk (hp.desc φ.τ₂ T.f φ.comm₁₂.symm) (T.g ≫ J.map q) hcomp
        let e : U ≅ V := ShortComplex.isoMk (.refl _) (.refl _) (.refl _)
          (by change 𝟙 _ ≫ V.f = J.map m ≫ 𝟙 _; rw [id_comp, comp_id]; exact hm.symm)
          (by change 𝟙 _ ≫ (J.map (p.app Y) ≫ J.map q) = J.map (p.app Y ≫ q) ≫ 𝟙 _
              rw [id_comp, comp_id, J.map_comp])
        exact ShortComplex.shortExact_of_iso e.symm hExact⟩⟩



private theorem toTopDisk_off (K : CochainComplex E ℤ) (j n : ℤ)
    (hl : n ≠ j - 1) (hr : n ≠ j) : (toTopDisk K j).f n = 0 := by
  simp [toTopDisk, hl, hr]

private theorem ambient_topDisk_shortExact (X : IntervalAcyclic i a b) :
    let K := (ambient i).obj X.obj
    let p := (ambient i).map (toTopDisk X.obj b)
    ∃ hz : K.ιTruncLE (b - 1) ≫ p = 0,
      (ShortComplex.mk (K.ιTruncLE (b - 1)) p hz).ShortExact := by
  let K := (ambient i).obj X.obj
  let p := (ambient i).map (toTopDisk X.obj b)
  let I := CochainComplex.ιTruncLE K (b - 1)
  have hkl (n : ℤ) (hn : b < n) : IsZero (K.X n) :=
    i.map_isZero (X.property.1 n (Or.inr hn))
  have ht (n : ℤ) (hn : b - 1 < n) : IsZero ((K.truncLE (b - 1)).X n) :=
    (K.truncLE (b - 1)).isZero_of_isStrictlyLE (b - 1) n hn
  have hl : p.f (b - 1) = K.d (b - 1) b ≫ i.map (diskIsoLower b (X.obj.X b)).inv := by
    change i.map ((toTopDisk X.obj b).f (b - 1)) = _
    rw [toTopDisk_lower, i.map_comp]
    rfl
  have hu : p.f b = i.map (diskIsoUpper b (X.obj.X b)).inv := by
    change i.map ((toTopDisk X.obj b).f b) = _
    rw [toTopDisk_upper]
  have hz : I ≫ p = 0 := by
    ext n
    change I.f n ≫ p.f n = 0
    by_cases hn : n = b - 1
    · subst n
      rw [hl, iotaTruncLE_at_boundary, assoc, reassoc_of% K.iCycles_d (b - 1) b, zero_comp, comp_zero]
    · by_cases hn' : n = b
      · subst n
        exact (ht _ (by omega)).eq_of_src _ _
      · change I.f n ≫ i.map ((toTopDisk X.obj b).f n) = 0
        rw [toTopDisk_off _ _ _ hn hn', i.map_zero, comp_zero]
  refine ⟨hz, ?_⟩
  let S := ShortComplex.mk I p hz
  apply (shortExact_iff_degreewise_shortExact S).mpr
  intro n
  let R := S.map (eval A (ComplexShape.up ℤ) n)
  by_cases hn : n = b - 1
  · subst n
    have hc (j k : ℤ) (hk : j + 1 = k) :
        (ShortComplex.mk (K.iCycles j) (K.toCycles j k)
          (by simp only [← cancel_mono (K.iCycles k), assoc, toCycles_i, zero_comp, iCycles_d])).ShortExact := by
      subst k
      exact ambientCycleSequence_shortExact K (X.property.2 rfl) j
    let U := ShortComplex.mk (K.iCycles (b - 1)) (K.toCycles (b - 1) b)
      (by simp only [← cancel_mono (K.iCycles b), assoc, toCycles_i, zero_comp, iCycles_d])
    let ec := K.iCyclesIso b (b + 1) (next_eq_add_one b) ((hkl _ (by omega)).eq_of_tgt _ _)
    let ed := i.mapIso (diskIsoLower b (X.obj.X b)) ≪≫ ec.symm
    have e : R ≅ U := ShortComplex.isoMk (K.truncLEXIsoCycles (b - 1)) (.refl _) ed
      (by
        change _ ≫ K.iCycles (b - 1) = I.f (b - 1) ≫ 𝟙 _
        rw [comp_id, iotaTruncLE_at_boundary])
      (by
        change 𝟙 _ ≫ K.toCycles (b - 1) b = p.f (b - 1) ≫ ed.hom
        have he : ec.hom = K.iCycles b := rfl
        rw [← cancel_mono ec.hom, id_comp, hl, assoc, assoc]
        rw [he, toCycles_i, ← he]
        simp [ed, ← i.map_comp]
        exact (comp_id _).symm)
    exact ShortComplex.shortExact_of_iso e.symm (hc _ _ (by omega))
  · rcases lt_or_gt_of_ne hn with hn | hn
    · letI : IsIso (I.f n) := isIso_iotaTruncLE_at_lt K hn
      have hepi : Epi R.f := inferInstanceAs (Epi (I.f n))
      have hmono : Mono R.f := inferInstanceAs (Mono (I.f n))
      have he : IsZero R.X₃ := i.map_isZero (disk_zero b (X.obj.X b) (by omega) (by omega))
      exact ShortComplex.ShortExact.mk' ((R.exact_iff_epi (he.eq_of_tgt _ _)).mpr hepi) hmono (he.epi _)
    · have hf : IsZero R.X₁ := ht n hn
      by_cases hnb : n = b
      · subst n
        letI : IsIso (p.f b) := by rw [hu]; infer_instance
        exact ShortComplex.ShortExact.mk'
          ((R.exact_iff_mono (hf.eq_of_src _ _)).mpr (inferInstanceAs (Mono (p.f b))))
          (hf.mono _) (inferInstanceAs (Epi (p.f b)))
      · have hmid : IsZero R.X₂ := hkl n (by omega)
        have hright : IsZero R.X₃ := i.map_isZero (disk_zero b (X.obj.X b) (by omega) hnb)
        exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_isZero_X₂ R hmid)
          (hf.mono _) (hright.epi _)

private def topCycleEvaluationIso (h : Embedding D i) (Z : CycleFunctors i a b) :
    Z.cycle b ≅ evaluation i (some (a, b)) true b := by
  letI := h.full
  letI := h.faithful
  let J := inclusion i (some (a, b)) true
  have hlast (X : IntervalAcyclic i a b) :
      IsZero ((J.obj X).X (b + 1)) := i.map_isZero (X.property.1 _ (Or.inr (by omega)))
  let e (X : IntervalAcyclic i a b) :=
    (J.obj X).iCyclesIso b (b + 1) (next_eq_add_one b) ((hlast X).eq_of_tgt _ _)
  let iso : J ⋙ cyclesFunctor A (ComplexShape.up ℤ) b ≅
      evaluation i (some (a, b)) true b ⋙ i :=
    NatIso.ofComponents e (fun f => cyclesMap_i (J.map f) b)
  exact ((Functor.FullyFaithful.ofFullyFaithful (F := i)).whiskeringRight _).preimageIso
    (Z.ambientIso b ≪≫ iso)

private theorem topSequenceData (h : Embedding D i) (hab : a < b)
    (W : WaldhausenStructure (IntervalAcyclic i a b))
    (W' : WaldhausenStructure (IntervalAcyclic i a (b - 1)))
    (hW : IsIntervalStructure D W) (hW' : IsIntervalStructure D W') :
    ∃ (T : WExactFunctor W W')
      (_hJ : _root_.Specs.KTheoryFoundations.Waldhausen.isExact W' W
        (extendInterval (i := i) (a := a) (b := b - 1) (c := a) (d := b) le_rfl (by omega)))
      (_e : T.val ⋙ inclusion i (some (a, b - 1)) true ≅
        inclusion i (some (a, b)) true ⋙ (ComplexShape.embeddingUpIntLE (b - 1)).truncLEFunctor A)
      (F G H : WExactFunctor W W) (_hF : F.val = T.val ⋙ extendInterval le_rfl (by omega))
      (hG : G.val = 𝟭 _) (_hH : H.val =
        evaluation i (some (a, b)) true b ⋙ identityDiskInterval b hab le_rfl)
      (s : F.val ⟶ G.val) (p : G.val ⟶ H.val),
        WExactSequence W W s p ∧
        ∀ X, ∃ e' : (inclusion i (some (a, b)) true).obj (F.val.obj X) ≅
            ((ambient i).obj X.obj).truncLE (b - 1),
          (inclusion i (some (a, b)) true).map (s.app X) ≫
            (inclusion i (some (a, b)) true).map (eqToHom (congrArg (fun G => G.obj X) hG)) =
              e'.hom ≫ ((ambient i).obj X.obj).ιTruncLE (b - 1) := by
  letI := h.full
  letI := h.faithful
  obtain ⟨T, ⟨e⟩⟩ := existsLiftedTopTruncation h hab
  let J := extendInterval (i := i) (a := a) (b := b - 1) (c := a) (d := b) le_rfl (by omega)
  have hJ := extendInterval_exact h (a := a) (b := b - 1) (c := a) (d := b)
    le_rfl (by omega) W' W hW' hW
  let T' : WExactFunctor W W' := ⟨T, liftedTopTruncation_exact h T e W W' hW hW'⟩
  let F : WExactFunctor W W := ⟨T ⋙ J, SConstructionSpec.exactComposite T'.property hJ⟩
  let G : WExactFunctor W W := ⟨𝟭 _, ⟨W.zeroIsZero, fun {_ _} _ hf => hf, fun {_ _} _ hf => hf, fun {_ _ _ _ _ _ _ _} _ hp => hp⟩⟩
  let H : WExactFunctor W W := ⟨_, topEval_disk_exact h hab W hW⟩
  let L := inclusion i (some (a, b)) true
  let ff := (Functor.FullyFaithful.ofFullyFaithful (F := L)).whiskeringRight (IntervalAcyclic i a b)
  let α : F.val ⋙ L ⟶ G.val ⋙ L := e.hom ≫
    Functor.whiskerLeft L ((ComplexShape.embeddingUpIntLE (b - 1)).ιTruncLENatTrans A)
  let s : F.val ⟶ G.val := ff.preimage α
  let p : G.val ⟶ H.val := evaluateTopDisk b hab le_rfl
  have hs (X : IntervalAcyclic i a b) : L.map (s.app X) =
      e.hom.app X ≫ (L.obj X).ιTruncLE (b - 1) :=
    NatTrans.congr_app (ff.map_preimage α) X
  have hex (X : IntervalAcyclic i a b) :
      ∃ hz : s.app X ≫ p.app X = 0, conflations D (ShortComplex.mk (s.app X) (p.app X) hz) := by
    obtain ⟨hz, hExact⟩ := ambient_topDisk_shortExact X
    have hz' : s.app X ≫ p.app X = 0 := L.map_injective (by
      rw [L.map_comp, L.map_zero, hs, assoc]
      exact (congrArg (fun f => e.hom.app X ≫ f) hz).trans comp_zero)
    refine ⟨hz', (conflation_iff h _).mpr ?_⟩
    let R := ShortComplex.mk ((L.obj X).ιTruncLE (b - 1))
      ((ambient i).map (toTopDisk X.obj b)) hz
    let S := (ShortComplex.mk (s.app X) (p.app X) hz').map L
    let iso : R ≅ S := ShortComplex.isoMk (e.app X).symm (.refl _) (.refl _) (by
        change (e.app X).inv ≫ L.map (s.app X) = (L.obj X).ιTruncLE (b - 1) ≫ 𝟙 _
        rw [hs, comp_id]
        exact (e.app X).inv_hom_id_assoc _) (by
          change 𝟙 _ ≫ R.g = R.g ≫ 𝟙 _
          rw [id_comp, comp_id])
    exact ShortComplex.shortExact_of_iso iso hExact
  refine ⟨T', hJ, e, F, G, H, rfl, rfl, rfl, s, p,
    interval_naturalSequence_of_conflations h W hW s p hex, ?_⟩
  intro X
  refine ⟨e.app X, ?_⟩
  change L.map (s.app X) ≫ L.map (𝟙 X) = _
  exact (congrArg (L.map (s.app X) ≫ ·) (L.map_id X)).trans ((comp_id _).trans (hs X))

theorem recursiveCycleSequence_conditional
    (_ : ConnectiveSpectrumConstruction.{u}) (_ : SpectrumAdditivity.{u}) :
    RecursiveCycleSequence.{u,v,u',v'} := by
  intro E _ _ _ A _ _ D i h a b hab
  letI := h.additive
  intro Z W W' hW hW'
  obtain ⟨T, hJ, e, F, G, H, hF, hG, hH, s, p, hSeq, hmap⟩ :=
    topSequenceData h hab W W' hW hW'
  refine ⟨T, hJ, F, G, H, hG, hF, ⟨s, p, hSeq, hmap⟩, ?_⟩
  exact ⟨Functor.isoWhiskerRight (eqToIso hH) (objects i (some (a, b)) true).ι ≪≫
      Functor.isoWhiskerRight (topCycleEvaluationIso h Z).symm (identityDisk E b)⟩

end TopSequence



section CycleFamilies

open Waldhausen
open private family_pushout family_pushout_app from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.RelativeCofibrations

local notation "WExact" => _root_.Specs.KTheoryFoundations.Waldhausen.isExact

private theorem cycleDegree_range (a b j : ℤ) :
    (∃ t : Fin (b - a).toNat, cycleDegree a b t = j) ↔ a < j ∧ j ≤ b := by
  constructor
  · rintro ⟨t, rfl⟩
    have ht := t.isLt
    dsimp [cycleDegree]
    omega
  · rintro ⟨ha, hb⟩
    exact ⟨⟨(j - a - 1).toNat, by omega⟩, by dsimp [cycleDegree]; omega⟩

private theorem cycleZero_outside (h : Embedding D i) (Z : CycleFunctors i a b)
    (X : IntervalAcyclic i a b) (j : ℤ) (hj : j ≤ a ∨ b < j) :
    IsZero ((Z.cycle j).obj X) := by
  letI := h.full
  letI := h.faithful
  by_cases ha : j = a
  · subst j
    exact ((liftIntervalCycles_exact h Z).2.1 X).1
  · apply IsZero.of_full_of_faithful_of_isZero i
    apply IsZero.of_iso _ ((Z.ambientIso j).app X)
    exact ambientCycles_zero_of_term_zero _ j
      (i.map_isZero (X.property.1 j (hj.imp (fun hja => lt_of_le_of_ne hja ha) id)))

variable [M : RelativeSModels.{u}]

private theorem familyProjection_exact {C : Type u} [Category.{u} C] (V : WaldhausenStructure C)
    {n : ℕ} (t : Fin n) :
    WExact (familyStructure V n) V (CategoryTheory.Pi.eval (fun _ : Fin n => C) t) := by
  refine ⟨V.zeroIsZero, ?_, ?_, ?_⟩
  · intro _ _ f hf
    exact hf t
  · intro _ _ f hf
    exact hf t
  · intro _ _ _ _ _ _ _ _ hf sq
    exact family_pushout_app (W := V) hf sq t

private theorem exact_pi' {C L : Type u} [Category.{u} C] [Category.{u} L]
    (W : WaldhausenStructure C) (V : WaldhausenStructure L) {n : ℕ}
    (F : Fin n → C ⥤ L) (hF : ∀ t, WExact W V (F t)) :
    WExact W (familyStructure V n) (Functor.pi' F) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨fun X => ⟨⟨fun t => (hF t).1.to_ (X t)⟩,
      fun f => funext fun t => (hF t).1.eq_of_src _ _⟩,
      fun X => ⟨⟨fun t => (hF t).1.from_ (X t)⟩,
        fun f => funext fun t => (hF t).1.eq_of_tgt _ _⟩⟩
  · intro _ _ f hf t
    exact (hF t).2.1 f hf
  · intro _ _ f hf t
    exact (hF t).2.2.1 f hf
  · intro _ _ _ _ _ _ _ _ hf sq
    exact family_pushout fun t => (hF t).2.2.2 hf sq

omit M in
private theorem exactConstZero {C L : Type u} [Category.{u} C] [Category.{u} L]
    (W : WaldhausenStructure C) (V : WaldhausenStructure L) :
    WExact W V ((Functor.const C).obj V.zero) := by
  refine ⟨V.zeroIsZero, ?_, ?_, ?_⟩
  · intro _ _ _ _
    exact V.cofibration_from_zero _ _
  · intro _ _ _ _
    exact V.weakEquivalences.id_mem _
  · intro _ _ _ _ _ _ _ _ _ _
    exact IsPushout.of_id_fst

private theorem extendFamily_exact {L : Type u} [Category.{u} L]
    (V : WaldhausenStructure L) (a b c d : ℤ) :
    WExact (familyStructure V (b - a).toNat) (familyStructure V (d - c).toNat)
      (extendFamily L V.zero a b c d) := by
  classical
  unfold extendFamily
  apply exact_pi'
  intro t
  split
  · exact familyProjection_exact V _
  · exact exactConstZero _ _

end CycleFamilies

section SpectrumComparison

open Waldhausen

variable {L : Type u} [Category.{u} L] [Preadditive L] [HasFiniteBiproducts L]
  {J : L ⥤ A} [J.Additive] {D' : ExactStructureData L} [M : RelativeSModels.{u}]

local notation "WExact" => _root_.Specs.KTheoryFoundations.Waldhausen.isExact

omit M in
private theorem intervalCycleFamily_extendIso (h : Embedding D' J) (Z : CycleFunctors J a b)
    {c d : ℤ} (Z' : CycleFunctors J c d) (ha : c ≤ a) (hb : b ≤ d)
    (V : WaldhausenStructure L) :
    Nonempty (extendInterval ha hb ⋙ cycleFamily Z' ≅
      cycleFamily Z ⋙ extendFamily L V.zero a b c d) := by
  classical
  apply Nonempty.intro
  apply NatIso.pi'
  intro t
  let j := cycleDegree c d t
  change extendInterval ha hb ⋙ Z'.cycle j ≅
    cycleFamily Z ⋙ (if h : ∃ s : Fin (b - a).toNat, cycleDegree a b s = j then
      CategoryTheory.Pi.eval (fun _ : Fin (b - a).toNat => L) h.choose
      else (Functor.const _).obj V.zero)
  let e := (cycleIso_extendInterval h ha hb Z Z' j).some
  split
  · rename_i hs
    have he : cycleDegree a b hs.choose = j := hs.choose_spec
    exact e ≪≫ eqToIso (congrArg Z.cycle he.symm)
  · rename_i hs
    have hj : j ≤ a ∨ b < j := by
      rw [cycleDegree_range] at hs
      omega
    have hz (X : IntervalAcyclic J a b) := cycleZero_outside h Z X j hj
    exact e ≪≫ NatIso.ofComponents (fun X => (hz X).iso V.zeroIsZero)
      (fun {X Y} _ => (hz X).eq_of_src _ _)

private theorem exactCycleFamily (h : Embedding D' J) (Z : CycleFunctors J a b)
    (V : WaldhausenStructure L) (hV : V.cofibrations = fun _ _ f =>
      ExactStructureData.IsFirstLeg D'.IsConflation f)
    (W : WaldhausenStructure (IntervalAcyclic J a b)) (hW : IsIntervalStructure D' W) :
    WExact W (familyStructure V (b - a).toNat) (cycleFamily Z) :=
  exact_pi' W V _ fun t => cycleWaldhausenExact h Z V hV W hW (cycleDegree a b t)

private theorem cycleSpectrum_extend (h : Embedding D' J) {c d : ℤ} (ha : c ≤ a) (hb : b ≤ d)
    (V : WaldhausenStructure L) (hV : V.cofibrations = fun _ _ f =>
      ExactStructureData.IsFirstLeg D'.IsConflation f)
    (W : WaldhausenStructure (IntervalAcyclic J a b)) (hW : IsIntervalStructure D' W)
    (W' : WaldhausenStructure (IntervalAcyclic J c d)) (hW' : IsIntervalStructure D' W')
    (Z : CycleFunctors J a b) (Z' : CycleFunctors J c d)
    (K : WaldhausenSpectrumStructure.{u}) (laws : StableSpectrumLaws K) :
    let C := WaldhausenCat.of W
    let C' := WaldhausenCat.of W'
    let P := family (WaldhausenCat.of V) (b - a).toNat
    let P' := family (WaldhausenCat.of V) (d - c).toNat
    stableMap K (C := C) (D := C') (extendInterval ha hb) (extendInterval_exact h ha hb W W' hW hW') ≫
        stableMap K (C := C') (D := P') (cycleFamily Z') (exactCycleFamily h Z' V hV W' hW') =
      stableMap K (C := C) (D := P) (cycleFamily Z) (exactCycleFamily h Z V hV W hW) ≫
        stableMap K (C := P) (D := P') (extendFamily L V.zero a b c d)
          (extendFamily_exact V a b c d) := by
  dsimp only
  obtain ⟨_, hcomp, hiso, _⟩ := laws
  rw [← hcomp, ← hcomp]
  exact hiso _ _ _ _ (intervalCycleFamily_extendIso h Z Z' ha hb V).some

end SpectrumComparison



section DiskSums

open Waldhausen

local notation "WExact" => _root_.Specs.KTheoryFoundations.Waldhausen.isExact

private theorem finiteCoproduct_shortExact {B : Type*} [Category* B] [Abelian B]
    {I : Type} [Finite I] (S : I → ShortComplex B) (hS : ∀ j, (S j).ShortExact) :
    let f : (∐ fun j => (S j).X₁) ⟶ ∐ fun j => (S j).X₂ := Limits.Sigma.map (fun j => (S j).f)
    let g : (∐ fun j => (S j).X₂) ⟶ ∐ fun j => (S j).X₃ := Limits.Sigma.map (fun j => (S j).g)
    ∃ hz : f ≫ g = 0, (ShortComplex.mk f g hz).ShortExact := by
  let F := Limits.Sigma.map (fun j => (S j).f)
  let G := Limits.Sigma.map (fun j => (S j).g)
  have hz : F ≫ G = 0 := by
    apply Sigma.hom_ext
    intro j
    dsimp only [F, G]
    rw [Sigma.ι_map_assoc, Sigma.ι_map, ← assoc, (S j).zero, zero_comp, comp_zero]
  let T := ShortComplex.mk F G hz
  have hT : IsColimit (CokernelCofork.ofπ G hz) := by
    refine CokernelCofork.IsColimit.ofπ _ _ (fun q hq => Sigma.desc (fun j => ?_)) ?_ ?_
    · refine (hS j).gIsCokernel.desc (CokernelCofork.ofπ (Sigma.ι (fun t => (S t).X₂) j ≫ q) ?_)
      calc
        (S j).f ≫ Sigma.ι (fun t => (S t).X₂) j ≫ q =
          Sigma.ι (fun t => (S t).X₁) j ≫ F ≫ q :=
            (Sigma.ι_map_assoc (fun t => (S t).f) j q).symm
        _ = 0 := by rw [hq, comp_zero]
    · intro Z q hq
      apply Sigma.hom_ext
      intro j
      change Sigma.ι _ j ≫ Limits.Sigma.map (fun j => (S j).g) ≫ Sigma.desc _ = Sigma.ι _ j ≫ q
      rw [Sigma.ι_map_assoc, Sigma.ι_comp_desc]
      exact (hS j).gIsCokernel.fac _ WalkingParallelPair.one
    · intro Z q hq m hm
      apply Sigma.hom_ext
      intro j
      letI := (hS j).epi_g
      apply (cancel_epi (S j).g).mp
      have hh : (S j).g ≫ Sigma.ι (fun t => (S t).X₃) j ≫ m =
          Sigma.ι (fun t => (S t).X₂) j ≫ q := by
        calc
          _ = Sigma.ι (fun t => (S t).X₂) j ≫ G ≫ m :=
            (Sigma.ι_map_assoc (fun t => (S t).g) j m).symm
          _ = _ := by rw [hm]
      rw [hh, Sigma.ι_comp_desc]
      have hzj : (S j).f ≫ Sigma.ι (fun t => (S t).X₂) j ≫ q = 0 :=
        ((Sigma.ι_map_assoc (fun t => (S t).f) j q).symm.trans
          (by change Sigma.ι _ j ≫ F ≫ q = 0; rw [hq, comp_zero]))
      exact ((hS j).gIsCokernel.fac (CokernelCofork.ofπ _ hzj) WalkingParallelPair.one).symm
  obtain ⟨he, hG⟩ := T.exact_and_epi_g_iff_g_is_cokernel.mpr ⟨hT⟩
  letI : HasFiniteBiproducts B := HasFiniteBiproducts.of_hasFiniteProducts
  letI (j : I) : Mono (S j).f := (hS j).mono_f
  exact ⟨hz, ShortComplex.ShortExact.mk' he (Limits.Sigma.map_mono (fun j => (S j).f)) hG⟩

private def mapFiniteCoproductIso {B C : Type*} [Category* B] [Category* C]
    [Preadditive B] [Preadditive C] [HasFiniteBiproducts B] [HasFiniteBiproducts C]
    (F : B ⥤ C) [F.Additive] (I : Type) [Finite I] :
    Functor.pi (fun _ : I => F) ⋙ Sigma.functor I ≅ Sigma.functor I ⋙ F :=
  NatIso.ofComponents (fun X => asIso (sigmaComparison F X)) (by
    intro X Y f
    apply Sigma.hom_ext
    intro j
    change Sigma.ι (fun t => F.obj (X t)) j ≫
      Limits.Sigma.map (fun k => F.map (f k)) ≫ sigmaComparison F Y =
        Sigma.ι (fun t => F.obj (X t)) j ≫ sigmaComparison F X ≫
          F.map (show (∐ X) ⟶ (∐ Y) from Limits.Sigma.map f)
    simp only [Sigma.ι_map_assoc, ι_comp_sigmaComparison, ι_comp_sigmaComparison_assoc,
      ← F.map_comp, Sigma.ι_map])



variable {L : Type u} [Category.{u} L] [Preadditive L] [HasFiniteBiproducts L]
  {J : L ⥤ A} [J.Additive] {D' : ExactStructureData L} [M : RelativeSModels.{u}]

private theorem finiteSumInterval_exact (h : Embedding D' J)
    (W : WaldhausenStructure (IntervalAcyclic J a b)) (hW : IsIntervalStructure D' W)
    (n : ℕ) [HasFiniteBiproducts (IntervalAcyclic J a b)] :
    WExact (familyStructure W n) W (Sigma.functor (Fin n)) := by
  let C := IntervalAcyclic J a b
  let L := inclusion J (some (a, b)) true
  letI : HasFiniteBiproducts (CochainComplex A ℤ) := HasFiniteBiproducts.of_hasFiniteProducts
  let S := Sigma.functor (C := C) (Fin n)
  letI := h.full
  letI := h.faithful
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (IsZero.iff_id_eq_zero _).mpr
    apply Sigma.hom_ext
    intro t
    exact W.zeroIsZero.eq_of_src _ _
  · intro X Y f hf
    have hSeq (j : Fin n) :=
      (interval_cofibration_iff h hW (f j)).mp (hf j)
    choose Q p hz hex using hSeq
    let q : Y ⟶ Q := p
    have hzero : S.map f ≫ S.map q = 0 := by
      apply Sigma.hom_ext
      intro j
      change Sigma.ι X j ≫ Limits.Sigma.map f ≫ Limits.Sigma.map q =
        Sigma.ι X j ≫ (0 : (∐ X) ⟶ ∐ Q)
      rw [Sigma.ι_map_assoc, Sigma.ι_map, ← assoc, hz j, zero_comp, comp_zero]
    apply (interval_cofibration_iff h hW _).mpr
    refine ⟨S.obj Q, S.map q, hzero, ?_⟩
    let U := (ShortComplex.mk (S.map f) (S.map q) hzero).map L
    obtain ⟨hu, hU⟩ := finiteCoproduct_shortExact
      (fun j => (ShortComplex.mk (f j) (p j) (hz j)).map L) hex
    let T' := ShortComplex.mk (Limits.Sigma.map (fun t => L.map (f t)))
      (Limits.Sigma.map (fun t => L.map (p t))) hu
    let e := mapFiniteCoproductIso L (Fin n)
    let iso : T' ≅ U := ShortComplex.isoMk (e.app X) (e.app Y) (e.app Q)
      (e.hom.naturality f).symm (e.hom.naturality q).symm
    exact ShortComplex.shortExact_of_iso iso hU
  · intro X Y f hf
    letI : IsIso f := (isIso_pi_iff f).mpr (fun t => by
      have hh : W.weakEquivalences (f t) := hf t
      rw [hW.2] at hh
      exact hh)
    exact W.isomorphisms_le_weakEquivalences _ (MorphismProperty.isomorphisms.infer_property _)
  · intro _ _ _ _ _ _ _ _ _ hs
    let T := (CategoryTheory.piEquivalenceFunctorDiscrete (Fin n) C).functor ⋙
      (colim : (Discrete (Fin n) ⥤ C) ⥤ C)
    exact T.map_isPushout hs

omit M in
private theorem diskDegree_lower (t : Fin (b - a).toNat) : a < cycleDegree a b t :=
  ((cycleDegree_range a b _).mp ⟨t, rfl⟩).1

omit M in
private theorem diskDegree_upper (t : Fin (b - a).toNat) : cycleDegree a b t ≤ b :=
  ((cycleDegree_range a b _).mp ⟨t, rfl⟩).2

private def diskFamily (a b : ℤ) : (Fin (b - a).toNat → L) ⥤
    (Fin (b - a).toNat → IntervalAcyclic J a b) :=
  Functor.pi (fun t => identityDiskInterval (i := J) (cycleDegree a b t)
    (diskDegree_lower t) (diskDegree_upper t))

/-- Direct sum of the two-term identity complexes indexed by the cycle degrees. -/
def intervalDiskSum (h : Embedding D' J) (a b : ℤ) :
    (Fin (b - a).toNat → L) ⥤ IntervalAcyclic J a b := by
  letI := h.full
  letI := h.faithful
  letI := hasFiniteBiproducts (window := some (a, b)) (acyclic := true) h
  exact diskFamily (J := J) a b ⋙ Sigma.functor (Fin (b - a).toNat)

omit M in
private theorem intervalDiskSum_isDiskSum (h : Embedding D' J) :
    IsDiskSum (intervalDiskSum h a b) := by
  letI := h.full
  letI := h.faithful
  letI := hasFiniteBiproducts (window := some (a, b)) (acyclic := true) h
  let I := Fin (b - a).toNat
  let G := (objects J (some (a, b)) true).ι
  let F := diskFamily (J := J) a b
  refine ⟨fun t => ?_, ?_⟩
  · exact Functor.whiskerRight (Functor.whiskerLeft F (Sigma.functorι t)) G
  · intro X
    refine ⟨?_⟩
    let A := F.obj X
    let c := Cofan.mk (∐ A) (Sigma.ι A)
    have hc : IsColimit c := coproductIsCoproduct A
    exact (Cofan.isColimitMapCoconeEquiv G A c) (isColimitOfPreserves G hc)

private theorem intervalDiskSum_exact (h : Embedding D' J)
    (V : WaldhausenStructure L)
    (hV : V.cofibrations = fun _ _ f => ExactStructureData.IsFirstLeg D'.IsConflation f)
    (hv : V.weakEquivalences = MorphismProperty.isomorphisms L)
    (W : WaldhausenStructure (IntervalAcyclic J a b)) (hW : IsIntervalStructure D' W) :
    WExact (familyStructure V (b - a).toNat) W (intervalDiskSum h a b) := by
  letI := h.full
  letI := h.faithful
  letI := hasFiniteBiproducts (window := some (a, b)) (acyclic := true) h
  have hD : WExact (familyStructure V (b - a).toNat) (familyStructure W (b - a).toNat)
      (diskFamily (J := J) a b) :=
    exact_pi' _ _ _ (fun t => SConstructionSpec.exactComposite (familyProjection_exact V t)
      (diskInterval_exact (cycleDegree a b t) (diskDegree_lower t) (diskDegree_upper t)
        V hV hv W hW))
  exact SConstructionSpec.exactComposite hD (finiteSumInterval_exact h W hW _)



omit M in
private theorem cyclesOfOtherDisk_zero (h : Embedding D' J) (Z : CycleFunctors J a b)
    {j k : ℤ} (hjk : j ≠ k) (ha : a < k) (hb : k ≤ b) (X : L) :
    IsZero ((Z.cycle j).obj ((identityDiskInterval (i := J) k ha hb).obj X)) := by
  letI := h.full
  letI := h.faithful
  let K := (ambient J).obj ((identityDisk L k).obj X)
  have hz : IsZero (K.cycles j) := by
    by_cases he : j = k - 1
    · subst j
      letI : IsIso (K.d (k - 1) k) := by
        change IsIso (J.map (((identityDisk L k).obj X).d (k - 1) k))
        rw [show ((identityDisk L k).obj X).d (k - 1) k =
          (diskIsoLower k X).hom ≫ 𝟙 X ≫ (diskIsoUpper k X).inv from double_d _ _ (by omega)]
        infer_instance
      apply IsZero.of_mono_eq_zero (K.iCycles (k - 1))
      exact (cancel_mono (K.d (k - 1) k)).mp (by rw [iCycles_d, zero_comp])
    · exact ambientCycles_zero_of_term_zero K j (J.map_isZero (disk_zero k X he hjk))
  exact IsZero.of_full_of_faithful_of_isZero J _
    (hz.of_iso ((Z.ambientIso j).app _))

omit M in
private def cyclesOfDiskIso (h : Embedding D' J) (Z : CycleFunctors J a b)
    (j : ℤ) (ha : a < j) (hb : j ≤ b) :
    identityDiskInterval (i := J) j ha hb ⋙ Z.cycle j ≅ 𝟭 L := by
  letI := h.full
  letI := h.faithful
  let B := identityDiskInterval (i := J) j ha hb
  let G := inclusion J (some (a, b)) true
  let K (X : L) := (G.obj (B.obj X))
  let e (X : L) : (K X).cycles j ≅ J.obj X :=
    (K X).iCyclesIso j (j + 1) (next_eq_add_one j)
      ((J.map_isZero (disk_zero j X (by omega : j + 1 ≠ j - 1) (by omega))).eq_of_tgt _ _) ≪≫
        J.mapIso (diskIsoUpper j X)
  let iso : B ⋙ (G ⋙ cyclesFunctor A (ComplexShape.up ℤ) j) ≅ (𝟭 L) ⋙ J :=
    NatIso.ofComponents e (by
      intro X Y f
      change cyclesMap (G.map (B.map f)) j ≫
          ((K Y).iCycles j ≫ J.map (diskIsoUpper j Y).hom) =
        ((K X).iCycles j ≫ J.map (diskIsoUpper j X).hom) ≫ J.map f
      rw [← assoc, cyclesMap_i, assoc, assoc]
      congr 1
      change J.map (((identityDisk L j).map f).f j) ≫ J.map (diskIsoUpper j Y).hom =
        J.map (diskIsoUpper j X).hom ≫ J.map f
      rw [← J.map_comp, ← J.map_comp, identityDisk_map_upper]
      simp)
  exact ((Functor.FullyFaithful.ofFullyFaithful (F := J)).whiskeringRight L).preimageIso
    (Functor.associator B (Z.cycle j) J ≪≫ Functor.isoWhiskerLeft B (Z.ambientIso j) ≪≫ iso)

omit M in
private theorem isIso_coproduct_inclusion_of_others_zero {B : Type*} [Category* B]
    [HasZeroMorphisms B] {I : Type*} (X : I → B) (c : Cofan X) (hc : IsColimit c)
    (t : I) (h : ∀ s, s ≠ t → IsZero (X s)) : IsIso (c.inj t) := by
  classical
  let f (s : I) : X s ⟶ X t := if h : s = t then eqToHom (congrArg X h) else 0
  let p := Cofan.IsColimit.desc hc f
  have hp : c.inj t ≫ p = 𝟙 _ := by
    rw [Cofan.IsColimit.fac]
    simp [f]
  refine ⟨⟨p, hp, ?_⟩⟩
  refine Cofan.IsColimit.hom_ext hc _ _ (fun s => ?_)
  by_cases hs : s = t
  · subst s
    rw [← assoc, hp, id_comp, comp_id]
  · exact (h s hs).eq_of_src _ _

omit M in
private def diskSumCycleFamilyIso (h : Embedding D' J) (Z : CycleFunctors J a b) :
    intervalDiskSum h a b ⋙ cycleFamily Z ≅ 𝟭 (Fin (b - a).toNat → L) := by
  letI := h.full
  letI := h.faithful
  letI := hasFiniteBiproducts (window := some (a, b)) (acyclic := true) h
  let I := Fin (b - a).toNat
  let C := IntervalAcyclic J a b
  let B := diskFamily (J := J) a b
  let S := intervalDiskSum h a b
  apply NatIso.pi'
  intro t
  let j := cycleDegree a b t
  let F := Z.cycle j
  letI : F.Additive := Classical.choose ((liftIntervalCycles_exact h Z).1 j)
  let incl : (B ⋙ CategoryTheory.Pi.eval (fun _ : I => C) t) ⋙ F ⟶ S ⋙ F :=
    Functor.whiskerRight (Functor.whiskerLeft B (Sigma.functorι t)) F
  have hi (X : I → L) : IsIso (incl.app X) := by
    let c := Cofan.mk (∐ B.obj X) (Sigma.ι (B.obj X))
    let C' := Cofan.mk (F.obj c.pt) (fun k => F.map (c.inj k))
    have hC' := (Cofan.isColimitMapCoconeEquiv F (B.obj X) c)
      (isColimitOfPreserves F (coproductIsCoproduct (B.obj X)))
    apply isIso_coproduct_inclusion_of_others_zero _ C' hC' t
    intro k hk
    have hne : j ≠ cycleDegree a b k := by
      intro he
      apply hk
      apply Fin.ext
      dsimp [j, cycleDegree] at he
      omega
    exact cyclesOfOtherDisk_zero h Z hne (diskDegree_lower k) (diskDegree_upper k) (X k)
  let e := NatIso.ofComponents (fun X => asIso (incl.app X))
    (fun f => incl.naturality f)
  exact e.symm ≪≫
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (CategoryTheory.Pi.eval (fun _ : I => L) t)
        (cyclesOfDiskIso h Z j (diskDegree_lower t) (diskDegree_upper t)) ≪≫
      (CategoryTheory.Pi.eval (fun _ : I => L) t).rightUnitor)

private theorem diskSum_cycle_stable (h : Embedding D' J)
    (V : WaldhausenStructure L)
    (hV : V.cofibrations = fun _ _ f => ExactStructureData.IsFirstLeg D'.IsConflation f)
    (hv : V.weakEquivalences = MorphismProperty.isomorphisms L)
    (W : WaldhausenStructure (IntervalAcyclic J a b)) (hW : IsIntervalStructure D' W)
    (Z : CycleFunctors J a b) (K : WaldhausenSpectrumStructure.{u})
    (laws : StableSpectrumLaws K) :
    let C := WaldhausenCat.of W
    let P := family (WaldhausenCat.of V) (b - a).toNat
    stableMap K (C := P) (D := C) (intervalDiskSum h a b) (intervalDiskSum_exact h V hV hv W hW) ≫
      stableMap K (C := C) (D := P) (cycleFamily Z) (exactCycleFamily h Z V hV W hW) = 𝟙 _ := by
  dsimp only
  obtain ⟨hid, hcomp, hiso, _⟩ := laws
  rw [← hcomp, ← hid]
  exact hiso _ _ _ _ (diskSumCycleFamilyIso h Z)

end DiskSums



section SpectrumProducts

open TopologyModelSpec
open scoped unitInterval

private theorem piComponents_bijective {Idx : Type} (X : Idx → TopCat.{u}) :
    Function.Bijective (fun (x : PiZero (∀ j, X j)) (j : Idx) => piZeroMap (ContinuousMap.eval j) x) := by
  classical
  constructor
  · intro x y h
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective x
    obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective y
    have hp (j : Idx) : Joined (x j) (y j) := Quotient.exact (congrFun h j)
    exact ZerothHomotopy.sound (Path.pi (fun j => (hp j).some))
  · intro q
    choose x hx using fun j => ZerothHomotopy.mk_surjective (q j)
    exact ⟨ZerothHomotopy.mk x, funext hx⟩

private def piPointedProjection {Idx : Type} {X : Idx → TopCat.{u}} (x : ∀ j, X j) (j : Idx) :
    BasedMap x (x j) := ⟨ContinuousMap.eval j, rfl⟩

private theorem piHigher_bijective {Idx : Type} (X : Idx → TopCat.{u}) (n : ℕ) (x : ∀ j, X j) :
    Function.Bijective (fun (q : PiSucc n x) j => piSuccMap n (piPointedProjection x j) q) := by
  classical
  let π := piPointedProjection x
  constructor
  · intro a b h
    revert h
    refine Quotient.inductionOn₂ a b (fun p q h => ?_)
    have H (j : Idx) :
        GenLoop.Homotopic (P202Specs.Topology.cubeMap (π j) p)
          (P202Specs.Topology.cubeMap (π j) q) := Quotient.exact (congrFun h j)
    apply Quotient.sound
    exact ⟨{
      toHomotopy := {
        toContinuousMap := ContinuousMap.pi fun j => (H j).some.toContinuousMap
        map_zero_left := fun z => funext fun j => (H j).some.apply_zero z
        map_one_left := fun z => funext fun j => (H j).some.apply_one z }
      prop' := fun t z hz => funext fun j => (H j).some.eq_fst t hz }⟩
  · intro q
    have hex (j : Idx) : ∃ p : P202Specs.Topology.CubeMap (n + 1) (x j), Quotient.mk _ p = q j :=
      Quotient.exists_rep (q j)
    choose p hp using hex
    let a : P202Specs.Topology.CubeMap (n + 1) x :=
      ⟨ContinuousMap.pi fun j => (p j).val, fun y hy => funext fun j => GenLoop.boundary (p j) y hy⟩
    refine ⟨Quotient.mk _ a, funext fun j => ?_⟩
    change Quotient.mk _ (P202Specs.Topology.cubeMap (π j) a) = q j
    have e : P202Specs.Topology.cubeMap (π j) a = p j := by
      apply GenLoop.ext
      intro z
      rfl
    rw [e, hp]

private theorem weakEquivalence_piMap {Idx : Type} {X Y : Idx → TopCat.{u}} (f : ∀ j, C(X j, Y j))
    (hf : ∀ j, IsWeakEquivalence (f j)) : IsWeakEquivalence (ContinuousMap.piMap f) := by
  let F := ContinuousMap.piMap f
  constructor
  · apply (Function.Bijective.of_comp_iff' (piComponents_bijective Y) _).mp
    have h : (fun (q : PiZero (∀ j, Y j)) j => piZeroMap (ContinuousMap.eval j) q) ∘ piZeroMap F =
        (Pi.map (fun j => piZeroMap (f j))) ∘
          (fun (q : PiZero (∀ j, X j)) j => piZeroMap (ContinuousMap.eval j) q) := by
      funext q
      exact Quotient.inductionOn q (fun x => rfl)
    rw [h]
    exact (Function.Bijective.piMap (fun j => (hf j).1)).comp (piComponents_bijective X)
  · intro n x
    apply (Function.Bijective.of_comp_iff' (piHigher_bijective Y n (F x)) _).mp
    let G := piSuccMap n (⟨F, rfl⟩ : BasedMap x (F x))
    let g (j : Idx) := piSuccMap n (⟨f j, rfl⟩ : BasedMap (x j) ((F x) j))
    have h : (fun (q : PiSucc n (F x)) j => piSuccMap n (piPointedProjection (F x) j) q) ∘ G =
        (Pi.map (fun j => ⇑(g j))) ∘ (fun (q : PiSucc n x) j => piSuccMap n (piPointedProjection x j) q) := by
      funext q
      exact Quotient.inductionOn q (fun x => rfl)
    change Function.Bijective ((fun (q : PiSucc n (F x)) j =>
      piSuccMap n (piPointedProjection (F x) j) q) ∘ G)
    rw [h]
    exact (Function.Bijective.piMap (fun j => (hf j).2 n (x j))).comp (piHigher_bijective X n x)

private def kificationForget (X : TopCat.{u}) : C(kification X, X) := by
  haveI := KTheoryFoundations.Topology.compactlyGeneratedKification X
  exact ⟨id, (KTheoryFoundations.Topology.kificationContinuity (kification X) X id).mp continuous_id⟩

open private KTheoryFoundations.Topology.continuous_toKificationOfCompact from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Models

private theorem continuous_intoKification_of_compact
    (X : TopCat.{u}) {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T]
    {f : T → X} (hf : Continuous f) :
    Continuous (Y := kification X) f := by
  let e : ULift.{u} T ≃ₜ T := Homeomorph.ulift
  have hcompact : CompactSpace (ULift.{u} T) := inferInstance
  haveI : T2Space (ULift.{u} T) := e.isEmbedding.t2Space
  have hc : Continuous (Y := kification X) (f ∘ e) :=
    KTheoryFoundations.Topology.continuous_toKificationOfCompact X (CompHaus.of (ULift.{u} T))
      ⟨f ∘ e, hf.comp e.continuous⟩
  exact hc.comp e.symm.continuous

private theorem weakEquivalence_kificationForget (X : TopCat.{u}) :
    IsWeakEquivalence (kificationForget X) := by
  let F := kificationForget X
  constructor
  · constructor
    · intro a b h
      obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective a
      obtain ⟨b, rfl⟩ := ZerothHomotopy.mk_surjective b
      have hp : Joined (F a) (F b) := Quotient.exact h
      let p := hp.some
      let q : Path a b :=
        ⟨⟨p, continuous_intoKification_of_compact X p.continuous⟩,
          p.source, p.target⟩
      exact ZerothHomotopy.sound q
    · intro a
      obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective a
      exact ⟨ZerothHomotopy.mk (show kification X from x), rfl⟩
  · intro n x
    let U := P202Specs.Topology.UnitCube (n + 1)
    let G := piSuccMap n (⟨F, rfl⟩ : BasedMap x (F x))
    constructor
    · intro a b h
      revert h
      refine Quotient.inductionOn₂ a b (fun p q h => ?_)
      have h' : GenLoop.Homotopic (P202Specs.Topology.cubeMap (⟨F, rfl⟩ : BasedMap x (F x)) p)
          (P202Specs.Topology.cubeMap (⟨F, rfl⟩ : BasedMap x (F x)) q) := Quotient.exact h
      let H := h'.some
      apply Quotient.sound
      exact ⟨{
        toHomotopy := {
          toContinuousMap := ⟨H, continuous_intoKification_of_compact X H.continuous⟩
          map_zero_left := H.apply_zero
          map_one_left := H.apply_one }
        prop' := H.prop' }⟩
    · intro q
      refine Quotient.inductionOn q (fun p => ?_)
      let a : P202Specs.Topology.CubeMap (n + 1) x :=
        ⟨⟨p, continuous_intoKification_of_compact X p.val.continuous⟩,
          fun t ht => GenLoop.boundary p t ht⟩
      refine ⟨Quotient.mk _ a, ?_⟩
      change Quotient.mk _ (P202Specs.Topology.cubeMap (⟨F, rfl⟩ : BasedMap x (F x)) a) = Quotient.mk _ p
      rfl



open private weakTop_comp weakTop_iso from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization

private def loopPiHomeo {Idx : Type} {X : Idx → TopCat.{u}} (x : ∀ j, X j) :
    (∀ j, Loops (x j)) ≃ₜ Loops x where
  toFun := Path.pi
  invFun p j := p.map (continuous_apply j)
  left_inv p := funext (fun j => Path.ext (funext fun _ => rfl))
  right_inv p := Path.ext (funext fun _ => funext fun _ => rfl)
  continuous_toFun := by
    apply Path.continuous_uncurry_iff.mp
    apply continuous_pi
    intro j
    change Continuous ↿(fun p : (∀ k, Loops (x k)) => p j)
    exact Path.continuous_uncurry_iff.mpr (continuous_apply j)
  continuous_invFun := by
    apply continuous_pi
    intro j
    apply Path.continuous_uncurry_iff.mp
    exact (continuous_apply j).comp (Path.continuous_uncurry_iff.mpr continuous_id)

private theorem weakEquivalence_homeomorph {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : IsWeakEquivalence (e : C(X, Y)) :=
  weakTop_iso (TopCat.isoOfHomeo (X := TopCat.of X) (Y := TopCat.of Y) e)

private abbrev omegaPi {Idx : Type} (X : Idx → OmegaSpectrum.{u}) : OmegaSpectrum.{u} where
  space r := TopCat.of (∀ j, (X j).space r)
  point r j := (X j).point r
  adjoint r :=
    ⟨(loopPiHomeo (fun j => (X j).point (r + 1)) : C(_, _)).comp
       (ContinuousMap.piMap (fun j => ((X j).adjoint r).map)),
     by
       apply Path.ext
       funext t j
       exact congrArg (fun p : Loops ((X j).point (r + 1)) => p t) ((X j).adjoint r).point⟩
  adjointWeak r := by
    let x := fun j => (X j).point (r + 1)
    let e := loopPiHomeo x
    let g : C((∀ j, Loops (x j)), Loops x) := ⟨e, e.continuous⟩
    let f := ContinuousMap.piMap (fun j => ((X j).adjoint r).map)
    change IsWeakEquivalence (g.comp f)
    have hf : IsWeakEquivalence f := weakEquivalence_piMap
      (X := fun j => (X j).space r) (Y := fun j => TopCat.of (Loops (x j)))
      (fun j => ((X j).adjoint r).map) (fun j => (X j).adjointWeak r)
    exact weakTop_comp (f := TopCat.ofHom f) (g := TopCat.ofHom g) hf (weakEquivalence_homeomorph e)

private def omegaPiProjection {Idx : Type} (X : Idx → OmegaSpectrum.{u}) (j : Idx) :
    omegaPi X ⟶ X j :=
  ⟨fun r => piPointedProjection (fun k => (X k).point r) j,
    fun _ _ => Path.ext (funext fun _ => rfl)⟩

private def omegaPiLift {Idx : Type} {X : Idx → OmegaSpectrum.{u}} {Y : OmegaSpectrum.{u}}
    (f : ∀ j, Y ⟶ X j) : Y ⟶ omegaPi X where
  level r := ⟨ContinuousMap.pi (fun j => ((f j).level r).map),
    funext (fun j => ((f j).level r).point)⟩
  commutes r y := by
    apply Path.ext
    funext t j
    exact congrArg (fun p : Loops ((X j).point (r + 1)) => p t) ((f j).commutes r y)

private def omegaPiIsLimit {Idx : Type} (X : Idx → OmegaSpectrum.{u}) :
    IsLimit (Fan.mk (omegaPi X) (omegaPiProjection X)) :=
  Fan.IsLimit.mk _ (fun s => omegaPiLift s.proj)
    (fun _ _ => OmegaSpectrum.Hom.ext_level (fun _ => ContinuousMap.ext (fun _ => rfl)))
    (fun s m hm => OmegaSpectrum.Hom.ext_level (fun r => by
      apply ContinuousMap.ext
      intro x
      funext j
      exact congrArg (fun f : s.pt ⟶ X j => (f.level r).map x) (hm j)))

private def omegaLevel (r : ℕ) : OmegaSpectrum.{u} ⥤ TopCat.{u} where
  obj X := X.space r
  map f := TopCat.ofHom (f.level r).map
  map_id _ := rfl
  map_comp _ _ := rfl

private instance : HasFiniteProducts OmegaSpectrum.{u} :=
  ⟨fun n => (hasProducts_of_limit_fans
    (fun X => Fan.mk (omegaPi X) (omegaPiProjection X)) omegaPiIsLimit) (Fin n)⟩

private instance : spectrumWeakEquivalences.{u}.IsMultiplicative where
  id_mem X r := weakTop_iso (Iso.refl (X.space r))
  comp_mem f g hf hg r := weakTop_comp (f := (omegaLevel r).map f) (g := (omegaLevel r).map g)
    (hf r) (hg r)

private instance : spectrumWeakEquivalences.{u}.RespectsIso :=
  MorphismProperty.respectsIso_of_isStableUnderComposition (fun _ _ f (hf : IsIso f) r => by
    exact weakTop_iso ((omegaLevel r).mapIso (asIso f)))

private theorem omegaPiLift_weakEquivalence {Idx : Type} {X Y : Idx → OmegaSpectrum.{u}}
    (f : ∀ j, X j ⟶ Y j) (hf : ∀ j, spectrumWeakEquivalences (f j)) :
    spectrumWeakEquivalences (omegaPiLift (fun j => omegaPiProjection X j ≫ f j)) :=
  fun r => weakEquivalence_piMap (fun j => ((f j).level r).map) (fun j => hf j r)

private instance : spectrumWeakEquivalences.{u}.IsStableUnderFiniteProducts where
  isStableUnderProductsOfShape Idx := by
    refine MorphismProperty.IsStableUnderProductsOfShape.mk _ Idx (fun X Y _ _ f hf => ?_)
    let eX := (omegaPiIsLimit X).conePointUniqueUpToIso (productIsProduct X)
    let eY := (omegaPiIsLimit Y).conePointUniqueUpToIso (productIsProduct Y)
    have h : eX.hom ≫ Limits.Pi.map f =
        omegaPiLift (fun j => omegaPiProjection X j ≫ f j) ≫ eY.hom := by
      apply Limits.Pi.hom_ext
      intro j
      simp only [assoc, Limits.Pi.map_π]
      have ex : eX.hom ≫ Limits.Pi.π X j = omegaPiProjection X j :=
        IsLimit.conePointUniqueUpToIso_hom_comp (omegaPiIsLimit X) (productIsProduct X) ⟨j⟩
      have ey : eY.hom ≫ Limits.Pi.π Y j = omegaPiProjection Y j :=
        IsLimit.conePointUniqueUpToIso_hom_comp (omegaPiIsLimit Y) (productIsProduct Y) ⟨j⟩
      rw [reassoc_of% ex, ey]
      apply OmegaSpectrum.Hom.ext_level
      intro r
      rfl
    exact (spectrumWeakEquivalences.arrow_mk_iso_iff
      (Arrow.isoMk eX eY h)).mp (omegaPiLift_weakEquivalence f hf)



open Waldhausen
open private family_pushout family_pushout_app from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.RelativeCofibrations
open private Waldhausen.assembleFamilyFlag Waldhausen.simplicialPower Waldhausen.simplicialPowerπ
  Waldhausen.realizationPower from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.FlagAdditivity

variable [M : RelativeSModels.{u}]

private def familyProjectionStrict (C : WaldhausenCat.{u}) {n : ℕ} (t : Fin n) :
    family C n ⟶ C :=
  ⟨CategoryTheory.Pi.eval _ t, familyProjection_exact C.waldhausen t, rfl⟩

private def sLevelFamilyForward (C : WaldhausenCat.{u}) (n m : ℕ) :
    (sLevel m).obj (family C n) ⟶ family ((sLevel m).obj C) n :=
  ⟨Functor.pi' (fun t => ((sLevel m).map (familyProjectionStrict C t)).functor),
    exact_pi' _ _ _ (fun t => ((sLevel m).map (familyProjectionStrict C t)).exactness), rfl⟩

private def sLevelFamilyAssemble (C : WaldhausenCat.{u}) (n m : ℕ) :
    (Fin n → S C.waldhausen m) ⥤ S (family C n).waldhausen m where
  obj X := Waldhausen.assembleFamilyFlag C.waldhausen _ ⟨rfl, fun _ _ _ => Iff.rfl,
    fun _ _ _ => Iff.rfl⟩ X
  map f := ⟨{
    app := fun p t => (f t).hom.app p
    naturality := fun _ _ g => funext fun t => (f t).hom.naturality g }⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private def sLevelFamilyInverse (C : WaldhausenCat.{u}) (n m : ℕ) :
    family ((sLevel m).obj C) n ⟶ (sLevel m).obj (family C n) := by
  let F := sLevelFamilyAssemble C n m
  refine ⟨F, ⟨((sLevel m).obj (family C n)).waldhausen.zeroIsZero, ?_, ?_, ?_⟩, rfl⟩
  · intro X Y f hf
    refine ⟨fun p t => (hf t).1 p, fun p q hpq => ?_⟩
    choose Q x y hpush hcof using fun t => (hf t).2 p q hpq
    let hp := family_pushout hpush
    let sq := RelativeCofibrationSpec.horizontalSquare (F.map f) (Fin.zero_le p) hpq.le
    refine ⟨Q, x, y, hp, fun t => ?_⟩
    have ht : (hp.desc ((F.map f).hom.app (row q)) ((F.obj Y).obj.map _) sq.w) t =
        (hpush t).desc ((f t).hom.app (row q)) ((Y t).obj.map _)
          (RelativeCofibrationSpec.horizontalSquare (f t) (Fin.zero_le p) hpq.le).w := by
      apply (hpush t).hom_ext
      · rw [(hpush t).inl_desc]
        exact congrFun (hp.inl_desc _ _ _) t
      · rw [(hpush t).inr_desc]
        exact congrFun (hp.inr_desc _ _ _) t
    exact (congrArg (fun f => C.waldhausen.cofibrations f) ht).mpr (hcof t)
  · intro _ _ f hf p t
    exact hf t p
  · intro X Y Z P f g j k hf hp
    apply IsPushout.of_map_of_faithful (ObjectProperty.ι (IsSObject (family C n).waldhausen))
    apply IsPushout.of_forall_isPushout_app
    intro p
    exact family_pushout (fun t => M.pushoutIsPointwise C.waldhausen m (hf t)
      (family_pushout_app hf hp t) p)

private def sLevelFamilyIso (C : WaldhausenCat.{u}) (n m : ℕ) :
    (sLevel m).obj (family C n) ≅ family ((sLevel m).obj C) n where
  hom := sLevelFamilyForward C n m
  inv := sLevelFamilyInverse C n m
  hom_inv_id := StrictExact.ext_functor rfl
  inv_hom_id := StrictExact.ext_functor rfl

private def assembleWeakFamilyChain (C : WaldhausenCat.{u}) (n m : ℕ)
    (X : Fin n → ComposableArrows (weakCategory C) m) :
    ComposableArrows (weakCategory (family C n)) m where
  obj p := ⟨fun t => ((X t).obj p).obj⟩
  map f := ⟨fun t => ((X t).map f).hom, fun t => ((X t).map f).property⟩
  map_id p := WideSubcategory.hom_ext _ (funext fun t =>
    congrArg (fun f => f.hom) ((X t).map_id p))
  map_comp f g := WideSubcategory.hom_ext _ (funext fun t =>
    congrArg (fun f => f.hom) ((X t).map_comp f g))

private theorem iteratedNerveProduct_bijective (r : ℕ) (C : WaldhausenCat.{u}) (n : ℕ)
    (k : SimplexCategoryᵒᵖ) :
    Function.Bijective (fun x : ((iteratedNerve r).obj (family C n)).obj k =>
      fun t : Fin n => ((iteratedNerve r).map (familyProjectionStrict C t)).app k x) := by
  induction r generalizing C with
  | zero =>
    let e : ((iteratedNerve 0).obj (family C n)).obj k ≃
        (Fin n → ((iteratedNerve 0).obj C).obj k) :=
      { toFun := fun x t => ((iteratedNerve 0).map (familyProjectionStrict C t)).app k x
        invFun := assembleWeakFamilyChain C n k.unop.len
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.bijective
  | succ r ih =>
    let D := (sLevel k.unop.len).obj C
    let e := sLevelFamilyIso C n k.unop.len
    let e' := ((CategoryTheory.evaluation _ _).obj k).mapIso ((iteratedNerve r).mapIso e)
    have hcomp (t : Fin n) : e.hom ≫ familyProjectionStrict D t =
        (sLevel k.unop.len).map (familyProjectionStrict C t) :=
      StrictExact.ext_functor rfl
    change Function.Bijective (fun x : ((iteratedNerve r).obj
        ((sLevel k.unop.len).obj (family C n))).obj k => fun t : Fin n =>
      ((iteratedNerve r).map ((sLevel k.unop.len).map (familyProjectionStrict C t))).app k x)
    have hcompare : (fun x : ((iteratedNerve r).obj
        ((sLevel k.unop.len).obj (family C n))).obj k => fun t : Fin n =>
          ((iteratedNerve r).map ((sLevel k.unop.len).map (familyProjectionStrict C t))).app k x) =
        (fun x t => ((iteratedNerve r).map (familyProjectionStrict D t)).app k x) ∘
          ((equivEquivIso.symm e') : _ ≃ _) := by
      funext x t
      rw [← hcomp, Functor.map_comp]
      rfl
    rw [hcompare]
    exact (ih D).comp (equivEquivIso.symm e').bijective

private def iteratedNerveProductIso (r : ℕ) (C : WaldhausenCat.{u}) (n : ℕ) :
    (iteratedNerve r).obj (family C n) ≅ Waldhausen.simplicialPower ((iteratedNerve r).obj C) n :=
  NatIso.ofComponents (fun k => equivEquivIso.toFun (Equiv.ofBijective _
    (iteratedNerveProduct_bijective r C n k))) (by
    intro j k f
    apply ConcreteCategory.hom_ext
    intro x
    funext t
    exact ConcreteCategory.congr_hom
      (((iteratedNerve r).map (familyProjectionStrict C t)).naturality f) x)



private theorem waldhausenSpectrumMap_comp (K : WaldhausenSpectrumStructure.{u})
    {C D R : WaldhausenCat.{u}} (f : C ⟶ D) (g : D ⟶ R) :
    waldhausenSpectrumMap K (f ≫ g) = waldhausenSpectrumMap K f ≫ waldhausenSpectrumMap K g := by
  apply OmegaSpectrum.Hom.ext_level
  intro r
  cases r with
  | zero =>
    apply ContinuousMap.ext
    intro x
    exact KMapStrict_comp f.exactness g.exactness f.zero g.zero x
  | succ r =>
    change (((iteratedRealization (r + 1)).map (f ≫ g)).hom) =
      (((iteratedRealization (r + 1)).map g).hom).comp (((iteratedRealization (r + 1)).map f).hom)
    rw [Functor.map_comp]
    rfl

private theorem stableMap_strict (K : WaldhausenSpectrumStructure.{u}) (laws : StableSpectrumLaws K)
    {C D : WaldhausenCat.{u}} (f : C ⟶ D) :
    stableMap K f.functor f.exactness = spectrumWeakEquivalences.Q.map (waldhausenSpectrumMap K f) := by
  have hId := laws.1 D
  let h := exactIdentity D.waldhausen
  have eq : normalizedExact f.functor f.exactness =
      f ≫ normalizedExact (𝟭 D.carrier) h := StrictExact.ext_functor rfl
  unfold stableMap
  rw [eq, waldhausenSpectrumMap_comp, Functor.map_comp]
  change _ ≫ stableMap K (𝟭 D.carrier) h = _
  rw [hId, comp_id]

private theorem familySpectrumComparison_weak
    (K : WaldhausenSpectrumStructure.{u}) (hs : SpectrumAdditivity.{u})
    (C : WaldhausenCat.{u}) (n : ℕ) :
    spectrumWeakEquivalences (omegaPiLift (fun t : Fin n =>
      waldhausenSpectrumMap K (familyProjectionStrict C t))) := by
  intro r
  cases r with
  | zero =>
    let X := TopCat.of (SConstructionSpec.KSpace (family C n).waldhausen)
    let Y := TopCat.of (Fin n → SConstructionSpec.KSpace C.waldhausen)
    obtain ⟨hp, hz, e, he⟩ := hs.2.2.1 C.waldhausen n (family C n).waldhausen
      ⟨rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
    let g : C(X, Y) := ContinuousMap.pi (fun t : Fin n => (spectrumMap (familyProjectionStrict C t) 0).map)
    have heq : g.comp (kificationForget X) =
        (kificationForget Y).comp (e : C(kification X, kification Y)) := by
      apply ContinuousMap.ext
      intro x
      funext t
      exact (he x t).symm
    have hw : IsWeakEquivalence ((kificationForget Y).comp (e : C(kification X, kification Y))) :=
      weakTop_comp (f := TopCat.ofHom (e : C(kification X, kification Y)))
        (g := TopCat.ofHom (kificationForget Y))
        (weakEquivalence_homeomorph e) (weakEquivalence_kificationForget Y)
    change IsWeakEquivalence g
    apply (KTheoryFoundations.Topology.whiteheadCompatibility _).mpr
    let u := kificationForget X
    have hu := (KTheoryFoundations.Topology.whiteheadCompatibility _).mp
      (weakEquivalence_kificationForget X)
    have hgu := (KTheoryFoundations.Topology.whiteheadCompatibility _).mp
      (show IsWeakEquivalence (g.comp u) from heq.symm ▸ hw)
    refine ⟨(hu.1.of_comp_iff _).mp (by simpa only [P202.Topology.componentMap_comp] using hgu.1), ?_⟩
    intro k x
    let x' : kification X := x
    let u₀ : BasedMap x' x := ⟨u, rfl⟩
    let g₀ : BasedMap x (g x) := ⟨g, rfl⟩
    have hh := hgu.2 k x'
    change Function.Bijective (P202Specs.Topology.higherInduced k (g₀.comp u₀)) at hh
    change Function.Bijective (P202Specs.Topology.higherInduced k g₀)
    have hu₀ : Function.Bijective (P202Specs.Topology.higherInduced k u₀) := hu.2 k x'
    exact (hu₀.of_comp_iff _).mp
      (by simpa only [P202.Topology.higherInduced_comp, MonoidHom.coe_comp] using hh)
  | succ r =>
    let X := (iteratedNerve (r + 1)).obj C
    let e := iteratedNerveProductIso (r + 1) C n
    let eR := TopCat.homeoOfIso (realization.mapIso e)
    obtain ⟨eP, hP⟩ := Waldhausen.realizationPower X n
    let Y := TopCat.of (Fin n → realization.obj X)
    let h := eR.trans eP
    let F : C((iteratedRealization (r + 1)).obj (family C n), Y) :=
      ContinuousMap.pi (fun t : Fin n => (spectrumMap (familyProjectionStrict C t) (r + 1)).map)
    have hp (t : Fin n) : e.hom ≫ Waldhausen.simplicialPowerπ X t =
        (iteratedNerve (r + 1)).map (familyProjectionStrict C t) := by
      apply NatTrans.ext
      funext k
      apply ConcreteCategory.hom_ext
      intro x
      rfl
    let H : C((iteratedRealization (r + 1)).obj (family C n), kification Y) := ⟨h, h.continuous⟩
    have hF : F = (kificationForget Y).comp H := by
      apply ContinuousMap.ext
      intro x
      funext t
      have hval := hP (eR x) t
      change realization.map ((iteratedNerve (r + 1)).map (familyProjectionStrict C t)) x =
        eP (eR x) t
      rw [hval, ← hp, Functor.map_comp]
      rfl
    change IsWeakEquivalence F
    rw [hF]
    exact weakTop_comp (f := TopCat.ofHom H)
      (g := TopCat.ofHom (kificationForget Y))
      (weakEquivalence_homeomorph h) (weakEquivalence_kificationForget Y)

private theorem familySpectrumIsProduct (K : WaldhausenSpectrumStructure.{u})
    (hs : SpectrumAdditivity.{u}) (laws : StableSpectrumLaws K)
    (C : WaldhausenCat.{u}) (n : ℕ) :
    Nonempty (IsLimit (Fan.mk
      (spectrumWeakEquivalences.Q.obj (waldhausenSpectrum K (family C n)))
      (fun t : Fin n => stableMap K (C := family C n) (D := C)
        (familyProjectionStrict C t).functor (familyProjectionStrict C t).exactness))) := by
  let T := waldhausenSpectrum K C
  let Q := spectrumWeakEquivalences.Q
  let F := omegaPiLift (fun t : Fin n => waldhausenSpectrumMap K (familyProjectionStrict C t))
  letI : IsIso (Q.map F) :=
    Localization.inverts Q spectrumWeakEquivalences _ (familySpectrumComparison_weak K hs C n)
  let p := Fan.mk (omegaPi (fun _ : Fin n => T)) (omegaPiProjection (fun _ => T))
  let L := (Fan.isLimitMapConeEquiv Q (fun _ : Fin n => T) p)
    (isLimitOfPreserves Q (omegaPiIsLimit (fun _ : Fin n => T)))
  refine ⟨IsLimit.ofIsoLimit L (Fan.ext (asIso (Q.map F)) ?_).symm⟩
  intro t
  change stableMap K (familyProjectionStrict C t).functor (familyProjectionStrict C t).exactness =
    Q.map F ≫ Q.map (omegaPiProjection (fun _ : Fin n => T) t)
  rw [stableMap_strict K laws, ← Q.map_comp]
  exact Q.congr_map ((omegaPiIsLimit (fun _ : Fin n => T)).fac
    (Fan.mk _ (fun t : Fin n => waldhausenSpectrumMap K (familyProjectionStrict C t))) ⟨t⟩).symm

end SpectrumProducts



section StableCycleInverse

open Waldhausen
open ComplexShape (embeddingUpIntLE)

local notation "WExact" => _root_.Specs.KTheoryFoundations.Waldhausen.isExact

private theorem cyclesMap_iotaTruncLE_isIso (K : CochainComplex A ℤ) {n j : ℤ} (hj : j ≤ n) :
    IsIso (cyclesMap (K.ιTruncLE n) j) := by
  by_cases hlt : j < n
  · let f := (shortComplexFunctor A (ComplexShape.up ℤ) j).map (K.ιTruncLE n)
    exact ShortComplex.isIso_cyclesMap_of_isIso_of_mono' f
      (isIso_iotaTruncLE_at_lt K hlt)
      (inferInstanceAs (Mono ((HomologicalComplex.ιTruncLE K (embeddingUpIntLE n)).f
        ((ComplexShape.up ℤ).next j))))
  · have he : n = j := by omega
    subst n
    let T := K.truncLE j
    let e := T.iCyclesIso j (j + 1) (next_eq_add_one j)
      ((T.isZero_of_isStrictlyLE j (j + 1) (by omega)).eq_of_tgt _ _)
    have h : cyclesMap (K.ιTruncLE j) j = e.hom ≫ (K.truncLEXIsoCycles j).hom := by
      rw [← cancel_mono (K.iCycles j), cyclesMap_i, iotaTruncLE_at_boundary, assoc]
      rfl
    rw [h]
    infer_instance

private def cyclesOfLiftedTruncationIso (h : Embedding D i)
    (Z : CycleFunctors i a b) (Z' : CycleFunctors i a (b - 1))
    (T : IntervalAcyclic i a b ⥤ IntervalAcyclic i a (b - 1))
    (e : T ⋙ inclusion i (some (a, b - 1)) true ≅
      inclusion i (some (a, b)) true ⋙ (embeddingUpIntLE (b - 1)).truncLEFunctor A)
    (j : ℤ) (hj : j ≤ b - 1) : T ⋙ Z'.cycle j ≅ Z.cycle j := by
  letI := h.full
  letI := h.faithful
  let G := inclusion i (some (a, b)) true
  let F := cyclesFunctor A (ComplexShape.up ℤ) j
  let α : (G ⋙ (embeddingUpIntLE (b - 1)).truncLEFunctor A) ⋙ F ⟶ G ⋙ F :=
    Functor.whiskerRight (Functor.whiskerLeft G ((embeddingUpIntLE (b - 1)).ιTruncLENatTrans A)) F
  letI (X : IntervalAcyclic i a b) : IsIso (α.app X) :=
    cyclesMap_iotaTruncLE_isIso (G.obj X) hj
  let iso := NatIso.ofComponents (fun X => asIso (α.app X)) (fun f => α.naturality f)
  exact ((Functor.FullyFaithful.ofFullyFaithful (F := i)).whiskeringRight _).preimageIso
    (Functor.associator T (Z'.cycle j) i ≪≫ Functor.isoWhiskerLeft T (Z'.ambientIso j) ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e F ≪≫ iso ≪≫ (Z.ambientIso j).symm)

private theorem intervalAcyclic_isZero_singleton (h : Embedding D i)
    (Z : CycleFunctors i a a) (X : IntervalAcyclic i a a) : IsZero X := by
  letI := h.full
  letI := h.faithful
  let L := inclusion i (some (a, a)) true
  let K := L.obj X
  apply IsZero.of_full_of_faithful_of_isZero L
  apply (IsZero.iff_id_eq_zero K).mpr
  ext j
  change 𝟙 (K.X j) = 0
  have hz : IsZero (K.X j) := by
    by_cases he : j = a
    · subst j
      have ha := ((liftIntervalCycles_exact h Z).2.1 X).1
      have hk := (i.map_isZero ha).of_iso ((Z.ambientIso a).app X).symm
      exact hk.of_iso (K.iCyclesIso a (a + 1) (next_eq_add_one a)
        ((i.map_isZero (X.property.1 _ (Or.inr (by omega)))).eq_of_tgt _ _)).symm
    · exact i.map_isZero (X.property.1 _ (lt_or_gt_of_ne he))
  exact hz.eq_of_src _ _

variable {L : Type u} [Category.{u} L] [Preadditive L] [HasFiniteBiproducts L]
  {J : L ⥤ A} [J.Additive] {D' : ExactStructureData L} [M : RelativeSModels.{u}]

private theorem stableFamily_hom_ext (K : WaldhausenSpectrumStructure.{u})
    (hs : SpectrumAdditivity.{u}) (laws : StableSpectrumLaws K) (C : WaldhausenCat.{u}) {n : ℕ}
    {X : spectrumWeakEquivalences.Localization}
    {f g : X ⟶ spectrumWeakEquivalences.Q.obj (waldhausenSpectrum K (family C n))}
    (h : ∀ t : Fin n,
      f ≫ stableMap K (familyProjectionStrict C t).functor (familyProjectionStrict C t).exactness =
      g ≫ stableMap K (familyProjectionStrict C t).functor (familyProjectionStrict C t).exactness) :
    f = g :=
  Fan.IsLimit.hom_ext (familySpectrumIsProduct K hs laws C n).some _ _ h

private theorem stableCycle_coordinate (h : Embedding D' J)
    (V : WaldhausenStructure L)
    (hV : V.cofibrations = fun _ _ f => ExactStructureData.IsFirstLeg D'.IsConflation f)
    (W : WaldhausenStructure (IntervalAcyclic J a b)) (hW : IsIntervalStructure D' W)
    (Z : CycleFunctors J a b) (K : WaldhausenSpectrumStructure.{u})
    (laws : StableSpectrumLaws K) (t : Fin (b - a).toNat) :
    let C := WaldhausenCat.of W
    let E := WaldhausenCat.of V
    let P := family E (b - a).toNat
    stableMap K (C := C) (D := P) (cycleFamily Z) (exactCycleFamily h Z V hV W hW) ≫
        stableMap K (familyProjectionStrict E t).functor (familyProjectionStrict E t).exactness =
      stableMap K (C := C) (D := E) (Z.cycle (cycleDegree a b t))
        (cycleWaldhausenExact h Z V hV W hW (cycleDegree a b t)) :=
  (laws.2.1 _ _ _ _).symm

set_option maxHeartbeats 800000 in
private theorem stableCycleMap_mono (h : Embedding D' J)
    (V : WaldhausenStructure L)
    (hV : V.cofibrations = fun _ _ f => ExactStructureData.IsFirstLeg D'.IsConflation f)
    (hv : V.weakEquivalences = MorphismProperty.isomorphisms L)
    (W : ∀ b, WaldhausenStructure (IntervalAcyclic J a b))
    (hW : ∀ b, IsIntervalStructure D' (W b)) (Z : ∀ b, CycleFunctors J a b)
    (K : WaldhausenSpectrumStructure.{u}) (hs : SpectrumAdditivity.{u}) (laws : StableSpectrumLaws K)
    (hab : a ≤ b) :
    Mono (stableMap K (C := WaldhausenCat.of (W b))
      (D := family (WaldhausenCat.of V) (b - a).toNat)
      (cycleFamily (Z b)) (exactCycleFamily h (Z b) V hV (W b) (hW b))) := by
  let E := WaldhausenCat.of V
  let C b := WaldhausenCat.of (W b)
  let P b := family E (b - a).toNat
  let q b := stableMap K (C := C b) (D := P b) (cycleFamily (Z b))
    (exactCycleFamily h (Z b) V hV (W b) (hW b))
  have hLaws := laws
  obtain ⟨hId, hComp, hIso, hSplit, hAdd⟩ := hLaws
  change Mono (q b)
  suffices H : ∀ n b, a ≤ b → (b - a).toNat = n → Mono (q b) from H _ _ hab rfl
  intro n
  induction n with
  | zero =>
    intro b hab hn
    have e : b = a := by omega
    subst b
    let S := intervalDiskSum h a a
    let hS := intervalDiskSum_exact h V hV hv (W a) (hW a)
    let hq := exactCycleFamily h (Z a) V hV (W a) (hW a)
    have e : cycleFamily (Z a) ⋙ S ≅ 𝟭 (C a).carrier :=
      NatIso.ofComponents
        (fun X => (intervalAcyclic_isZero_singleton h (Z a) (S.obj ((cycleFamily (Z a)).obj X))).iso
          (intervalAcyclic_isZero_singleton h (Z a) X))
        (fun f => (intervalAcyclic_isZero_singleton h (Z a) _).eq_of_src _ _)
    have he : q a ≫ stableMap K (C := P a) (D := C a) S hS = 𝟙 _ := by
      dsimp only [q]
      rw [← hComp, ← hId (C a)]
      exact hIso _ _ _ _ e
    exact mono_of_mono_fac he
  | succ n ih =>
    intro b hab hn
    have hab' : a < b := by omega
    have hpred : (b - 1 - a).toNat = n := by omega
    letI : Mono (q (b - 1)) := ih (b - 1) (by omega) hpred
    obtain ⟨T, hJ, e, F, G, H, hF, hG, hH, s, p, hSeq, _⟩ :=
      topSequenceData h hab' (W b) (W (b - 1)) (hW b) (hW (b - 1))
    let Tm := stableMap K (C := C b) (D := C (b - 1)) T.val T.property
    let Jm := stableMap K (C := C (b - 1)) (D := C b) (extendInterval le_rfl (by omega)) hJ
    let π (b : ℤ) (t : Fin (b - a).toNat) :=
      stableMap K (familyProjectionStrict E t).functor (familyProjectionStrict E t).exactness
    have hFmap : stableMap K (C := C b) (D := C b) F.val F.property = Tm ≫ Jm := by
      rw [← hComp]
      exact hIso _ _ _ _ (eqToIso hF)
    let last : Fin (b - a).toNat := ⟨n, by omega⟩
    have hb : cycleDegree a b last = b := by dsimp [cycleDegree, last]; omega
    let B := identityDiskInterval (i := J) b hab' le_rfl
    let hB := diskInterval_exact b hab' le_rfl V hV hv (W b) (hW b)
    have hHmap : stableMap K (C := C b) (D := C b) H.val H.property =
        q b ≫ π b last ≫ stableMap K (C := E) (D := C b) B hB := by
      rw [← assoc, stableCycle_coordinate h V hV (W b) (hW b) (Z b) K laws, ← hComp]
      apply hIso
      exact eqToIso hH ≪≫ Functor.isoWhiskerRight
        ((topCycleEvaluationIso h (Z b)).symm ≪≫ eqToIso (congrArg (Z b).cycle hb.symm)) B
    let inc (t : Fin (b - 1 - a).toNat) : Fin (b - a).toNat := ⟨t, by have := t.isLt; omega⟩
    have hstep (t : Fin (b - 1 - a).toNat) : Tm ≫ q (b - 1) ≫ π (b - 1) t = q b ≫ π b (inc t) := by
      rw [stableCycle_coordinate h V hV (W (b - 1)) (hW (b - 1)) (Z (b - 1)) K laws,
        stableCycle_coordinate h V hV (W b) (hW b) (Z b) K laws, ← hComp]
      exact hIso _ _ _ _
        (cyclesOfLiftedTruncationIso h (Z b) (Z (b - 1)) T.val e _ (diskDegree_upper t))
    constructor
    intro X f g hfg
    have hTmap : f ≫ Tm = g ≫ Tm := by
      apply (cancel_mono (q (b - 1))).mp
      apply stableFamily_hom_ext K hs laws E
      intro t
      change ((f ≫ Tm) ≫ q (b - 1)) ≫ π (b - 1) t =
        ((g ≫ Tm) ≫ q (b - 1)) ≫ π (b - 1) t
      simp only [assoc, hstep, ← reassoc_of% hfg]
    have h_fF : f ≫ stableMap K (C := C b) (D := C b) F.val F.property =
        g ≫ stableMap K (C := C b) (D := C b) F.val F.property := by
      rw [hFmap, ← assoc, ← assoc, hTmap]
    have h_fH : f ≫ stableMap K (C := C b) (D := C b) H.val H.property =
        g ≫ stableMap K (C := C b) (D := C b) H.val H.property := by
      simp only [hHmap, ← assoc, hfg]
    let P' := family (C b) 2
    let R := Functor.pi' (fun t : Fin 2 => if t = 0 then F.val else H.val)
    have hR : WExact (W b) P'.waldhausen R :=
      exact_pi' _ _ _ (fun t => by split; exact F.property; exact H.property)
    have hEval (t : Fin 2) :
        R ⋙ (familyProjectionStrict (C b) t).functor = (if t = 0 then F.val else H.val) :=
      Functor.pi'_eval _ t
    have hpair : f ≫ stableMap K (C := C b) (D := P') R hR =
        g ≫ stableMap K (C := C b) (D := P') R hR := by
      apply stableFamily_hom_ext K hs laws (C b)
      intro t
      rw [assoc, assoc, ← hComp]
      let pr := familyProjectionStrict (C b) t
      let hRp := SConstructionSpec.exactComposite hR pr.exactness
      by_cases ht : t = 0
      · have he := (hEval t).trans (ite_eq_left ht)
        have hmap := hIso (C := C b) (D := C b) _ _ hRp F.property (eqToIso he)
        exact (congrArg (f ≫ ·) hmap).trans (h_fF.trans (congrArg (g ≫ ·) hmap).symm)
      · have he := (hEval t).trans (ite_eq_right ht)
        have hmap := hIso (C := C b) (D := C b) _ _ hRp H.property (eqToIso he)
        exact (congrArg (f ≫ ·) hmap).trans (h_fH.trans (congrArg (g ≫ ·) hmap).symm)
    obtain ⟨_, hS, _⟩ := hSplit (C b) 2
    let U := splitFlagModel (W b) 2 ⋙ RelativeCofibrationSpec.middle (W b)
    let hU : WExact P'.waldhausen (W b) U :=
      SConstructionSpec.exactComposite hS (M.evalExact (W b) 2 _ ⟨rfl, rfl, rfl⟩ (row (2 : Fin 3)))
    obtain ⟨hSH, hSum⟩ := hAdd (C := C b) (D := C b) s p hSeq
    have his : stableMap K (C := C b) (D := C b) G.val G.property = 𝟙 _ :=
      (hIso (C := C b) (D := C b) _ _ G.property (exactIdentity (W b)) (eqToIso hG)).trans (hId (C b))
    have hd : stableMap K (C := C b) (D := P') R hR ≫ stableMap K (C := P') (D := C b) U hU = 𝟙 _ :=
      (hComp (C := C b) (D := P') (E := C b) R U hR hU).symm.trans (hSum.symm.trans his)
    have hp := congrArg (fun t => t ≫ stableMap K (C := P') (D := C b) U hU) hpair
    simpa only [assoc, hd, comp_id] using hp

omit M in
theorem cycleSpectrumProduct_conditional
    (hcon : ConnectiveSpectrumConstruction.{u}) (hadd : SpectrumAdditivity.{u}) :
    CycleSpectrumProduct.{u,u',v'} := by
  intro E _ _ _ A _ _ D i h
  letI := h.additive
  intro V hV hv W hW
  obtain ⟨M, _, _, _, _, _, _, _, K, laws⟩ := hcon
  letI := M
  let Z (a b : ℤ) := liftIntervalCycles (a := a) (b := b) h
  let S (a b : ℤ) := intervalDiskSum h a b
  let hq (a b : ℤ) := exactCycleFamily h (Z a b) V hV (W a b) (hW a b)
  let hs (a b : ℤ) := intervalDiskSum_exact h V hV hv (W a b) (hW a b)
  refine ⟨M, K, laws, Z, S, hq, hs, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    exact ⟨liftIntervalCycles_exact h (Z a b), intervalDiskSum_isDiskSum h⟩
  · intro a b hab
    dsimp only
    have hinv := diskSum_cycle_stable h V hV hv (W a b) (hW a b) (Z a b) K laws
    letI := stableCycleMap_mono h V hV hv (W a) (hW a) (Z a) K hadd laws hab
    refine ⟨?_, hinv⟩
    apply (cancel_mono (stableMap K (C := WaldhausenCat.of (W a b))
      (D := family (WaldhausenCat.of V) (b - a).toNat) (cycleFamily (Z a b)) (hq a b))).mp
    rw [assoc, hinv, comp_id, id_comp]
  · intro a b
    exact ⟨familyProjection_exact V, familySpectrumIsProduct K hadd laws (WaldhausenCat.of V) _⟩
  · intro a b c d ha hb hab
    exact ⟨extendInterval_exact h ha hb (W a b) (W c d) (hW a b) (hW c d),
      extendFamily_exact V a b c d,
      cycleSpectrum_extend h ha hb V hV (W a b) (hW a b) (W c d) (hW c d)
        (Z a b) (Z c d) K laws⟩

end StableCycleInverse

end KTheoryFoundations.BoundedComplexes

universe v8_closure_947d16bbfa838ce8_u0 v8_closure_947d16bbfa838ce8_u1 v8_closure_947d16bbfa838ce8_u2 v8_closure_947d16bbfa838ce8_u3
theorem _root_.«KTheoryFoundations».«BoundedComplexes».«cycleSpectrumProduct» : _root_.«KTheoryFoundations».«BoundedComplexes».«CycleSpec».«CycleSpectrumProduct».{v8_closure_947d16bbfa838ce8_u0, v8_closure_947d16bbfa838ce8_u1, v8_closure_947d16bbfa838ce8_u2} :=
  @_root_.«KTheoryFoundations».«BoundedComplexes».«cycleSpectrumProduct_conditional».{v8_closure_947d16bbfa838ce8_u0, v8_closure_947d16bbfa838ce8_u1, v8_closure_947d16bbfa838ce8_u2} (@_root_.«KTheoryFoundations».«Waldhausen».«connectiveSpectrumConstruction».{v8_closure_947d16bbfa838ce8_u0}) (@_root_.«KTheoryFoundations».«Waldhausen».«spectrumAdditivity».{v8_closure_947d16bbfa838ce8_u0})
theorem _root_.«KTheoryFoundations».«BoundedComplexes».«exactCycles» : _root_.«KTheoryFoundations».«BoundedComplexes».«CycleSpec».«ExactCycles».{v8_closure_947d16bbfa838ce8_u0, v8_closure_947d16bbfa838ce8_u1, v8_closure_947d16bbfa838ce8_u2, v8_closure_947d16bbfa838ce8_u3} :=
  @_root_.«KTheoryFoundations».«BoundedComplexes».«exactCycles_conditional».{v8_closure_947d16bbfa838ce8_u0, v8_closure_947d16bbfa838ce8_u1, v8_closure_947d16bbfa838ce8_u2, v8_closure_947d16bbfa838ce8_u3} (@_root_.«KTheoryFoundations».«Waldhausen».«connectiveSpectrumConstruction».{v8_closure_947d16bbfa838ce8_u0}) (@_root_.«KTheoryFoundations».«Waldhausen».«spectrumAdditivity».{v8_closure_947d16bbfa838ce8_u0})
theorem _root_.«KTheoryFoundations».«BoundedComplexes».«recursiveCycleSequence» : _root_.«KTheoryFoundations».«BoundedComplexes».«CycleSpec».«RecursiveCycleSequence».{v8_closure_947d16bbfa838ce8_u0, v8_closure_947d16bbfa838ce8_u1, v8_closure_947d16bbfa838ce8_u2, v8_closure_947d16bbfa838ce8_u3} :=
  @_root_.«KTheoryFoundations».«BoundedComplexes».«recursiveCycleSequence_conditional».{v8_closure_947d16bbfa838ce8_u0, v8_closure_947d16bbfa838ce8_u1, v8_closure_947d16bbfa838ce8_u2, v8_closure_947d16bbfa838ce8_u3} (@_root_.«KTheoryFoundations».«Waldhausen».«connectiveSpectrumConstruction».{v8_closure_947d16bbfa838ce8_u0}) (@_root_.«KTheoryFoundations».«Waldhausen».«spectrumAdditivity».{v8_closure_947d16bbfa838ce8_u0})
