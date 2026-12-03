import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.ExtensionCategory
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.GabrielQuillen
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.Algebra.Homology.ShortComplex.Pushout
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp
import Mathlib.CategoryTheory.Abelian.Opposite
import Mathlib.CategoryTheory.ObjectProperty.Extensions
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts

open CategoryTheory CategoryTheory.Limits Opposite
open scoped ZeroObject
namespace KTheoryFoundations

/-- The extension category of an exact category. -/
abbrev ExtSeq {E : Type*} [Category* E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructure E) := ExtensionCategoryData.Extensions A

namespace ExtensionCategory
open ExactStructureData (IsFirstLeg IsSecondLeg)
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

section Inherited
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Abelian D]
  (F : C ⥤ D) [F.Additive] [F.Full] [F.Faithful]

private def ambientConflation (S : ShortComplex C) : Prop := (S.map F).ShortExact

private lemma shortExact_cokernel {X Y : D} (f : X ⟶ Y) [Mono f] :
    (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact :=
  ⟨ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)⟩

/-- The quotient of a composite of monomorphisms extends their successive quotients. -/
private lemma cokernel_comp_shortExact {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z)
    [Mono g] :
    ((kernelCokernelCompSequence f g).sc (kernelCokernelCompSequence_exact f g).1 3 (by decide)).ShortExact := by
  let S := kernelCokernelCompSequence f g
  have ex := kernelCokernelCompSequence_exact f g
  have hδ : (S.sc ex.1 2 (by decide)).f = 0 := by
    change kernelCokernelCompSequence.δ f g = 0
    simp [kernelCokernelCompSequence.δ_fac, kernel.ι_of_mono]
  have hm := ((S.sc ex.1 2 (by decide)).exact_iff_mono hδ).mp (ex.exact 2)
  exact ShortComplex.ShortExact.mk' (ex.exact 3) hm (by
    change Epi (S.map' 4 5)
    dsimp [S]
    infer_instance)

private lemma ambient_firstLeg_of_shortExact {X Y : C} {i : X ⟶ Y}
    {Q : D} {p : F.obj Y ⟶ Q} (w : F.map i ≫ p = 0)
    (hs : (ShortComplex.mk (F.map i) p w).ShortExact) (hQ : F.essImage Q) :
    IsFirstLeg (ambientConflation F) i := by
  obtain ⟨Z, ⟨e⟩⟩ := hQ
  let g := F.preimage (p ≫ e.inv)
  have hg : F.map g = p ≫ e.inv := F.map_preimage _
  have wz : i ≫ g = 0 := F.map_injective (by simp [hg, ← Category.assoc, w])
  refine ⟨Z, g, wz, ?_⟩
  exact ShortComplex.shortExact_of_iso (ShortComplex.isoMk (S₁ := ShortComplex.mk (F.map i) p w) (Iso.refl _) (Iso.refl _) e.symm
    (by simp) (by simp [hg])) hs

omit [F.Full] [F.Faithful] in
private lemma ambient_cokernel_mem {X Y : C} {f : X ⟶ Y}
    (hf : IsFirstLeg (ambientConflation F) f) :
    F.essImage (cokernel (F.map f)) := by
  obtain ⟨Z, p, w, h⟩ := hf
  have h' : ((ShortComplex.mk f p w).map F).ShortExact := h
  exact ⟨Z, ⟨IsColimit.coconePointUniqueUpToIso h'.gIsCokernel (colimit.isColimit _)⟩⟩

private lemma ambient_firstLeg_id [HasZeroObject C] (X : C) :
    IsFirstLeg (ambientConflation F) (𝟙 X) := by
  refine ambient_firstLeg_of_shortExact F (p := (0 : F.obj X ⟶ 0)) (by simp) ?_ ?_
  · exact ShortComplex.ShortExact.mk' ((ShortComplex.mk _ _ (by simp)).exact_iff_epi rfl |>.mpr
        (by change Epi (F.map (𝟙 X)); rw [F.map_id]; infer_instance))
      (by change Mono (F.map (𝟙 X)); rw [F.map_id]; infer_instance)
      (IsZero.epi (isZero_zero D) _)
  · exact ⟨0, ⟨(F.map_isZero (isZero_zero C)).iso (isZero_zero D)⟩⟩

private lemma ambient_firstLeg_comp [F.essImage.IsClosedUnderExtensions] {X Y Z : C}
    {i : X ⟶ Y} {j : Y ⟶ Z} (hi : IsFirstLeg (ambientConflation F) i)
    (hj : IsFirstLeg (ambientConflation F) j) :
    IsFirstLeg (ambientConflation F) (i ≫ j) := by
  have : Mono (F.map i) := by
    obtain ⟨U, p, w, h⟩ := hi
    exact (show ((ShortComplex.mk i p w).map F).ShortExact from h).mono_f
  have : Mono (F.map j) := by
    obtain ⟨U, p, w, h⟩ := hj
    exact (show ((ShortComplex.mk j p w).map F).ShortExact from h).mono_f
  have : Mono (F.map (i ≫ j)) := by rw [F.map_comp]; infer_instance
  apply ambient_firstLeg_of_shortExact F _ (shortExact_cokernel (F.map (i ≫ j)))
  rw [F.map_comp]
  exact F.essImage.prop_X₂_of_shortExact (cokernel_comp_shortExact (F.map i) (F.map j))
    (ambient_cokernel_mem F hi) (ambient_cokernel_mem F hj)

private lemma ambient_firstLeg_pushout [F.essImage.IsClosedUnderExtensions] {X Y X' : C}
    {i : X ⟶ Y} (hi : IsFirstLeg (ambientConflation F) i) (f : X ⟶ X') :
    ∃ (P : C) (j : Y ⟶ P) (i' : X' ⟶ P),
      IsPushout i f j i' ∧ IsFirstLeg (ambientConflation F) i' := by
  obtain ⟨Z, p, w, h⟩ := hi
  let S := (ShortComplex.mk i p w).map F
  have hs : S.ShortExact := h
  have hp := hs.push (F.map f)
  obtain ⟨P, ⟨e⟩⟩ := F.essImage.prop_X₂_of_shortExact hp
    (F.obj_mem_essImage X') (F.obj_mem_essImage Z)
  let j := F.preimage (pushout.inl S.f (F.map f) ≫ e.inv)
  let i' := F.preimage (pushout.inr S.f (F.map f) ≫ e.inv)
  have hj : F.map j = _ := F.map_preimage _
  have hi' : F.map i' = _ := F.map_preimage _
  have sq : IsPushout (F.map i) (F.map f) (F.map j) (F.map i') := by
    apply (IsPushout.of_hasPushout S.f (F.map f)).of_iso'
      (Iso.refl _) (Iso.refl _) (Iso.refl _) e
    · simp [S]
    · simp
    · simp [hj]
    · simp [hi']
  refine ⟨P, j, i', IsPushout.of_map F (F.map_injective (by simpa using sq.w)) sq, ?_⟩
  let Q := S.push (F.map f)
  have hz : F.map i' ≫ (e.hom ≫ Q.g) = 0 := by simp [hi', Q]
  apply ambient_firstLeg_of_shortExact F hz _ (F.obj_mem_essImage Z)
  exact ShortComplex.shortExact_of_iso (ShortComplex.isoMk (S₁ := Q) (Iso.refl _) e.symm (Iso.refl _)
    (by simp [hi', Q]) (by simp)) hp

omit [F.Full] [F.Faithful] in
private lemma ambient_secondLeg_iff_op {X Y : C} {p : X ⟶ Y} :
    IsSecondLeg (ambientConflation F) p ↔ IsFirstLeg (ambientConflation F.op) p.op := by
  constructor
  · rintro ⟨Z, i, w, h⟩
    have h' : ((ShortComplex.mk i p w).map F).ShortExact := h
    exact ⟨Opposite.op Z, i.op, by rw [← op_comp, w, op_zero], h'.op⟩
  · rintro ⟨Z, i, w, h⟩
    have h' : ((ShortComplex.mk p.op i w).map F.op).ShortExact := h
    exact ⟨Z.unop, i.unop, by simpa using congrArg Quiver.Hom.unop w, h'.unop⟩

omit [Preadditive C] [F.Additive] [F.Full] [F.Faithful] in
private lemma ambient_op_closed [F.essImage.IsClosedUnderExtensions] :
    F.op.essImage.IsClosedUnderExtensions := by
  have eq : F.op.essImage = F.essImage.op := by
    funext X
    apply propext
    constructor
    · rintro ⟨Y, ⟨e⟩⟩
      exact ⟨Y.unop, ⟨e.unop.symm⟩⟩
    · rintro ⟨Y, ⟨e⟩⟩
      exact ⟨Opposite.op Y, ⟨e.op.symm⟩⟩
  rw [eq]
  infer_instance

/-- A fully faithful additive embedding with extension-closed image induces an exact structure. -/
private def inheritedExactStructure [HasFiniteBiproducts C]
    [F.essImage.IsClosedUnderExtensions] : ExactStructureData C where
  IsConflation := ambientConflation F
  isKernel := fun {S} h => ⟨isLimitOfReflects F
    ((KernelFork.isLimitMapConeEquiv _ F).symm
      (show (S.map F).ShortExact from h).fIsKernel)⟩
  isCokernel := fun {S} h => ⟨isColimitOfReflects F
    ((CokernelCofork.isColimitMapCoconeEquiv _ F).symm
      (show (S.map F).ShortExact from h).gIsCokernel)⟩
  conflation_of_iso := fun {_ _} e h => ShortComplex.shortExact_of_iso (F.mapShortComplex.mapIso e) h
  admissibleMono_id := ambient_firstLeg_id F
  admissibleMono_comp := fun {_ _ _ _ _} hi hj => ambient_firstLeg_comp F hi hj
  admissibleMono_pushout := fun {_ _ _ _} hi f => ambient_firstLeg_pushout F hi f
  admissibleEpi_id := fun X => (ambient_secondLeg_iff_op F).mpr (by
    simpa using ambient_firstLeg_id F.op (Opposite.op X))
  admissibleEpi_comp := by
    intro X Y Z p q hp hq
    have := ambient_op_closed F
    apply (ambient_secondLeg_iff_op F).mpr
    rw [op_comp]
    exact ambient_firstLeg_comp F.op ((ambient_secondLeg_iff_op F).mp hq)
      ((ambient_secondLeg_iff_op F).mp hp)
  admissibleEpi_pullback := by
    intro Y Z Z' p hp f
    have := ambient_op_closed F
    obtain ⟨P, j, i', sq, h⟩ :=
      ambient_firstLeg_pushout F.op ((ambient_secondLeg_iff_op F).mp hp) f.op
    exact ⟨P.unop, j.unop, i'.unop, sq.unop.flip, (ambient_secondLeg_iff_op F).mpr h⟩

end Inherited
noncomputable section Rows
variable {D : Type*} [Category* D] [Abelian D]

private def rowObj (S : ShortComplex D) : ℕ → D
  | 0 => S.X₁
  | 1 => S.X₂
  | 2 => S.X₃
  | _ + 3 => 0

private def rowD (S : ShortComplex D) : (n : ℕ) → rowObj S n ⟶ rowObj S (n + 1)
  | 0 => S.f
  | 1 => S.g
  | _ + 2 => 0

private def rowMap {S T : ShortComplex D} (f : S ⟶ T) :
    (n : ℕ) → rowObj S n ⟶ rowObj T n
  | 0 => f.τ₁
  | 1 => f.τ₂
  | 2 => f.τ₃
  | _ + 3 => 0

/-- Regard a three-term complex as a cochain complex supported in degrees zero through two. -/
private def paddedRows : ShortComplex D ⥤ CochainComplex D ℕ where
  obj S := CochainComplex.of (rowObj S) (rowD S) (by
    intro n
    rcases n with _ | _ | n
    · exact S.zero
    · exact comp_zero
    · exact comp_zero)
  map f := CochainComplex.ofHom (rowMap f) (by
    intro n
    rcases n with _ | _ | n
    · simpa [CochainComplex.of.d, rowMap, rowObj, rowD] using f.comm₁₂
    · simpa [CochainComplex.of.d, rowMap, rowObj, rowD] using f.comm₂₃
    · simp [CochainComplex.of_d, rowD])
  map_id S := by
    ext n
    rcases n with _ | _ | _ | n
    · rfl
    · rfl
    · rfl
    · exact (isZero_zero D).eq_of_src _ _
  map_comp f g := by
    ext n
    rcases n with _ | _ | _ | n
    · rfl
    · rfl
    · rfl
    · exact (isZero_zero D).eq_of_src _ _

private instance : (paddedRows (D := D)).PreservesZeroMorphisms where
  map_zero S T := by
    ext n
    rcases n with _ | _ | _ | n <;> rfl

private lemma padded_shortExact {S : ShortComplex (ShortComplex D)} (hS : S.ShortExact) :
    (S.map paddedRows).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  rcases n with _ | _ | _ | n
  · exact hS.map_of_exact ShortComplex.π₁
  · exact hS.map_of_exact ShortComplex.π₂
  · exact hS.map_of_exact ShortComplex.π₃
  · let T := (S.map paddedRows).map (HomologicalComplex.eval D _ (n + 3))
    have hm : Mono T.f := IsZero.mono (isZero_zero D) _
    have he : Epi T.g := IsZero.epi (isZero_zero D) _
    exact ShortComplex.ShortExact.mk' ((T.exact_iff_mono rfl).mpr hm) hm he

private lemma row_exact_zero (S : ShortComplex D) :
    ((paddedRows (D := D)).obj S).ExactAt 0 ↔ Mono S.f := by
  rw [HomologicalComplex.exactAt_iff' _ 0 0 1 (by apply ComplexShape.prev_eq_self; simp) (ComplexShape.next_eq' _ rfl)]
  let T := ((paddedRows (D := D)).obj S).sc' 0 0 1
  have hg : T.g = S.f := by change CochainComplex.of.d _ _ 0 1 = _; simp [CochainComplex.of.d, rowObj, rowD]
  change T.Exact ↔ Mono S.f
  rw [← hg]
  exact T.exact_iff_mono rfl

private lemma row_exact_one (S : ShortComplex D) :
    ((paddedRows (D := D)).obj S).ExactAt 1 ↔ S.Exact := by
  rw [HomologicalComplex.exactAt_iff' _ 0 1 2 (ComplexShape.prev_eq' _ rfl) (ComplexShape.next_eq' _ rfl)]
  have h : ((paddedRows (D := D)).obj S).sc' 0 1 2 = S := by
    cases S
    simp [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor', paddedRows,
      CochainComplex.of.d, rowObj, rowD]
    exact ⟨Category.comp_id _, Category.comp_id _⟩
  rw [h]

private lemma row_exact_two (S : ShortComplex D) :
    ((paddedRows (D := D)).obj S).ExactAt 2 ↔ Epi S.g := by
  rw [HomologicalComplex.exactAt_iff' _ 1 2 3 (ComplexShape.prev_eq' _ rfl) (ComplexShape.next_eq' _ rfl)]
  let T := ((paddedRows (D := D)).obj S).sc' 1 2 3
  have hf : T.f = S.g := by change CochainComplex.of.d _ _ 1 2 = _; simp [CochainComplex.of.d, rowObj, rowD]
  have hg : T.g = 0 := by change CochainComplex.of.d _ _ 2 3 = _; simp [CochainComplex.of.d, rowObj, rowD]; exact zero_comp
  change T.Exact ↔ Epi S.g
  rw [← hf]
  exact T.exact_iff_epi hg

private lemma shortExact_rows_extension {S : ShortComplex (ShortComplex D)}
    (h : S.ShortExact) (h₁ : S.X₁.ShortExact) (h₃ : S.X₃.ShortExact) : S.X₂.ShortExact := by
  have hex := padded_shortExact h
  exact ShortComplex.ShortExact.mk'
    ((row_exact_one _).mp (hex.exactAt_X₂ 1
      ((row_exact_one _).mpr h₁.exact) ((row_exact_one _).mpr h₃.exact)))
    ((row_exact_zero _).mp (hex.exactAt_X₂ 0
      ((row_exact_zero _).mpr h₁.mono_f) ((row_exact_zero _).mpr h₃.mono_f)))
    ((row_exact_two _).mp (hex.exactAt_X₂ 2
      ((row_exact_two _).mpr h₁.epi_g) ((row_exact_two _).mpr h₃.epi_g)))

end Rows
section Biproducts
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Abelian D]
    (F : C ⥤ D) [F.Additive] [F.Full] [F.Faithful]

private theorem finiteBiproducts_of_embedding [F.essImage.IsClosedUnderExtensions]
    (hzero : F.essImage (0 : D)) : HasFiniteBiproducts C := by
  obtain ⟨O, ⟨e₀⟩⟩ := hzero
  have hO : IsZero O := by
    rw [IsZero.iff_id_eq_zero]
    apply F.map_injective
    rw [F.map_id, F.map_zero]
    exact ((isZero_zero D).of_iso e₀).eq_of_src _ _
  have : HasZeroObject C := ⟨⟨O, hO⟩⟩
  have hlim (X Y : C) : HasLimit (pair X Y) := by
    obtain ⟨P, ⟨e⟩⟩ := F.essImage.prop_biprod (F.obj_mem_essImage X) (F.obj_mem_essImage Y)
    let a := F.preimage (e.hom ≫ biprod.fst)
    let b := F.preimage (e.hom ≫ biprod.snd)
    refine ⟨⟨⟨BinaryFan.mk a b, isLimitOfReflects F
      ((BinaryFan.isLimitMapConeEquiv (F := F)).symm ?_)⟩⟩⟩
    refine (BinaryBiproduct.isLimit (F.obj X) (F.obj Y)).ofIsoLimit
      (Cone.ext e.symm ?_)
    rintro ⟨j⟩
    cases j <;> simp [a, b, BinaryFan.map]
  have : ∀ {X Y : C}, HasLimit (pair X Y) := fun {X Y} => hlim X Y
  have : HasBinaryProducts C := hasBinaryProducts_of_hasLimit_pair C
  have : HasFiniteProducts C := hasFiniteProducts_of_has_binary_and_terminal
  exact HasFiniteBiproducts.of_hasFiniteProducts

end Biproducts

section LiftRows
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Abelian D]
    (F : C ⥤ D) [F.Additive] [F.Full] [F.Faithful]

private noncomputable def fullyFaithfulMapShortComplex : F.mapShortComplex.FullyFaithful where
  preimage f :=
    ShortComplex.homMk (F.preimage f.τ₁) (F.preimage f.τ₂) (F.preimage f.τ₃)
      (F.map_injective (by simpa only [F.map_comp, F.map_preimage, Functor.mapShortComplex_obj, ShortComplex.map_f] using f.comm₁₂))
      (F.map_injective (by simpa only [F.map_comp, F.map_preimage, Functor.mapShortComplex_obj, ShortComplex.map_g] using f.comm₂₃))
  map_preimage f := by
    apply ShortComplex.hom_ext
    · exact F.map_preimage f.τ₁
    · exact F.map_preimage f.τ₂
    · exact F.map_preimage f.τ₃
  preimage_map f := ShortComplex.hom_ext _ _ (F.preimage_map _) (F.preimage_map _) (F.preimage_map _)

/-- Represent a short complex by lifting its legs between chosen representatives of its terms. -/
private lemma row_in_image {S : ShortComplex D}
    (h₁ : F.essImage S.X₁) (h₂ : F.essImage S.X₂) (h₃ : F.essImage S.X₃) :
    F.mapShortComplex.essImage S := by
  obtain ⟨X, ⟨e₁⟩⟩ := h₁
  obtain ⟨Y, ⟨e₂⟩⟩ := h₂
  obtain ⟨Z, ⟨e₃⟩⟩ := h₃
  let f := F.preimage (e₁.hom ≫ S.f ≫ e₂.inv)
  let g := F.preimage (e₂.hom ≫ S.g ≫ e₃.inv)
  have w : f ≫ g = 0 := F.map_injective (by
    simp [f, g, S.zero_assoc])
  refine ⟨ShortComplex.mk f g w, ⟨ShortComplex.isoMk e₁ e₂ e₃ ?_ ?_⟩⟩
  · change _ = F.map f ≫ _
    simp [f]
  · change _ = F.map g ≫ _
    simp [g]

end LiftRows

section ExtensionRows
open ExtensionCategoryData (Extensions)
variable {E : Type*} [Category* E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructure E)

/-- The Gabriel–Quillen embedding on all three terms of a conflation. -/
noncomputable abbrev sheafRows : Extensions A ⥤ ShortComplex (ExactSite.AdditiveSheaves A) :=
  ExtensionCategoryData.forget A ⋙ (GabrielQuillen.yoneda A).mapShortComplex

private instance : (sheafRows A).Additive where
  map_add {X Y f g} := by
    apply ShortComplex.hom_ext
    · exact (GabrielQuillen.yoneda A).map_add
    · exact (GabrielQuillen.yoneda A).map_add
    · exact (GabrielQuillen.yoneda A).map_add

private noncomputable def fullyFaithfulSheafRows : (sheafRows A).FullyFaithful :=
  (ObjectProperty.fullyFaithfulι _).comp (fullyFaithfulMapShortComplex _)

private instance : (sheafRows A).Full := (fullyFaithfulSheafRows A).full
private instance : (sheafRows A).Faithful := (fullyFaithfulSheafRows A).faithful


private theorem sheafRows_essImage_iff (S : ShortComplex (ExactSite.AdditiveSheaves A)) :
    (sheafRows A).essImage S ↔
      S.ShortExact ∧ (GabrielQuillen.yoneda A).essImage S.X₁ ∧
        (GabrielQuillen.yoneda A).essImage S.X₂ ∧ (GabrielQuillen.yoneda A).essImage S.X₃ := by
  constructor
  · rintro ⟨T, ⟨e⟩⟩
    exact ⟨ShortComplex.shortExact_of_iso e (GabrielQuillen.map_conflation A T.obj T.property),
      ⟨T.obj.X₁, ⟨ShortComplex.π₁.mapIso e⟩⟩, ⟨T.obj.X₂, ⟨ShortComplex.π₂.mapIso e⟩⟩,
      ⟨T.obj.X₃, ⟨ShortComplex.π₃.mapIso e⟩⟩⟩
  · rintro ⟨hS, h₁, h₂, h₃⟩
    obtain ⟨T, ⟨e⟩⟩ := row_in_image (GabrielQuillen.yoneda A) (S := S) h₁ h₂ h₃
    exact ⟨⟨T, GabrielQuillen.reflects_conflations A T
      (ShortComplex.shortExact_of_iso e.symm hS)⟩, ⟨e⟩⟩

private instance : (sheafRows A).essImage.IsClosedUnderExtensions where
  prop_X₂_of_shortExact {S} h h₁ h₃ := by
    obtain ⟨h₁, h₁₁, h₁₂, h₁₃⟩ := (sheafRows_essImage_iff A _).mp h₁
    obtain ⟨h₃, h₃₁, h₃₂, h₃₃⟩ := (sheafRows_essImage_iff A _).mp h₃
    exact (sheafRows_essImage_iff A _).mpr
      ⟨shortExact_rows_extension (S := S) h h₁ h₃,
        GabrielQuillen.extension_closed A (S.map ShortComplex.π₁) (h.map_of_exact ShortComplex.π₁) h₁₁ h₃₁,
        GabrielQuillen.extension_closed A (S.map ShortComplex.π₂) (h.map_of_exact ShortComplex.π₂) h₁₂ h₃₂,
        GabrielQuillen.extension_closed A (S.map ShortComplex.π₃) (h.map_of_exact ShortComplex.π₃) h₁₃ h₃₃⟩

theorem representedRows_extension_closed
    (S : ShortComplex (ShortComplex (ExactSite.AdditiveSheaves A))) (hs : S.ShortExact)
    (h₁ : (sheafRows A).essImage S.X₁) (h₃ : (sheafRows A).essImage S.X₃) :
    (sheafRows A).essImage S.X₂ :=
  (sheafRows A).essImage.prop_X₂_of_shortExact hs h₁ h₃

private theorem zero_mem_sheafRows : (sheafRows A).essImage 0 := by
  let Y := GabrielQuillen.yoneda A
  let T := (ExtensionCategoryData.split A).obj (0, 0)
  have h₁ : IsZero T.obj.X₁ := isZero_zero E
  have h₂ : IsZero T.obj.X₂ := (biprod_isZero_iff _ _).mpr ⟨isZero_zero E, isZero_zero E⟩
  have h₃ : IsZero T.obj.X₃ := isZero_zero E
  have hz : IsZero ((sheafRows A).obj T) := by
    rw [IsZero.iff_id_eq_zero]
    apply ShortComplex.hom_ext
    · exact (Y.map_isZero h₁).eq_of_src _ _
    · exact (Y.map_isZero h₂).eq_of_src _ _
    · exact (Y.map_isZero h₃).eq_of_src _ _
  exact ⟨T, ⟨hz.iso (isZero_zero _)⟩⟩

instance extensionFiniteBiproducts : HasFiniteBiproducts (Extensions A) :=
  finiteBiproducts_of_embedding (sheafRows A) (zero_mem_sheafRows A)

private lemma rows_shortExact_iff (S : ShortComplex (ShortComplex (ExactSite.AdditiveSheaves A))) :
    S.ShortExact ↔ (S.map ShortComplex.π₁).ShortExact ∧
      (S.map ShortComplex.π₂).ShortExact ∧ (S.map ShortComplex.π₃).ShortExact := by
  constructor
  · intro h
    exact ⟨h.map_of_exact _, h.map_of_exact _, h.map_of_exact _⟩
  · rintro ⟨h₁, h₂, h₃⟩
    have hm : Mono S.f := by
      constructor
      intro X f g w
      have : Mono S.f.τ₁ := h₁.mono_f
      have : Mono S.f.τ₂ := h₂.mono_f
      have : Mono S.f.τ₃ := h₃.mono_f
      exact ShortComplex.hom_ext f g
        ((cancel_mono S.f.τ₁).mp (congrArg ShortComplex.Hom.τ₁ w))
        ((cancel_mono S.f.τ₂).mp (congrArg ShortComplex.Hom.τ₂ w))
        ((cancel_mono S.f.τ₃).mp (congrArg ShortComplex.Hom.τ₃ w))
    have he : Epi S.g := by
      constructor
      intro X f g w
      have : Epi S.g.τ₁ := h₁.epi_g
      have : Epi S.g.τ₂ := h₂.epi_g
      have : Epi S.g.τ₃ := h₃.epi_g
      exact ShortComplex.hom_ext f g
        ((cancel_epi S.g.τ₁).mp (congrArg ShortComplex.Hom.τ₁ w))
        ((cancel_epi S.g.τ₂).mp (congrArg ShortComplex.Hom.τ₂ w))
        ((cancel_epi S.g.τ₃).mp (congrArg ShortComplex.Hom.τ₃ w))
    refine ShortComplex.ShortExact.mk' ?_ hm he
    rw [ShortComplex.exact_iff_isZero_homology, IsZero.iff_id_eq_zero]
    apply ShortComplex.hom_ext
    · exact (((ShortComplex.exact_iff_isZero_homology _).mp h₁.exact).of_iso (S.mapHomologyIso ShortComplex.π₁).symm).eq_of_src _ _
    · exact (((ShortComplex.exact_iff_isZero_homology _).mp h₂.exact).of_iso (S.mapHomologyIso ShortComplex.π₂).symm).eq_of_src _ _
    · exact (((ShortComplex.exact_iff_isZero_homology _).mp h₃.exact).of_iso (S.mapHomologyIso ShortComplex.π₃).symm).eq_of_src _ _

/-- The inherited exact structure on admissible short exact sequences. -/
noncomputable def exactStructure : ExactStructure (Extensions A) :=
  inheritedExactStructure (sheafRows A)

set_option maxHeartbeats 1000000 in
theorem exactStructure_termwise (S : ShortComplex (Extensions A)) :
    (exactStructure A).IsConflation S ↔ ExtensionCategoryData.termwise A S := by
  change (S.map (sheafRows A)).ShortExact ↔ _
  refine (rows_shortExact_iff A (S.map (sheafRows A))).trans ?_
  let S₁ := S.map (ExtensionCategoryData.source A)
  let S₂ := S.map (ExtensionCategoryData.middle A)
  let S₃ := S.map (ExtensionCategoryData.quotient A)
  let Y := GabrielQuillen.yoneda A
  change ((S₁.map Y).ShortExact ∧ (S₂.map Y).ShortExact ∧ (S₃.map Y).ShortExact) ↔
    (A.IsConflation S₁ ∧ A.IsConflation S₂ ∧ A.IsConflation S₃)
  exact and_congr
    ⟨GabrielQuillen.reflects_conflations A S₁, GabrielQuillen.map_conflation A S₁⟩
    (and_congr
      ⟨GabrielQuillen.reflects_conflations A S₂, GabrielQuillen.map_conflation A S₂⟩
      ⟨GabrielQuillen.reflects_conflations A S₃, GabrielQuillen.map_conflation A S₃⟩)

end ExtensionRows

section Product

open CategoryTheory.Functor
open ExtensionCategoryData (productPreadditive)

variable {E D : Type*} [Category* E] [Category* D] [Preadditive E] [Abelian D]
    [HasFiniteBiproducts E] (F : E ⥤ D) [F.Additive] [F.Full] [F.Faithful]

private def pairDiagram : E × E ⥤ Discrete WalkingPair ⥤ D where
  obj X := pair (F.obj X.1) (F.obj X.2)
  map f := mapPair (F.map f.1) (F.map f.2)
  map_id X := by
    ext ⟨j⟩
    cases j <;> simp
  map_comp f g := by
    ext ⟨j⟩
    cases j <;> simp

private instance : (pairDiagram F).Additive where
  map_add := by
    intros
    ext ⟨j⟩
    cases j <;> exact F.map_add

private noncomputable def fullyFaithfulPairDiagram : (pairDiagram F).FullyFaithful where
  preimage f := (F.preimage (f.app ⟨WalkingPair.left⟩),
    F.preimage (f.app ⟨WalkingPair.right⟩))
  map_preimage f := by
    ext ⟨j⟩
    cases j <;> simp [pairDiagram]
  preimage_map f := Prod.ext (F.preimage_map _) (F.preimage_map _)

private instance : (pairDiagram F).Full := (fullyFaithfulPairDiagram F).full
private instance : (pairDiagram F).Faithful := (fullyFaithfulPairDiagram F).faithful

omit [Preadditive E] [Abelian D] [HasFiniteBiproducts E] [F.Additive] [F.Full] [F.Faithful] in
private lemma pairDiagram_essImage_iff (X : Discrete WalkingPair ⥤ D) :
    (pairDiagram F).essImage X ↔
      F.essImage (X.obj ⟨WalkingPair.left⟩) ∧ F.essImage (X.obj ⟨WalkingPair.right⟩) := by
  constructor
  · rintro ⟨Y, ⟨e⟩⟩
    exact ⟨⟨Y.1, ⟨e.app ⟨WalkingPair.left⟩⟩⟩, ⟨Y.2, ⟨e.app ⟨WalkingPair.right⟩⟩⟩⟩
  · rintro ⟨⟨Y, ⟨e⟩⟩, ⟨Z, ⟨e'⟩⟩⟩
    exact ⟨(Y, Z), ⟨mapPairIso e e'⟩⟩


private instance [F.essImage.IsClosedUnderExtensions] :
    (pairDiagram F).essImage.IsClosedUnderExtensions where
  prop_X₂_of_shortExact h h₁ h₃ := by
    obtain ⟨hl₁, hr₁⟩ := (pairDiagram_essImage_iff F _).mp h₁
    obtain ⟨hl₃, hr₃⟩ := (pairDiagram_essImage_iff F _).mp h₃
    exact (pairDiagram_essImage_iff F _).mpr
      ⟨F.essImage.prop_X₂_of_shortExact
        (h.map_of_exact ((evaluation _ _).obj ⟨WalkingPair.left⟩)) hl₁ hl₃,
        F.essImage.prop_X₂_of_shortExact
        (h.map_of_exact ((evaluation _ _).obj ⟨WalkingPair.right⟩)) hr₁ hr₃⟩

private lemma pair_shortExact_iff (S : ShortComplex (Discrete WalkingPair ⥤ D)) :
    S.ShortExact ↔
    (S.map ((evaluation _ _).obj ⟨WalkingPair.left⟩)).ShortExact ∧
      (S.map ((evaluation _ _).obj ⟨WalkingPair.right⟩)).ShortExact := by
  constructor
  · intro h
    exact ⟨h.map_of_exact _, h.map_of_exact _⟩
  · rintro ⟨hl, hr⟩
    have h (j : Discrete WalkingPair) : (S.map ((evaluation _ _).obj j)).ShortExact := by
      rcases j with ⟨j⟩
      cases j
      · exact hl
      · exact hr
    have (j : Discrete WalkingPair) : Mono (S.f.app j) := (h j).mono_f
    have (j : Discrete WalkingPair) : Epi (S.g.app j) := (h j).epi_g
    refine ShortComplex.ShortExact.mk' ?_ (NatTrans.mono_of_mono_app _) (NatTrans.epi_of_epi_app _)
    rw [ShortComplex.exact_iff_isZero_homology, IsZero.iff_id_eq_zero]
    ext j
    exact (((ShortComplex.exact_iff_isZero_homology _).mp (h j).exact).of_iso (S.mapHomologyIso ((evaluation _ _).obj j)).symm).eq_of_src _ _

end Product

section ProductStructure
open ExtensionCategoryData (productPreadditive)
variable {E : Type*} [Category* E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructure E)


private instance : (GabrielQuillen.yoneda A).essImage.IsClosedUnderExtensions :=
  ⟨fun hs h₁ h₃ => GabrielQuillen.extension_closed A _ hs h₁ h₃⟩

/-- The termwise exact structure on the product of the category with itself. -/
noncomputable def productExactStructure : ExactStructure (E × E) :=
  inheritedExactStructure (pairDiagram (GabrielQuillen.yoneda A))

set_option maxHeartbeats 1000000 in
theorem productExactStructure_termwise (S : ShortComplex (E × E)) :
    (productExactStructure A).IsConflation S ↔ ExtensionCategoryData.productConflation A S := by
  change (S.map (pairDiagram (GabrielQuillen.yoneda A))).ShortExact ↔ _
  refine (pair_shortExact_iff (S.map (pairDiagram (GabrielQuillen.yoneda A)))).trans ?_
  let L := S.map (CategoryTheory.Prod.fst E E)
  let R := S.map (CategoryTheory.Prod.snd E E)
  let Y := GabrielQuillen.yoneda A
  change ((L.map Y).ShortExact ∧ (R.map Y).ShortExact) ↔
    (A.IsConflation L ∧ A.IsConflation R)
  exact and_congr
    ⟨GabrielQuillen.reflects_conflations A L, GabrielQuillen.map_conflation A L⟩
    ⟨GabrielQuillen.reflects_conflations A R, GabrielQuillen.map_conflation A R⟩

end ProductStructure

section
variable {D : Type*} [Category* D] [Abelian D]

private lemma biprod_shortExact {S T : ShortComplex D} (hs : S.ShortExact) (ht : T.ShortExact) :
    (ShortComplex.mk (biprod.map S.f T.f) (biprod.map S.g T.g) (by ext <;> simp)).ShortExact := by
  have := hs.mono_f
  have := ht.mono_f
  have := hs.epi_g
  have := ht.epi_g
  refine ⟨ShortComplex.exact_of_f_is_kernel _ ?_⟩
  apply KernelFork.IsLimit.ofι'
  intro W k hk
  have h₁ : (k ≫ biprod.fst) ≫ S.g = 0 := by
    simpa using congrArg (fun x => x ≫ biprod.fst) hk
  have h₂ : (k ≫ biprod.snd) ≫ T.g = 0 := by
    simpa using congrArg (fun x => x ≫ biprod.snd) hk
  obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' hs.fIsKernel _ h₁
  obtain ⟨r, hr⟩ := KernelFork.IsLimit.lift' ht.fIsKernel _ h₂
  refine ⟨biprod.lift l r, ?_⟩
  ext
  · simpa using hl
  · simpa using hr

end

section
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasBinaryBiproducts C] [HasBinaryBiproducts D] (F : C ⥤ D) [F.Additive] [PreservesBinaryBiproducts F]

omit [HasBinaryBiproducts D] in
private lemma mapBiprod_natural {X Y X' Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (F.mapBiprod X Y).hom ≫ biprod.map (F.map f) (F.map g) =
      F.map (biprod.map f g) ≫ (F.mapBiprod X' Y').hom := by
  ext
  · simp only [Category.assoc, biprod.map_fst, Functor.mapBiprod_hom, biprod.lift_fst_assoc, biprod.lift_fst, ← F.map_comp]
  · simp only [Category.assoc, biprod.map_snd, Functor.mapBiprod_hom, biprod.lift_snd_assoc, biprod.lift_snd, ← F.map_comp]
end
section Evaluations
open ExtensionCategoryData (Extensions termwise productConflation)
variable {E : Type*} [Category* E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructure E)

/-- Evaluation at the subobject. -/
abbrev source := ExtensionCategoryData.source A

/-- Evaluation at the middle term. -/
abbrev middle := ExtensionCategoryData.middle A

/-- Evaluation at the quotient. -/
abbrev quotient := ExtensionCategoryData.quotient A

/-- The pair of endpoint functors. -/
abbrev endpoints := ExtensionCategoryData.endpoints A

/-- The split section of endpoint evaluation. -/
noncomputable abbrev split := ExtensionCategoryData.split A

instance : (source A).Additive where map_add := rfl
instance : (middle A).Additive where map_add := rfl
instance : (quotient A).Additive where map_add := rfl

theorem source_exact : (exactStructure A).IsExactFunctor A (source A) :=
  ⟨inferInstance, fun {_} h => ((exactStructure_termwise A _).mp h).1⟩

theorem middle_exact : (exactStructure A).IsExactFunctor A (middle A) :=
  ⟨inferInstance, fun {_} h => ((exactStructure_termwise A _).mp h).2.1⟩

theorem quotient_exact : (exactStructure A).IsExactFunctor A (quotient A) :=
  ⟨inferInstance, fun {_} h => ((exactStructure_termwise A _).mp h).2.2⟩

instance : (endpoints A).Additive where
  map_add := Prod.ext ((source A).map_add) ((quotient A).map_add)

theorem endpoints_exact : (exactStructure A).IsExactFunctor (productExactStructure A) (endpoints A) := by
  refine ⟨inferInstance, fun {S} h => (productExactStructure_termwise A _).mpr ?_⟩
  have h' := (exactStructure_termwise A S).mp h
  exact ⟨h'.1, h'.2.2⟩

instance split_additive : (split A).Additive where
  map_add {X Y f g} := by
    apply (ExtensionCategoryData.forget A).map_injective
    apply ShortComplex.hom_ext
    · rfl
    · change biprod.map (f.1 + g.1) (f.2 + g.2) = biprod.map f.1 f.2 + biprod.map g.1 g.2
      ext <;> simp [Preadditive.add_comp, Preadditive.comp_add]
    · rfl

private lemma split_middle_conflation (S : ShortComplex (E × E))
    (h : productConflation A S) :
    A.IsConflation ((S.map (split A)).map (middle A)) := by
  let F := GabrielQuillen.yoneda A
  have : F.Additive := GabrielQuillen.yoneda_additive A
  have : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBinaryProducts F
  let L := (S.map (CategoryTheory.Prod.fst E E)).map F
  let R := (S.map (CategoryTheory.Prod.snd E E)).map F
  let T := (((S.map (split A)).map (middle A)).map F)
  let U := ShortComplex.mk (biprod.map L.f R.f) (biprod.map L.g R.g)
    (by apply biprod.hom_ext <;> simp)
  have hL : L.ShortExact := GabrielQuillen.map_conflation A _ h.1
  have hR : R.ShortExact := GabrielQuillen.map_conflation A _ h.2
  have hU : U.ShortExact := biprod_shortExact hL hR
  have e : T ≅ U :=
    ShortComplex.isoMk (F.mapBiprod S.X₁.1 S.X₁.2) (F.mapBiprod S.X₂.1 S.X₂.2)
      (F.mapBiprod S.X₃.1 S.X₃.2) (mapBiprod_natural F S.f.1 S.f.2)
      (mapBiprod_natural F S.g.1 S.g.2)
  exact GabrielQuillen.reflects_conflations A _
    (ShortComplex.shortExact_of_iso e.symm hU)

theorem split_exact : (productExactStructure A).IsExactFunctor (exactStructure A) (split A) := by
  refine ⟨inferInstance, fun {S} h => (exactStructure_termwise A _).mpr ?_⟩
  have h' := (productExactStructure_termwise A S).mp h
  exact ⟨h'.1, split_middle_conflation A S h', h'.2⟩

theorem split_section : split A ⋙ endpoints A = 𝟭 (E × E) := by
  exact CategoryTheory.Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)

theorem termwiseExactStructures : Specs.C05ExtSeq.TermwiseExactStructures := by
  intro E _ _ _ A
  exact ⟨extensionFiniteBiproducts A, exactStructure A, productExactStructure A,
    exactStructure_termwise A, productExactStructure_termwise A, source_exact A, middle_exact A,
    quotient_exact A, endpoints_exact A, split_exact A⟩

end Evaluations

end ExtensionCategory
end KTheoryFoundations
