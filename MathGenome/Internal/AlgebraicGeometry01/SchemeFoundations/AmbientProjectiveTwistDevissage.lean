import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AmbientProjectiveTwistDevissage

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated ZeroObject
open scoped AlgebraicGeometry CategoryTheory.Pretriangulated

universe u

namespace SchemeFoundations.AmbientProjectiveTwistDevissage

open Specs.SchemeFoundations.AmbientProjectiveTwistDevissage
open Specs.SchemeFoundations.ProjectiveTwistSheaves (P Model modelTwist)
open Specs.SchemeFoundations.DerivedSchemeSections (derivedBaseSectionsValue)
open Specs.SchemeFoundations.DerivedSheafHom (boundedQ)
open Specs.SchemeFoundations.FiniteTwistPresentations (TwistSum)

attribute [local instance] HasDerivedCategory.standard

set_option backward.isDefEq.respectTransparency false

section Trace

variable {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)

private def compare {G W : C} {V : D} (τ : F.obj W ⟶ V) (b : G ⟶ W) :
    F.obj G ⟶ V := F.map b ≫ τ

@[simp]
private lemma compare_precomp {G H W : C} {V : D} (τ : F.obj W ⟶ V)
    (f : G ⟶ H) (b : H ⟶ W) :
    compare F τ (f ≫ b) = F.map f ≫ compare F τ b := by
  simp [compare]

private lemma compare_iso {G H W : C} {V : D} (τ : F.obj W ⟶ V) (e : G ≅ H)
    (h : Function.Bijective (compare F (G := H) τ)) :
    Function.Bijective (compare F (G := G) τ) := by
  constructor
  · intro x y hxy
    have eq : e.inv ≫ x = e.inv ≫ y := h.1 (by rw [compare_precomp, compare_precomp, hxy])
    exact (cancel_epi e.inv).1 eq
  · intro y
    obtain ⟨x, hx⟩ := h.2 (F.map e.inv ≫ y)
    refine ⟨e.hom ≫ x, ?_⟩
    rw [compare_precomp, hx, ← Functor.map_comp_assoc, e.hom_inv_id]
    simp

section Shift

variable [HasShift C ℤ] [HasShift D ℤ] [F.CommShift ℤ]

private abbrev Good {W : C} {V : D} (t : F.obj W ⟶ V) (G : C) : Prop :=
  ∀ r : ℤ, Function.Bijective
    (compare F (G := G) ((F.commShiftIso r).hom.app W ≫ (shiftFunctor D r).map t))

private lemma good_iso {G H W : C} {V : D} (t : F.obj W ⟶ V) (e : G ≅ H)
    (h : Good F t H) : Good F t G :=
  fun r => compare_iso F _ e (h r)

private lemma good_shift {G W : C} {V : D} (t : F.obj W ⟶ V)
    (h : Good F t G) (s : ℤ) : Good F t (G⟦s⟧) := by
  intro r
  let a := r - s
  have ha : a + s = r := by dsimp [a]; omega
  let u : ShiftedHom (G⟦s⟧) G s := 𝟙 _
  let f (b : ShiftedHom G W a) := u.comp b ha
  let g (b : ShiftedHom (F.obj G) V a) := (u.map F).comp b ha
  have hf : Function.Bijective f := by
    change Function.Bijective (fun b : G ⟶ W⟦a⟧ =>
      (𝟙 (G⟦s⟧)) ≫ (shiftFunctor C s).map b ≫ (shiftFunctorAdd' C a s r ha).inv.app W)
    simp only [Category.id_comp]
    let full : (shiftFunctor C s).FullyFaithful := (shiftEquiv C s).fullyFaithfulFunctor
    simpa [Function.comp_def, Iso.homCongr] using
      (Iso.homCongr (Iso.refl (G⟦s⟧)) ((shiftFunctorAdd' C a s r ha).symm.app W)).bijective.comp
      (full.map_bijective G (W⟦a⟧))
  have hg : Function.Bijective g := by
    have eq (b : ShiftedHom (F.obj G) V a) :
        g b = (F.commShiftIso s).hom.app G ≫
          (shiftFunctor D s).map b ≫ (shiftFunctorAdd' D a s r ha).inv.app V := by
      simp [g, u, ShiftedHom.comp, ShiftedHom.map]
    show Function.Bijective (fun b => g b)
    simp only [eq]
    let full : (shiftFunctor D s).FullyFaithful := (shiftEquiv D s).fullyFaithfulFunctor
    simpa [Function.comp_def, Iso.homCongr, Category.assoc] using
      (Iso.homCongr ((F.commShiftIso s).symm.app G)
      ((shiftFunctorAdd' D a s r ha).symm.app V)).bijective.comp
      (full.map_bijective (F.obj G) (V⟦a⟧))
  let cmp (d : ℤ) {Y : C} (b : ShiftedHom Y W d) :=
    compare F ((F.commShiftIso d).hom.app W ≫ (shiftFunctor D d).map t) b
  have eq {d : ℤ} {Y : C} (b : ShiftedHom Y W d) :
      cmp d b = (b.map F).comp (ShiftedHom.mk₀ 0 rfl t) (zero_add _) := by
    rw [ShiftedHom.comp_mk₀]
    exact (Category.assoc _ _ _).symm
  have comm (b : ShiftedHom G W a) : cmp r (f b) = g (cmp a b) := by
    dsimp only [f, g]
    rw [eq, eq, ShiftedHom.map_comp]
    exact ShiftedHom.comp_assoc _ _ _ ha (zero_add a) (by omega)
  have hh : Function.Bijective (cmp r ∘ f) := by
    change Function.Bijective (fun b => cmp r (f b))
    simp only [comm]
    exact hg.comp (h a)
  exact (Function.Bijective.of_comp_iff (cmp r) hf).1 hh

end Shift

section
variable [Preadditive C] [Preadditive D] [F.Additive]

@[simp]
private lemma compare_zero {G W : C} {V : D} (τ : F.obj W ⟶ V) :
    compare F τ (0 : G ⟶ W) = 0 := by simp [compare]

@[simp]
private lemma compare_sub {G W : C} {V : D} (τ : F.obj W ⟶ V) (x y : G ⟶ W) :
    compare F τ (x - y) = compare F τ x - compare F τ y := by
  simp [compare, Preadditive.sub_comp]

private lemma compare_biproduct {J : Type} [Fintype J] (G : J → C) [HasBiproduct G]
    [HasBiproduct (F.obj ∘ G)] {W : C} {V : D} (τ : F.obj W ⟶ V)
    (h : ∀ j, Function.Bijective (compare F (G := G j) τ)) :
    Function.Bijective (compare F (G := ⨁ G) τ) := by
  let e := F.mapBiproduct G
  have he (j : J) : biproduct.ι (F.obj ∘ G) j ≫ e.inv = F.map (biproduct.ι G j) := by
    simp [e]
  constructor
  · intro x y hxy
    apply biproduct.hom_ext'
    intro j
    apply (h j).1
    rw [compare_precomp, compare_precomp, hxy]
  · intro y
    choose x hx using fun j => (h j).2 (F.map (biproduct.ι G j) ≫ y)
    refine ⟨biproduct.desc x, ?_⟩
    apply (cancel_epi e.inv).1
    apply biproduct.hom_ext'
    intro j
    simp only [← Category.assoc, he]
    rw [← compare_precomp, biproduct.ι_desc, hx]

variable [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ s : ℤ, (shiftFunctor C s).Additive] [∀ s : ℤ, (shiftFunctor D s).Additive]
  [Pretriangulated C] [Pretriangulated D] [F.CommShift ℤ] [F.IsTriangulated]

/-- The five-term portion of the contravariant Hom sequence around the middle object. -/
private lemma compare_triangle {W : C} {V : D} (τ : F.obj W ⟶ V)
    (T : Triangle C) (hT : T ∈ distTriang C)
    (h₁ : Function.Bijective (compare F (G := T.obj₁) τ))
    (h₃ : Function.Bijective (compare F (G := T.obj₃) τ))
    (h₁' : Function.Surjective (compare F (G := T.rotate.obj₃) τ))
    (h₃' : Function.Injective (compare F (G := T.invRotate.obj₁) τ)) :
    Function.Bijective (compare F (G := T.obj₂) τ) := by
  have hF := F.map_distinguished T hT
  have hFr := F.map_distinguished T.rotate (rot_of_distTriang _ hT)
  have hTi := inv_rot_of_distTriang _ hT
  constructor
  · intro x y hxy
    let d := x - y
    have hd : compare F τ d = 0 := by simp [d, hxy]
    have hd₁ : T.mor₁ ≫ d = 0 := h₁.1 (by simp [hd])
    obtain ⟨z, hz⟩ := T.yoneda_exact₂ hT d hd₁
    have hz' : F.map T.mor₂ ≫ compare F τ z = 0 := by
      rw [← compare_precomp, ← hz, hd]
    obtain ⟨w, hw⟩ := (F.mapTriangle.obj T.rotate).yoneda_exact₂ hFr _ hz'
    obtain ⟨v, hv⟩ := h₁' w
    have hz'' : z = T.mor₃ ≫ v := h₃.1 (by rw [compare_precomp, hv]; exact hw)
    apply sub_eq_zero.mp
    rw [show x - y = d from rfl, hz, hz'', ← Category.assoc, comp_distTriang_mor_zero₂₃ T hT,
      zero_comp]
  · intro y
    obtain ⟨x, hx⟩ := h₁.2 (F.map T.mor₁ ≫ y)
    have hx' : T.invRotate.mor₁ ≫ x = 0 := h₃' (by
      rw [compare_precomp, hx, ← Functor.map_comp_assoc]
      rw [show T.invRotate.mor₁ ≫ T.mor₁ = 0 from
        comp_distTriang_mor_zero₁₂ T.invRotate hTi]
      simp)
    obtain ⟨z, hz⟩ := T.invRotate.yoneda_exact₂ hTi x hx'
    change T.obj₂ ⟶ W at z
    have hz' : F.map T.mor₁ ≫ (y - compare F τ z) = 0 := by
      rw [Preadditive.comp_sub, ← compare_precomp, ← show x = T.mor₁ ≫ z from hz, hx, sub_self]
    obtain ⟨w, hw⟩ := (F.mapTriangle.obj T).yoneda_exact₂ hF _ hz'
    obtain ⟨v, hv⟩ := h₃.2 w
    refine ⟨z + T.mor₂ ≫ v, ?_⟩
    simp only [compare, F.map_add, Preadditive.add_comp, Functor.map_comp, Category.assoc]
    change compare F τ z + F.map T.mor₂ ≫ compare F τ v = y
    rw [hv, ← show y - compare F τ z = F.map T.mor₂ ≫ w from hw, add_comm (compare F τ z), sub_add_cancel]

private lemma good_triangle {W : C} {V : D} (t : F.obj W ⟶ V)
    (T : Triangle C) (hT : T ∈ distTriang C)
    (h₁ : Good F t T.obj₁) (h₃ : Good F t T.obj₃) :
    Good F t T.obj₂ := fun r =>
  compare_triangle F _ T hT (h₁ r) (h₃ r)
    ((good_shift F t h₁ 1 r).2) ((good_shift F t h₃ (-1) r).1)

end
end Trace


section Filtration

open HomologicalComplex

variable {C : Type*} [Category* C] [Abelian C]

private def tailTerm (K : CochainComplex C ℤ) (b i : ℤ) : C :=
  if b ≤ i then K.X i else 0

private def tailTermIso (K : CochainComplex C ℤ) {b i : ℤ} (h : b ≤ i) :
    tailTerm K b i ≅ K.X i :=
  eqToIso (ite_eq_left h)

private lemma tailTerm_zero (K : CochainComplex C ℤ) {b i : ℤ} (h : i < b) :
    IsZero (tailTerm K b i) := by
  simpa [tailTerm, not_le.mpr h] using isZero_zero C

/-- The termwise upper truncation, retaining the original differential above the cut. -/
private def tail (K : CochainComplex C ℤ) (b : ℤ) : CochainComplex C ℤ where
  X := tailTerm K b
  d i j := if hi : b ≤ i then
    if hj : b ≤ j then
      (tailTermIso K hi).hom ≫ K.d i j ≫ (tailTermIso K hj).inv
    else 0
  else 0
  shape i j hij := by
    simp [K.shape i j hij]
  d_comp_d' i j k _ _ := by
    by_cases hi : b ≤ i <;> by_cases hj : b ≤ j <;> by_cases hk : b ≤ k <;>
      simp [hi, hj, hk]

private lemma tail_d (K : CochainComplex C ℤ) {b i j : ℤ} (hi : b ≤ i) (hj : b ≤ j) :
    (tail K b).d i j = (tailTermIso K hi).hom ≫ K.d i j ≫ (tailTermIso K hj).inv := by
  dsimp [tail]
  rw [dite_eq_left hi, dite_eq_left hj]

private def tailIncl (K : CochainComplex C ℤ) (b : ℤ) : tail K (b + 1) ⟶ tail K b where
  f i := if hi : b + 1 ≤ i then
    (tailTermIso K hi).hom ≫ (tailTermIso K (show b ≤ i by omega)).inv else 0
  comm' i j hij := by
    have hij' : i + 1 = j := hij
    by_cases hi : b + 1 ≤ i
    · have hj : b + 1 ≤ j := by omega
      simp only [dite_eq_left hi, dite_eq_left hj]
      rw [tail_d K hi hj, tail_d K (show b ≤ i by omega) (show b ≤ j by omega)]
      simp
    · exact (tailTerm_zero K (show i < b + 1 by omega)).eq_of_src _ _

private def tailProj (K : CochainComplex C ℤ) (b : ℤ) :
    tail K b ⟶ (CochainComplex.singleFunctor C b).obj (K.X b) :=
  mkHomToSingle (tailTermIso K (le_refl b)).hom
    (fun i (hi : i + 1 = b) => (tailTerm_zero K (show i < b by omega)).eq_of_src _ _)

private def tailSequence (K : CochainComplex C ℤ) (b : ℤ) :
    ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk (tailIncl K b) (tailProj K b) (by
    apply HomologicalComplex.hom_ext
    intro i
    have eq := lt_trichotomy i b
    rcases eq with h | rfl | h
    · exact (tailTerm_zero K (show i < b + 1 by omega)).eq_of_src _ _
    · exact (tailTerm_zero K (show i < i + 1 by omega)).eq_of_src _ _
    · exact (isZero_single_obj_X (ComplexShape.up ℤ) _ _ _ (ne_of_gt h)).eq_of_tgt _ _)

private lemma tailSequence_shortExact (K : CochainComplex C ℤ) (b : ℤ) :
    (tailSequence K b).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro i
  let S := (tailSequence K b).map (eval C (.up ℤ) i)
  change S.ShortExact
  rcases lt_trichotomy i b with h | rfl | h
  · have hz₁ : IsZero S.X₁ := tailTerm_zero K (show i < b + 1 by omega)
    have hz₂ : IsZero S.X₂ := tailTerm_zero K h
    have hz₃ : IsZero S.X₃ := isZero_single_obj_X (ComplexShape.up ℤ) _ _ _ (ne_of_lt h)
    exact ShortComplex.ShortExact.mk' (S.exact_of_isZero_X₂ hz₂) (hz₁.mono _) (hz₃.epi _)
  · have hz₁ : IsZero S.X₁ := tailTerm_zero K (show i < i + 1 by omega)
    have hg : IsIso S.g := by
      change IsIso ((tailProj K i).f i)
      unfold tailProj
      rw [mkHomToSingle_f]
      infer_instance
    let : IsIso S.g := hg
    exact ShortComplex.ShortExact.mk' ((S.exact_iff_mono (hz₁.eq_of_src _ _)).2 inferInstance)
      (hz₁.mono _) inferInstance
  · have hz₃ : IsZero S.X₃ := isZero_single_obj_X (ComplexShape.up ℤ) _ _ _ (ne_of_gt h)
    have hf : IsIso S.f := by
      change IsIso ((tailIncl K b).f i)
      dsimp only [tailIncl]
      rw [dite_eq_left (show b + 1 ≤ i by omega)]
      infer_instance
    let : IsIso S.f := hf
    exact ShortComplex.ShortExact.mk' ((S.exact_iff_epi (hz₃.eq_of_tgt _ _)).2 inferInstance)
      inferInstance (hz₃.epi _)

private def tailIso (K : CochainComplex C ℤ) (b : ℤ) [K.IsStrictlyGE b] : tail K b ≅ K := by
  let e (i : ℤ) : (tail K b).X i ≅ K.X i :=
    if hi : b ≤ i then tailTermIso K hi else
      (tailTerm_zero K (lt_of_not_ge hi)).iso (K.isZero_of_isStrictlyGE b i (lt_of_not_ge hi))
  refine Hom.isoOfComponents e (fun i j hij => ?_)
  have hij' : i + 1 = j := hij
  by_cases hi : b ≤ i
  · have hj : b ≤ j := by omega
    simp only [e, dite_eq_left hi, dite_eq_left hj, tail_d K hi hj, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  · exact (tailTerm_zero K (lt_of_not_ge hi)).eq_of_src _ _

private lemma tail_isZero (K : CochainComplex C ℤ) (b : ℤ) [K.IsStrictlyLE b] :
    IsZero (tail K (b + 1)) := by
  rw [IsZero.iff_id_eq_zero]
  ext i
  by_cases hi : b + 1 ≤ i
  · apply (IsZero.of_iso (K.isZero_of_isStrictlyLE b i (by omega)) (tailTermIso K hi)).eq_of_src
  · exact (tailTerm_zero K (lt_of_not_ge hi)).eq_of_src _ _

private lemma tail_plus (K : CochainComplex C ℤ) (b : ℤ) :
    CochainComplex.plus C (tail K b) :=
  ⟨b, (CochainComplex.isStrictlyGE_iff _ _).2 (fun _ hi => tailTerm_zero K hi)⟩

end Filtration


section BoundedBelow

variable {C D : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
  [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ s : ℤ, (shiftFunctor D s).Additive] [Pretriangulated D]

private abbrev qPlus (K : CochainComplex C ℤ) (hK : CochainComplex.plus C K) :
    DerivedCategory.Plus C := DerivedCategory.Plus.Q.obj ⟨K, hK⟩

private def qPlusIso {K L : CochainComplex C ℤ}
    (hK : CochainComplex.plus C K) (hL : CochainComplex.plus C L) (e : K ≅ L) :
    qPlus K hK ≅ qPlus L hL :=
  DerivedCategory.Plus.Q.mapIso (ObjectProperty.isoMk _ e)

private abbrev singlePlus (C : Type*) [Category* C] [Abelian C] [HasDerivedCategory C]
    (i : ℤ) := DerivedCategory.Plus.singleFunctor C i

private def qPlusSingleIso (A : C) (i : ℤ)
    (h : CochainComplex.plus C ((CochainComplex.singleFunctor C i).obj A)) :
    qPlus _ h ≅ (singlePlus C i).obj A :=
  ObjectProperty.isoMk _ ((DerivedCategory.singleFunctorIsoCompQ C i).symm.app A)

variable (F : DerivedCategory.Plus C ⥤ D)
  [F.Additive] [F.CommShift ℤ] [F.IsTriangulated]
  {W : DerivedCategory.Plus C} {V : D} (t : F.obj W ⟶ V)

omit [F.Additive] in
private lemma good_zero {G : DerivedCategory.Plus C}
    (hG : IsZero G) : Good F t G := by
  intro r
  exact ⟨fun _ _ _ => hG.eq_of_src _ _, fun _ => ⟨0, (F.map_isZero hG).eq_of_src _ _⟩⟩

/-- The triangle of a short exact sequence of bounded-below cochain complexes
lies in the bounded-below derived category. -/
private lemma good_shortExact (S : ShortComplex (CochainComplex C ℤ)) (hS : S.ShortExact)
    (h₁ : CochainComplex.plus C S.X₁) (h₂ : CochainComplex.plus C S.X₂)
    (h₃ : CochainComplex.plus C S.X₃)
    (H₁ : Good F t (qPlus S.X₁ h₁)) (H₃ : Good F t (qPlus S.X₃ h₃)) :
    Good F t (qPlus S.X₂ h₂) := by
  let j := DerivedCategory.Plus.ι (C := C)
  let T := DerivedCategory.triangleOfSES hS
  let X₁ := qPlus S.X₁ h₁
  let X₂ := qPlus S.X₂ h₂
  let X₃ := qPlus S.X₃ h₃
  let U := Triangle.mk (j.preimage (X := X₁) (Y := X₂) T.mor₁)
    (j.preimage (X := X₂) (Y := X₃) T.mor₂)
    (j.preimage (T.mor₃ ≫ (j.commShiftIso (1 : ℤ)).inv.app X₁))
  have hU : U ∈ distTriang (DerivedCategory.Plus C) := by
    change j.mapTriangle.obj U ∈ distTriang (DerivedCategory C)
    refine isomorphic_distinguished T (DerivedCategory.triangleOfSES_distinguished hS) _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
    · change j.map (j.preimage (X := X₁) (Y := X₂) T.mor₁) ≫ 𝟙 _ = 𝟙 _ ≫ T.mor₁
      simp
    · change j.map (j.preimage (X := X₂) (Y := X₃) T.mor₂) ≫ 𝟙 _ = 𝟙 _ ≫ T.mor₂
      simp
    · change (j.map (j.preimage (X := X₃) (Y := X₁⟦(1 : ℤ)⟧)
          (T.mor₃ ≫ (j.commShiftIso (1 : ℤ)).inv.app X₁)) ≫
        (j.commShiftIso (1 : ℤ)).hom.app X₁) ≫ (𝟙 _)⟦(1 : ℤ)⟧' = 𝟙 _ ≫ T.mor₃
      simp
      exact Category.comp_id _
  exact good_triangle F t U hU H₁ H₃

private lemma good_of_terms (K : CochainComplex C ℤ) (l h : ℤ)
    (hl : K.IsStrictlyGE l) (hh : K.IsStrictlyLE h)
    (hterms : ∀ i : ℤ, Good F t ((singlePlus C i).obj (K.X i))) :
    Good F t (qPlus K ⟨l, hl⟩) := by
  have above (b : ℤ) (hb : h < b) : Good F t (qPlus _ (tail_plus K b)) := by
    have : K.IsStrictlyLE (b - 1) := K.isStrictlyLE_of_le h (b - 1) (by omega)
    have hz : IsZero (tail K b) := by
      simpa only [sub_add_cancel] using tail_isZero K (b - 1)
    have hz' : IsZero (⟨_, tail_plus K b⟩ : CochainComplex.Plus C) :=
      IsZero.of_full_of_faithful_of_isZero (CochainComplex.Plus.ι C) _ hz
    exact good_zero F t (DerivedCategory.Plus.Q.map_isZero hz')
  have step : ∀ b : ℤ, Good F t (qPlus _ (tail_plus K (b + 1))) →
      Good F t (qPlus _ (tail_plus K b)) := by
    intro b hb
    let S := tailSequence K b
    have h₃ : CochainComplex.plus C S.X₃ := by
      change CochainComplex.plus C ((CochainComplex.singleFunctor C b).obj (K.X b))
      exact ⟨b, inferInstance⟩
    exact good_shortExact F t S (tailSequence_shortExact K b) (tail_plus K (b + 1))
      (tail_plus K b) h₃ hb (good_iso F t (qPlusSingleIso (K.X b) b h₃) (hterms b))
  have descend (m : ℕ) : Good F t (qPlus _ (tail_plus K (h + 1 - (m : ℤ)))) := by
    induction m with
    | zero => exact above _ (by omega)
    | succ m ih =>
      apply step
      have eq : h + 1 - (↑(m + 1) : ℤ) + 1 = h + 1 - (m : ℤ) := by omega
      simpa only [eq] using ih
  have htail : Good F t (qPlus _ (tail_plus K l)) := by
    by_cases hb : h < l
    · exact above l hb
    · have eq : h + 1 - ((h + 1 - l).toNat : ℤ) = l := by omega
      simpa only [eq] using descend (h + 1 - l).toNat
  exact good_iso F t (qPlusIso (tail_plus K l) ⟨l, hl⟩ (tailIso K l)).symm htail

end BoundedBelow

/-- The trace comparison for each twist implies the comparison for any bounded
complex whose terms are finite sums of twists. -/
theorem twistDevissage : twistDevissageType.{u} := by
  intro k _ n M W V t htwist K hK
  let F := RGamma M
  let : F.CommShift ℤ := by
    unfold F RGamma derivedBaseSectionsValue
    infer_instance
  let : F.IsTriangulated := by
    unfold F RGamma derivedBaseSectionsValue
    infer_instance
  let : F.Additive := by
    unfold F RGamma derivedBaseSectionsValue
    infer_instance
  change Good F t ((boundedToPlus (P M.p)).obj ((boundedQ (P M.p)).obj K))
  have hs (i : ℤ) : Good F t ((singlePlus _ i).obj (K.obj.X i)) := by
    obtain ⟨m, a, ⟨e⟩⟩ := hK i
    let G (j : Fin m) := modelTwist M.p (a j)
    let S := singlePlus (P M.p).Modules 0
    let : HasFiniteBiproducts (P M.p).Modules := HasFiniteBiproducts.of_hasFiniteProducts
    have hsum : Good F t (S.obj (TwistSum M.p a)) := by
      apply good_iso F t (S.mapBiproduct G)
      intro r
      exact compare_biproduct F (S.obj ∘ G) _ (fun j => htwist (a j) r)
    let e' := ((DerivedCategory.Plus.singleFunctors (P M.p).Modules).shiftIso
      (-i) i 0 (neg_add_cancel i)).symm.app (K.obj.X i)
    exact good_iso F t e' (good_shift F t (good_iso F t (S.mapIso e) hsum) (-i))
  obtain ⟨⟨l, hl⟩, ⟨h, hh⟩⟩ := K.property
  exact good_of_terms F t K.obj l h hl hh hs

end SchemeFoundations.AmbientProjectiveTwistDevissage
