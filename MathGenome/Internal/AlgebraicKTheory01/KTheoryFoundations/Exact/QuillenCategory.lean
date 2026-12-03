import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.QuillenCategory
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.StandardExactStructures
import Mathlib.CategoryTheory.Equivalence

/-! Quillen's category and its functoriality for exact functors. -/

open CategoryTheory CategoryTheory.Limits

universe u v u' v' u'' v''

namespace KTheoryFoundations

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]

/-- Quillen's Q-construction on the chosen exact structure. -/
abbrev QuillenCategory (A : ExactStructure E) := QuillenObject A

namespace QuillenCategory

variable {A : ExactStructure E}

/-- The object corresponding to an object of the original exact category. -/
def of (A : ExactStructure E) (X : E) : QuillenCategory A := ⟨X⟩

noncomputable instance category (A : ExactStructure E) :
    Category.{max u v} (QuillenCategory A) :=
  Specs.C03.categoryValue A

/-- A span with an admissible epic left leg and an admissible monic right leg. -/
abbrev Span (A : ExactStructure E) (X Y : E) := Specs.C03.AdmissibleSpan A X Y

/-- The morphism of Quillen's category represented by an admissible span. -/
def ofSpan {X Y : QuillenCategory A} (S : Span A X.obj Y.obj) : X ⟶ Y :=
  Specs.C03.spanClass S

theorem ofSpan_eq_iff {X Y : QuillenCategory A} {S T : Span A X.obj Y.obj} :
    ofSpan S = ofSpan T ↔
      ∃ e : S.apex ≅ T.apex, e.hom ≫ T.l = S.l ∧ e.hom ≫ T.r = S.r := by
  constructor
  · intro h
    obtain ⟨e⟩ : Nonempty (S ≅ T) := Quotient.exact h
    exact ⟨⟨e.hom.hom, e.inv.hom,
      congrArg CategoryTheory.Span.Hom.hom e.hom_inv_id,
      congrArg CategoryTheory.Span.Hom.hom e.inv_hom_id⟩, e.hom.hom_l, e.hom.hom_r⟩
  · rintro ⟨e, hl, hr⟩
    exact Quotient.sound ⟨CategoryTheory.Span.mkIso e hl hr⟩

/-- Every Quillen morphism has an admissible span representative. -/
theorem exists_span {X Y : QuillenCategory A} (f : X ⟶ Y) :
    ∃ S : Span A X.obj Y.obj, ofSpan S = f :=
  Quotient.exists_rep f

theorem id_eq_ofSpan (X : QuillenCategory A) :
    𝟙 X = ofSpan (X := X) (Y := X)
      ⟨X.obj, 𝟙 _, 𝟙 _, A.admissibleEpi_id _, A.admissibleMono_id _⟩ := rfl

/-- Pulling back an admissible epimorphism along an admissible monomorphism
gives an admissible epimorphism and an admissible monomorphism. -/
theorem admissible_projections {P U V Y : E}
    {a : P ⟶ U} {b : P ⟶ V} {i : U ⟶ Y} {q : V ⟶ Y}
    (hi : A.AdmissibleMono i) (hq : A.AdmissibleEpi q) (sq : IsPullback a b i q) :
    A.AdmissibleEpi a ∧ A.AdmissibleMono b :=
  ⟨A.admissibleEpi_of_isPullback hq sq.flip,
    (MorphismProperty.IsStableUnderBaseChangeAgainst.isStableUnderBaseChangeAlong
      (P := Specs.C03.inflations A) (P' := Specs.C03.deflations A) q hq).of_isPullback sq hi⟩

/-- Form the composite representative using any pullback of the two inner legs. -/
def spanOfPullback {X Y Z P : E} (S : Span A X Y) (T : Span A Y Z)
    {a : P ⟶ S.apex} {b : P ⟶ T.apex} (sq : IsPullback a b S.r T.l) : Span A X Z :=
  ⟨P, a ≫ S.l, b ≫ T.r,
    A.admissibleEpi_comp (admissible_projections S.wr T.wl sq).1 S.wl,
    A.admissibleMono_comp (admissible_projections S.wr T.wl sq).2 T.wr⟩

/-- The two legs of the representative of a composite are obtained from the
projections of the pullback of the two inner legs. -/
theorem comp_of_pullback {X Y Z : QuillenCategory A}
    (S : Span A X.obj Y.obj) (T : Span A Y.obj Z.obj)
    {P : E} {a : P ⟶ S.apex} {b : P ⟶ T.apex} (sq : IsPullback a b S.r T.l) :
    ofSpan S ≫ ofSpan T = ofSpan (spanOfPullback S T sq) := by
  change ofSpan (Specs.C03.compSpan A S T) = ofSpan (spanOfPullback S T sq)
  have chosen := IsPullback.of_hasPullback S.r T.l
  apply ofSpan_eq_iff.mpr
  refine ⟨chosen.isoIsPullback _ _ sq, ?_, ?_⟩
  · change (chosen.isoIsPullback _ _ sq).hom ≫ (a ≫ S.l) = pullback.fst S.r T.l ≫ S.l
    rw [IsPullback.isoIsPullback_hom_fst_assoc]
  · change (chosen.isoIsPullback _ _ sq).hom ≫ (b ≫ T.r) = pullback.snd S.r T.l ≫ T.r
    rw [IsPullback.isoIsPullback_hom_snd_assoc]

private theorem admissible_mono_of_iso {X Y : E} (e : X ≅ Y) :
    A.AdmissibleMono e.hom :=
  A.admissibleMono_of_iso (A.admissibleMono_id X) (Iso.refl X) e (by simp)

private theorem admissible_epi_of_iso {X Y : E} (e : X ≅ Y) :
    A.AdmissibleEpi e.hom :=
  A.admissibleEpi_of_iso (A.admissibleEpi_id X) (Iso.refl X) e (by simp)

/-- The graph span of an isomorphism in the exact category. -/
def isoSpan {X Y : E} (e : X ≅ Y) : Span A X Y :=
  ⟨X, 𝟙 X, e.hom, A.admissibleEpi_id X, admissible_mono_of_iso e⟩

private theorem comp_isoSpan {X Y Z : QuillenCategory A}
    (S : Span A X.obj Y.obj) (e : Y.obj ≅ Z.obj) :
    ofSpan S ≫ ofSpan (isoSpan e) =
      ofSpan ⟨S.apex, S.l, S.r ≫ e.hom, S.wl,
        A.admissibleMono_comp S.wr (admissible_mono_of_iso e)⟩ := by
  rw [comp_of_pullback S (isoSpan e) (IsPullback.of_id_fst (f := S.r))]
  exact ofSpan_eq_iff.mpr ⟨Iso.refl _, by simp [spanOfPullback], by simp [spanOfPullback, isoSpan]⟩

private theorem isoSpan_comp {X Y Z : QuillenCategory A}
    (e : X.obj ≅ Y.obj) (T : Span A Y.obj Z.obj) :
    ofSpan (isoSpan e) ≫ ofSpan T =
      ofSpan ⟨T.apex, T.l ≫ e.inv, T.r,
        A.admissibleEpi_comp T.wl (admissible_epi_of_iso e.symm), T.wr⟩ := by
  have sq : IsPullback (T.l ≫ e.inv) (𝟙 T.apex) e.hom T.l :=
    IsPullback.of_vert_isIso ⟨by simp⟩
  rw [comp_of_pullback (isoSpan e) T sq]
  exact ofSpan_eq_iff.mpr ⟨Iso.refl _, by simp [spanOfPullback, isoSpan], by simp [spanOfPullback]⟩

/-- An isomorphism in the exact category induces an isomorphism in its Q-category. -/
def ofIso {X Y : QuillenCategory A} (e : X.obj ≅ Y.obj) : X ≅ Y where
  hom := ofSpan (isoSpan e)
  inv := ofSpan (isoSpan e.symm)
  hom_inv_id := by
    rw [comp_isoSpan, id_eq_ofSpan]
    exact ofSpan_eq_iff.mpr ⟨Iso.refl _, by simp [isoSpan], by simp [isoSpan]⟩
  inv_hom_id := by
    rw [comp_isoSpan, id_eq_ofSpan]
    exact ofSpan_eq_iff.mpr ⟨Iso.refl _, by simp [isoSpan], by simp [isoSpan]⟩

theorem ofIso_hom_injective {X Y : QuillenCategory A} {e f : X.obj ≅ Y.obj}
    (h : (ofIso e).hom = (ofIso f).hom) : e = f := by
  obtain ⟨i, hl, hr⟩ := ofSpan_eq_iff.mp h
  have hi : i.hom = 𝟙 X.obj := by simpa [isoSpan] using hl
  apply Iso.ext
  simpa [isoSpan, hi] using hr.symm

private theorem right_leg_isIso_of_comp_eq_id {X Y : QuillenCategory A}
    (S : Span A X.obj Y.obj) (T : Span A Y.obj X.obj) (h : ofSpan S ≫ ofSpan T = 𝟙 X) :
    IsIso T.r := by
  change ofSpan (Specs.C03.compSpan A S T) = 𝟙 X at h
  rw [id_eq_ofSpan] at h
  obtain ⟨e, _, hr⟩ := ofSpan_eq_iff.mp h
  change pullback S.r T.l ≅ X.obj at e
  have hr' : pullback.snd S.r T.l ≫ T.r = e.hom := by
    simpa [Specs.C03.compSpan] using hr.symm
  have : Mono T.r := A.mono_of_admissibleMono T.wr
  have rs : (e.inv ≫ pullback.snd S.r T.l) ≫ T.r = 𝟙 X.obj := by
    rw [Category.assoc, hr', Iso.inv_hom_id]
  exact ⟨e.inv ≫ pullback.snd S.r T.l,
    (cancel_mono T.r).mp (by rw [Category.assoc, rs, Category.comp_id, Category.id_comp]), rs⟩

/-- The span of a deflation has the identity as its right leg. -/
def epiSpan {X Y : E} {p : Y ⟶ X} (hp : A.AdmissibleEpi p) : Span A X Y :=
  ⟨Y, p, 𝟙 Y, hp, A.admissibleMono_id Y⟩

private theorem epiSpan_comp {X Y Z : QuillenCategory A}
    {p : Y.obj ⟶ X.obj} {q : Z.obj ⟶ Y.obj}
    (hp : A.AdmissibleEpi p) (hq : A.AdmissibleEpi q) :
    ofSpan (epiSpan hp) ≫ ofSpan (epiSpan hq) =
      ofSpan (X := X) (Y := Z) (epiSpan (A.admissibleEpi_comp hq hp)) := by
  rw [comp_of_pullback (epiSpan hp) (epiSpan hq) (IsPullback.of_id_snd (f := q))]
  exact ofSpan_eq_iff.mpr ⟨Iso.refl _, by simp [spanOfPullback, epiSpan],
    by simp [spanOfPullback, epiSpan]⟩

private theorem epiSpan_injective {X Y : QuillenCategory A}
    {p q : Y.obj ⟶ X.obj} (hp : A.AdmissibleEpi p) (hq : A.AdmissibleEpi q)
    (h : ofSpan (epiSpan hp) = ofSpan (epiSpan hq)) : p = q := by
  obtain ⟨e, hl, hr⟩ := ofSpan_eq_iff.mp h
  have he : e.hom = 𝟙 Y.obj := by simpa [epiSpan] using hr
  simpa [epiSpan, he] using hl.symm

private theorem eq_epiSpan {X Y : QuillenCategory A} (S : Span A X.obj Y.obj)
    [IsIso S.r] (hp : A.AdmissibleEpi (inv S.r ≫ S.l)) :
    ofSpan S = ofSpan (epiSpan hp) := by
  let e := asIso S.r
  exact ofSpan_eq_iff.mpr ⟨e, by simp [epiSpan, e], by simp [epiSpan, e]⟩

/-- Isomorphisms in Quillen's category are exactly the graph classes of
isomorphisms of the original category. -/
theorem isIso_iff_existsUnique {X Y : QuillenCategory A} (f : X ⟶ Y) :
    IsIso f ↔ ∃! e : X.obj ≅ Y.obj, f = (ofIso e).hom := by
  constructor
  · intro hf
    obtain ⟨S, rfl⟩ := exists_span f
    obtain ⟨T, hT⟩ := exists_span (inv (ofSpan S))
    have hST : ofSpan S ≫ ofSpan T = 𝟙 X := by rw [hT, IsIso.hom_inv_id]
    have hTS : ofSpan T ≫ ofSpan S = 𝟙 Y := by rw [hT, IsIso.inv_hom_id]
    have : IsIso S.r := right_leg_isIso_of_comp_eq_id T S hTS
    have : IsIso T.r := right_leg_isIso_of_comp_eq_id S T hST
    let p := inv S.r ≫ S.l
    let q := inv T.r ≫ T.l
    have hp : A.AdmissibleEpi p := A.admissibleEpi_comp (admissible_epi_of_iso (asIso S.r).symm) S.wl
    have hq : A.AdmissibleEpi q := A.admissibleEpi_comp (admissible_epi_of_iso (asIso T.r).symm) T.wl
    rw [eq_epiSpan S hp, eq_epiSpan T hq, epiSpan_comp, id_eq_ofSpan] at hST
    rw [eq_epiSpan T hq, eq_epiSpan S hp, epiSpan_comp, id_eq_ofSpan] at hTS
    let e : X.obj ≅ Y.obj := ⟨q, p,
      epiSpan_injective _ (A.admissibleEpi_id _) hST,
      epiSpan_injective _ (A.admissibleEpi_id _) hTS⟩
    have he : ofSpan S = (ofIso e).hom := by
      rw [eq_epiSpan S hp]
      exact ofSpan_eq_iff.mpr ⟨e.symm, by simp [isoSpan, epiSpan, e, p], by simp [isoSpan, epiSpan]⟩
    exact ⟨e, he, fun e' he' => ofIso_hom_injective (he'.symm.trans he)⟩
  · rintro ⟨e, rfl, _⟩
    infer_instance

section Functoriality

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasFiniteBiproducts D]
  {B : ExactStructure D} {F G : E ⥤ D}

/-- Apply an exact functor to a representative. -/
def mapSpan (hF : A.IsExactFunctor B F) {X Y : E} (S : Span A X Y) :
    Span B (F.obj X) (F.obj Y) :=
  ⟨F.obj S.apex, F.map S.l, F.map S.r, hF.map_admissibleEpi S.wl, hF.map_admissibleMono S.wr⟩

/-- An exact functor induces a functor of Q-categories. -/
noncomputable def map (hF : A.IsExactFunctor B F) : QuillenCategory A ⥤ QuillenCategory B where
  obj X := of B (F.obj X.obj)
  map := Quotient.map (mapSpan hF) (by
    intro S T h
    obtain ⟨e⟩ : Nonempty (S ≅ T) := h
    let apexIso : S.apex ≅ T.apex :=
      ⟨e.hom.hom, e.inv.hom,
        congrArg CategoryTheory.Span.Hom.hom e.hom_inv_id,
        congrArg CategoryTheory.Span.Hom.hom e.inv_hom_id⟩
    refine ⟨CategoryTheory.Span.mkIso (F.mapIso apexIso) ?_ ?_⟩
    · change F.map e.hom.hom ≫ F.map T.l = F.map S.l
      rw [← F.map_comp, e.hom.hom_l]
    · change F.map e.hom.hom ≫ F.map T.r = F.map S.r
      rw [← F.map_comp, e.hom.hom_r])
  map_id X := by
    change ofSpan (mapSpan hF _) = ofSpan _
    exact ofSpan_eq_iff.mpr ⟨Iso.refl _, by simp [mapSpan, of], by simp [mapSpan, of]⟩
  map_comp f g := by
    induction f using Quotient.inductionOn with
    | _ S =>
      induction g using Quotient.inductionOn with
      | _ T =>
        change ofSpan (mapSpan hF (Specs.C03.compSpan A S T)) =
          ofSpan (mapSpan hF S) ≫ ofSpan (mapSpan hF T)
        have sq := hF.map_admissible_pullback T.wl (IsPullback.of_hasPullback S.r T.l).flip
        rw [comp_of_pullback (mapSpan hF S) (mapSpan hF T) sq.flip]
        exact ofSpan_eq_iff.mpr ⟨Iso.refl _, by simp [mapSpan, spanOfPullback, Specs.C03.compSpan],
          by simp [mapSpan, spanOfPullback, Specs.C03.compSpan]⟩

@[simp]
theorem map_ofSpan (hF : A.IsExactFunctor B F) {X Y : QuillenCategory A}
    (S : Span A X.obj Y.obj) :
    (map hF).map (ofSpan S) = ofSpan (mapSpan hF S) := rfl

/-- A natural isomorphism between exact functors induces a natural isomorphism
between their functors on Q-categories. -/
noncomputable def mapNatIso (hF : A.IsExactFunctor B F) (hG : A.IsExactFunctor B G)
    (e : F ≅ G) : map hF ≅ map hG :=
  NatIso.ofComponents (fun X => ofIso (e.app X.obj)) (by
    intro X Y f
    obtain ⟨S, rfl⟩ := exists_span f
    change ofSpan (mapSpan hF S) ≫ ofSpan (isoSpan (e.app Y.obj)) =
      ofSpan (isoSpan (e.app X.obj)) ≫ ofSpan (mapSpan hG S)
    rw [comp_isoSpan, isoSpan_comp]
    apply ofSpan_eq_iff.mpr
    refine ⟨e.app S.apex, ?_, ?_⟩
    · change e.hom.app S.apex ≫ G.map S.l ≫ e.inv.app X.obj = F.map S.l
      rw [← Category.assoc, ← e.hom.naturality, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
    · exact (e.hom.naturality S.r).symm)

private theorem exact_id (A : ExactStructure E) : A.IsExactFunctor A (𝟭 E) :=
  ⟨inferInstance, fun {_} h => h⟩

private theorem exact_comp
    {H : Type u''} [Category.{v''} H] [Preadditive H] [HasFiniteBiproducts H]
    {C : ExactStructure H} {K : D ⥤ H}
    (hF : A.IsExactFunctor B F) (hK : B.IsExactFunctor C K) :
    A.IsExactFunctor C (F ⋙ K) := by
  have := hF.additive
  have := hK.additive
  exact ⟨inferInstance, fun {_} h => hK.map_conflation (hF.map_conflation h)⟩

/-- The Q-construction takes the identity exact functor to the identity functor. -/
theorem map_id (h : A.IsExactFunctor A (𝟭 E)) :
    map h = 𝟭 (QuillenCategory A) := by
  apply Functor.hext (fun X => by cases X; rfl)
  intro X Y f
  obtain ⟨S, rfl⟩ := exists_span f
  rfl

/-- The induced functor of a composite is the composite of the induced functors. -/
theorem map_comp
    {H : Type u''} [Category.{v''} H] [Preadditive H] [HasFiniteBiproducts H]
    {C : ExactStructure H} {K : D ⥤ H}
    (hF : A.IsExactFunctor B F) (hK : B.IsExactFunctor C K)
    (h : A.IsExactFunctor C (F ⋙ K)) :
    map h = map hF ⋙ map hK := by
  apply Functor.hext (F := map h) (G := map hF ⋙ map hK) (fun _ => rfl)
  intro X Y f
  obtain ⟨S, rfl⟩ := exists_span f
  rfl

/-- An equivalence with exact functor and exact inverse induces an equivalence
of Q-categories. -/
noncomputable def mapEquivalence (e : E ≌ D)
    (hF : A.IsExactFunctor B e.functor) (hG : B.IsExactFunctor A e.inverse) :
    QuillenCategory A ≌ QuillenCategory B :=
  CategoryTheory.Equivalence.mk (map hF) (map hG)
    (eqToIso (map_id (exact_id A)).symm ≪≫
      mapNatIso (exact_id A) (exact_comp hF hG) e.unitIso ≪≫
      eqToIso (map_comp hF hG (exact_comp hF hG)))
    (eqToIso (map_comp hG hF (exact_comp hG hF)).symm ≪≫
      mapNatIso (exact_comp hG hF) (exact_id B) e.counitIso ≪≫
      eqToIso (map_id (exact_id B)))

theorem induced_map (hF : A.IsExactFunctor B F) : Specs.C03.IsInduced hF (map hF) := by
  refine ⟨fun _ => rfl, ?_⟩
  intro X Y S
  rfl

theorem exactFunctorAction : Specs.C03.ExactFunctorAction := by
  intro E _ _ _ D _ _ _ A B F hF
  exact ⟨map hF, induced_map hF⟩

theorem naturalIsoAction : Specs.C03.NaturalIsoAction := by
  intro E _ _ _ D _ _ _ A B F G hF hG e
  exact ⟨map hF, map hG, induced_map hF, induced_map hG, mapNatIso hF hG e, fun _ => HEq.rfl⟩

theorem exactEquivalenceAction : Specs.C03.ExactEquivalenceAction := by
  intro E _ _ _ D _ _ _ A B e hF hG
  exact ⟨mapEquivalence e hF hG, induced_map hF, induced_map hG⟩

end Functoriality

theorem pullbackComposition : Specs.C03.PullbackComposition := by
  intro E _ _ _ A X Y Z S T P a b sq
  let U := spanOfPullback S T sq
  exact ⟨U.wl, U.wr, comp_of_pullback S T sq⟩

end QuillenCategory
end KTheoryFoundations
