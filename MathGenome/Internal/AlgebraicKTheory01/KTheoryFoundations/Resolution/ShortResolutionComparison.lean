import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Resolution.ShortResolutionComparison
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.QuillenKSpace
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.QuillenA
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.Topology.Homotopy.HSpaces
import Batteries.Tactic.OpenPrivate

/-! The short-resolution comparison, using the two comma categories of the Q-inclusion. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject unitInterval

namespace KTheoryFoundations.Resolution

open Specs.D02Short
open QuillenCategory

universe u v

open private admissible_epi_of_iso admissible_mono_of_iso epiSpan_comp
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.QuillenCategory
open private classifyingMap classifyingMap_comp classifyingMap_id classifyingMap_const
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization
open private weak_of_homotopic from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.QuillenA
open private piSuccMap_comp piSuccMap_id from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.QuillenKSpace

private theorem contractible_of_homotopies {D : Type u} [Category.{v} D]
    {G : D ⥤ D} {d : D} (h : (classifyingMap (𝟭 D)).Homotopic (classifyingMap G))
    (k : (classifyingMap G).Homotopic (classifyingMap ((Functor.const D).obj d))) :
    ContractibleSpace (Topology.classifyingSpace.obj (Cat.of D)) := by
  have hk := h.trans k
  rw [classifyingMap_id, classifyingMap_const] at hk
  exact (contractible_iff_id_nullhomotopic _).2 ⟨_, hk⟩

section Spans

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
  {A : ExactStructure E}

private def monoSpan {X Y : E} {i : X ⟶ Y} (hi : A.AdmissibleMono i) : Span A X Y :=
  ⟨X, 𝟙 X, i, A.admissibleEpi_id _, hi⟩

private theorem comp_monoSpan {X Y Z : QuillenCategory A}
    (S : Span A X.obj Y.obj) {i : Y.obj ⟶ Z.obj} (hi : A.AdmissibleMono i) :
    ofSpan S ≫ ofSpan (monoSpan hi) =
      ofSpan ⟨S.apex, S.l, S.r ≫ i, S.wl, A.admissibleMono_comp S.wr hi⟩ := by
  rw [comp_of_pullback S (monoSpan hi) (IsPullback.of_id_fst (f := S.r))]
  exact ofSpan_eq_iff.mpr ⟨Iso.refl _, by simp [spanOfPullback], by simp [spanOfPullback, monoSpan]⟩

private theorem epiSpan_monoSpan {X Y Z : QuillenCategory A}
    {p : Y.obj ⟶ X.obj} (hp : A.AdmissibleEpi p)
    {i : Y.obj ⟶ Z.obj} (hi : A.AdmissibleMono i) :
    ofSpan (epiSpan hp) ≫ ofSpan (monoSpan hi) =
      ofSpan (X := X) (Y := Z) ⟨Y.obj, p, i, hp, hi⟩ := by
  rw [comp_monoSpan]
  exact ofSpan_eq_iff.mpr ⟨Iso.refl _, by simp [epiSpan], by simp [epiSpan]⟩

private theorem mono_of_monoSpan {X Y : QuillenCategory A}
    {i : X.obj ⟶ Y.obj} (hi : A.AdmissibleMono i) :
    Mono (ofSpan (X := X) (Y := Y) (monoSpan hi)) := by
  let := A.mono_of_admissibleMono hi
  constructor
  intro Z f g w
  obtain ⟨S, rfl⟩ := exists_span f
  obtain ⟨T, rfl⟩ := exists_span g
  rw [comp_monoSpan, comp_monoSpan] at w
  obtain ⟨e, hl, hr⟩ := ofSpan_eq_iff.mp w
  exact ofSpan_eq_iff.mpr ⟨e, hl, (cancel_mono i).mp (by simpa only [Category.assoc] using hr)⟩

private theorem zero_inflation {Z X : E} (hZ : IsZero Z) : A.AdmissibleMono (0 : Z ⟶ X) := by
  obtain ⟨K, i, w, h⟩ := A.admissibleEpi_id X
  have hi : i = 0 := by simpa using w
  have hK : IsZero K := by
    let := A.mono_of_admissibleMono (A.admissibleMono_f h)
    exact (IsZero.iff_id_eq_zero K).2 ((cancel_mono i).mp (by rw [hi]; simp))
  exact A.admissibleMono_of_iso (A.admissibleMono_f h) (hK.iso hZ) (Iso.refl _) (by simp [hi])

end Spans

section Inclusion

variable {P H : Type u} [Category.{v} P] [Preadditive P] [HasFiniteBiproducts P]
  [Category.{v} H] [Preadditive H] [HasFiniteBiproducts H]
  {A : ExactStructure P} {B : ExactStructure H} {F : P ⥤ H}

omit [Preadditive P] [HasFiniteBiproducts P] [Preadditive H] [HasFiniteBiproducts H] in
private theorem inImage_obj (X : P) : InImage F (F.obj X) := ⟨X, ⟨Iso.refl _⟩⟩

variable (hF : A.IsExactFunctor B F)

private def imageProperty : ObjectProperty (QuillenCategory B) :=
  fun X => InImage F X.obj

private abbrev ImageQ := (imageProperty (B := B) (F := F)).FullSubcategory

private def imageInclusion : ImageQ (B := B) (F := F) ⥤ QuillenCategory B :=
  (imageProperty (F := F) (B := B)).ι

private def toImage : QuillenCategory A ⥤ ImageQ (B := B) (F := F) :=
  (imageProperty (F := F) (B := B)).lift (QuillenCategory.map hF)
    (fun X => inImage_obj X.obj)

variable [F.Full] [F.Faithful]

private theorem qMap_injective {X Y : QuillenCategory A} {f g : X ⟶ Y}
    (h : (QuillenCategory.map hF).map f = (QuillenCategory.map hF).map g) : f = g := by
  obtain ⟨S, rfl⟩ := exists_span f
  obtain ⟨T, rfl⟩ := exists_span g
  rw [map_ofSpan, map_ofSpan] at h
  obtain ⟨e, hl, hr⟩ := ofSpan_eq_iff.mp h
  refine ofSpan_eq_iff.mpr ⟨F.preimageIso e, ?_, ?_⟩
  · apply F.map_injective
    simpa [Functor.map_comp, Functor.preimageIso, QuillenCategory.mapSpan] using hl
  · apply F.map_injective
    simpa [Functor.map_comp, Functor.preimageIso, QuillenCategory.mapSpan] using hr

private theorem reflect_epi (hR : ReflectsConflations hF)
    (hSub : ClosedUnderAdmissibleSubobjects B F) {X Y : P} {p : X ⟶ Y}
    (hp : B.AdmissibleEpi (F.map p)) : A.AdmissibleEpi p := by
  let : F.Additive := hF.additive
  obtain ⟨L, i, w, h⟩ := hp
  obtain ⟨K, ⟨e⟩⟩ := hSub i (inImage_obj X) (B.admissibleMono_f h)
  let j : K ⟶ X := F.preimage (e.hom ≫ i)
  have w' : j ≫ p = 0 := F.map_injective (by simp [j, Functor.map_comp, w])
  let S := ShortComplex.mk j p w'
  refine A.admissibleEpi_g (S := S) (hR S ?_)
  refine B.conflation_of_iso (S := ShortComplex.mk i (F.map p) w)
    (ShortComplex.isoMk e.symm (Iso.refl _) (Iso.refl _) ?_ (by simp [S])) h
  change e.inv ≫ F.map j = i ≫ 𝟙 _
  simp [j]

private abbrev LeftComma (b : ImageQ (B := B) (F := F)) :=
  CostructuredArrow (toImage hF) b

/-- Choose the apex in the subcategory and keep the deflation there. -/
private structure LeftRepresentative {b : ImageQ (B := B) (F := F)} (X : LeftComma hF b) where
  apex : P
  p : apex ⟶ X.left.obj
  hp : A.AdmissibleEpi p
  i : F.obj apex ⟶ b.obj.obj
  hi : B.AdmissibleMono i
  eq_span : X.hom.hom = ofSpan
    ⟨F.obj apex, F.map p, i, hF.map_admissibleEpi hp, hi⟩

private def leftRepresentative (hR : ReflectsConflations hF)
    (hSub : ClosedUnderAdmissibleSubobjects B F)
    {b : ImageQ (B := B) (F := F)} (X : LeftComma hF b) : LeftRepresentative hF X := by
  refine Classical.choice ?_
  obtain ⟨S, hS⟩ := exists_span X.hom.hom
  obtain ⟨U, ⟨e⟩⟩ := hSub S.r b.property S.wr
  let p : U ⟶ X.left.obj := F.preimage (e.hom ≫ S.l)
  let i := e.hom ≫ S.r
  have hp : B.AdmissibleEpi (F.map p) := by
    dsimp only [p]
    rw [Functor.map_preimage]
    exact B.admissibleEpi_comp (admissible_epi_of_iso e) S.wl
  have hi : B.AdmissibleMono i := B.admissibleMono_comp (admissible_mono_of_iso e) S.wr
  refine ⟨⟨U, p, reflect_epi hF hR hSub hp, i, hi, hS.symm.trans ?_⟩⟩
  exact ofSpan_eq_iff.mpr ⟨e.symm, by simp [p], by simp [i]⟩

private def leftInflation {b : ImageQ (B := B) (F := F)} {U : P}
    {i : F.obj U ⟶ b.obj.obj} (hi : B.AdmissibleMono i) : LeftComma hF b :=
  CostructuredArrow.mk (Y := of A U) (ObjectProperty.homMk (ofSpan (monoSpan hi)))

private theorem leftInflation_hom_ext {b : ImageQ (B := B) (F := F)}
    {U : P} {i : F.obj U ⟶ b.obj.obj} (hi : B.AdmissibleMono i)
    {X : LeftComma hF b} (f g : X ⟶ leftInflation hF hi) : f = g := by
  apply CostructuredArrow.hom_ext
  apply qMap_injective hF
  let : Mono (ofSpan (X := of B (F.obj U)) (Y := b.obj) (monoSpan hi)) := mono_of_monoSpan hi
  apply (cancel_mono (ofSpan (X := of B (F.obj U)) (Y := b.obj) (monoSpan hi))).mp
  exact (congrArg InducedCategory.Hom.hom (CostructuredArrow.w f)).trans
    (congrArg InducedCategory.Hom.hom (CostructuredArrow.w g)).symm

private def leftUnit {b : ImageQ (B := B) (F := F)} {X : LeftComma hF b}
    (R : LeftRepresentative hF X) : X ⟶ leftInflation hF R.hi :=
  CostructuredArrow.homMk (ofSpan (epiSpan R.hp)) (by
    apply ObjectProperty.hom_ext
    change (QuillenCategory.map hF).map (ofSpan (epiSpan R.hp)) ≫ ofSpan (monoSpan R.hi) = _
    rw [map_ofSpan]
    erw [comp_monoSpan]
    rw [R.eq_span]
    refine ofSpan_eq_iff.mpr ⟨Iso.refl _, ?_, ?_⟩
    · change 𝟙 (F.obj R.apex) ≫ F.map R.p = F.map R.p
      simp
    · change 𝟙 (F.obj R.apex) ≫ R.i = F.map (𝟙 R.apex) ≫ R.i
      simp)

/-- A map into an inflation can be lifted after replacing the source span's
left leg by the identity. -/
private theorem leftLift_exists {b : ImageQ (B := B) (F := F)} {X : LeftComma hF b}
    (R : LeftRepresentative hF X) {V : P} {j : F.obj V ⟶ b.obj.obj}
    (hj : B.AdmissibleMono j) (f : X ⟶ leftInflation hF hj) :
    Nonempty (leftInflation hF R.hi ⟶ leftInflation hF hj) := by
  obtain ⟨T, hT⟩ := exists_span f.left
  have w := congrArg InducedCategory.Hom.hom (CostructuredArrow.w f)
  change (QuillenCategory.map hF).map f.left ≫ ofSpan (monoSpan hj) = X.hom.hom at w
  rw [← hT, map_ofSpan] at w
  erw [comp_monoSpan] at w
  rw [R.eq_span] at w
  obtain ⟨e, _, he⟩ := ofSpan_eq_iff.mp w
  change F.obj T.apex ≅ F.obj R.apex at e
  let a : R.apex ⟶ V := (F.preimageIso e.symm).hom ≫ T.r
  have ha : A.AdmissibleMono a :=
    A.admissibleMono_comp (admissible_mono_of_iso (F.preimageIso e.symm)) T.wr
  have ha' : F.map a ≫ j = R.i := by
    change e.hom ≫ R.i = F.map T.r ≫ j at he
    change F.map (F.preimage e.inv ≫ T.r) ≫ j = R.i
    erw [Functor.map_comp, Functor.map_preimage, Category.assoc]
    exact (congrArg (fun z => e.inv ≫ z) he.symm).trans (e.inv_hom_id_assoc R.i)
  refine ⟨CostructuredArrow.homMk (ofSpan (X := of A R.apex) (Y := of A V) (monoSpan ha)) ?_⟩
  apply ObjectProperty.hom_ext
  change (QuillenCategory.map hF).map (ofSpan (X := of A R.apex) (Y := of A V) (monoSpan ha)) ≫
    ofSpan (monoSpan hj) = ofSpan (X := of B (F.obj R.apex)) (Y := b.obj) (monoSpan R.hi)
  rw [map_ofSpan]
  erw [comp_monoSpan]
  refine ofSpan_eq_iff.mpr ⟨Iso.refl _, ?_, ?_⟩
  · change 𝟙 (F.obj R.apex) ≫ 𝟙 (F.obj R.apex) = F.map (𝟙 R.apex)
    simp
  · change 𝟙 (F.obj R.apex) ≫ R.i = F.map a ≫ j
    simpa using ha'.symm

private def leftNormalization (hR : ReflectsConflations hF)
    (hSub : ClosedUnderAdmissibleSubobjects B F) (b : ImageQ (B := B) (F := F)) :
    LeftComma hF b ⥤ LeftComma hF b where
  obj X := leftInflation hF (leftRepresentative hF hR hSub X).hi
  map {X Y} f := (leftLift_exists hF (leftRepresentative hF hR hSub X)
    (leftRepresentative hF hR hSub Y).hi (f ≫ leftUnit hF (leftRepresentative hF hR hSub Y))).some
  map_id _ := leftInflation_hom_ext hF _ _ _
  map_comp _ _ := leftInflation_hom_ext hF _ _ _

private def leftZero {b : ImageQ (B := B) (F := F)} : LeftComma hF b :=
  letI : F.Additive := hF.additive
  leftInflation hF (zero_inflation (A := B) (X := b.obj.obj) (F.map_isZero (A.isZero_zeroObject)))

private def leftZeroToInflation {b : ImageQ (B := B) (F := F)} {U : P}
    {i : F.obj U ⟶ b.obj.obj} (hi : B.AdmissibleMono i) :
    leftZero hF ⟶ leftInflation hF hi := by
  letI : F.Additive := hF.additive
  have ha : A.AdmissibleMono (0 : A.zeroObject ⟶ U) := zero_inflation A.isZero_zeroObject
  refine CostructuredArrow.homMk (ofSpan (monoSpan ha)) ?_
  apply ObjectProperty.hom_ext
  change (QuillenCategory.map hF).map (ofSpan (monoSpan ha)) ≫ ofSpan (monoSpan hi) = ofSpan (monoSpan _)
  rw [map_ofSpan]
  erw [comp_monoSpan]
  refine ofSpan_eq_iff.mpr ⟨Iso.refl _, ?_, ?_⟩
  · change 𝟙 (F.obj A.zeroObject) ≫ 𝟙 (F.obj A.zeroObject) = F.map (𝟙 A.zeroObject)
    simp
  · change 𝟙 (F.obj A.zeroObject) ≫ 0 = F.map (0 : A.zeroObject ⟶ U) ≫ i
    simp

private theorem leftContractible (hR : ReflectsConflations hF)
    (hSub : ClosedUnderAdmissibleSubobjects B F) (b : ImageQ (B := B) (F := F)) :
    ContractibleSpace (Topology.classifyingSpace.obj (Cat.of (LeftComma hF b))) := by
  let Z := leftNormalization hF hR hSub b
  let α : 𝟭 _ ⟶ Z :=
    { app X := leftUnit hF (leftRepresentative hF hR hSub X)
      naturality _ _ _ := leftInflation_hom_ext hF _ _ _ }
  let β : (Functor.const _).obj (leftZero (b := b) hF) ⟶ Z :=
    { app X := leftZeroToInflation hF (leftRepresentative hF hR hSub X).hi
      naturality _ _ _ := leftInflation_hom_ext hF _ _ _ }
  exact contractible_of_homotopies
    (Topology.classifyingNatTrans α) (Topology.classifyingNatTrans β).symm

end Inclusion

section Covers

variable {P H : Type u} [Category.{v} P]
  [Category.{v} H] [Preadditive H] [HasFiniteBiproducts H]
  {B : ExactStructure H} {F : P ⥤ H}

private abbrev RightComma (M : QuillenCategory B) :=
  StructuredArrow M (imageInclusion (F := F) (B := B))

/-- The opposite of the category of admissible covers of the fixed object. -/
private structure Cover (M : QuillenCategory B) where
  domain : ImageQ (F := F) (B := B)
  p : domain.obj.obj ⟶ M.obj
  hp : B.AdmissibleEpi p

private structure CoverHom {M : QuillenCategory B} (C D : Cover (F := F) M) where
  hom : D.domain.obj.obj ⟶ C.domain.obj.obj
  adm : B.AdmissibleEpi hom
  over : hom ≫ C.p = D.p

@[ext]
private theorem CoverHom.ext {M : QuillenCategory B} {C D : Cover (F := F) M}
    {f g : CoverHom C D} (h : f.hom = g.hom) : f = g := by
  cases f
  cases g
  cases h
  rfl

private instance {M : QuillenCategory B} : Category (Cover (F := F) M) where
  Hom := CoverHom
  id C := ⟨𝟙 _, B.admissibleEpi_id _, by simp⟩
  comp f g := ⟨g.hom ≫ f.hom, B.admissibleEpi_comp g.adm f.adm,
    by rw [Category.assoc, f.over, g.over]⟩
  id_comp f := CoverHom.ext (by simp)
  comp_id f := CoverHom.ext (by simp)
  assoc f g h := CoverHom.ext (by simp [Category.assoc])

@[simp]
private theorem cover_id_hom {M : QuillenCategory B} (C : Cover (F := F) M) :
    (𝟙 C : C ⟶ C).hom = 𝟙 C.domain.obj.obj := rfl

@[simp]
private theorem cover_comp_hom {M : QuillenCategory B} {C D E : Cover (F := F) M}
    (f : C ⟶ D) (g : D ⟶ E) : (f ≫ g).hom = g.hom ≫ f.hom := rfl

private abbrev coverArrow {M : QuillenCategory B} (C : Cover (F := F) M) :
    RightComma (F := F) M :=
  StructuredArrow.mk (Y := C.domain) (ofSpan (epiSpan C.hp))

@[implicit_reducible]
private def coverInclusion (M : QuillenCategory B) : Cover (F := F) M ⥤ RightComma (F := F) M where
  obj := coverArrow
  map {C D} f := StructuredArrow.homMk (ObjectProperty.homMk (ofSpan (epiSpan f.adm))) (by
    change ofSpan (epiSpan C.hp) ≫ ofSpan (epiSpan f.adm) = ofSpan (epiSpan D.hp)
    rw [epiSpan_comp]
    refine ofSpan_eq_iff.mpr ⟨Iso.refl _, ?_, ?_⟩
    · change 𝟙 (D.domain.obj.obj) ≫ D.p = f.hom ≫ C.p
      rw [Category.id_comp, f.over]
    · change 𝟙 (D.domain.obj.obj) ≫ 𝟙 _ = 𝟙 _
      simp)
  map_id C := by
    apply StructuredArrow.hom_ext
    apply ObjectProperty.hom_ext
    exact (id_eq_ofSpan C.domain.obj).symm
  map_comp {C D E} f g := by
    apply StructuredArrow.hom_ext
    apply ObjectProperty.hom_ext
    exact (epiSpan_comp f.adm g.adm).symm

private theorem coverInclusion_injective {M : QuillenCategory B} {C D : Cover (F := F) M}
    {f g : C ⟶ D} (h : (coverInclusion M).map f = (coverInclusion M).map g) : f = g := by
  have w := congrArg (fun q : coverArrow C ⟶ coverArrow D => q.right.hom) h
  change ofSpan (epiSpan f.adm) = ofSpan (epiSpan g.adm) at w
  obtain ⟨e, hl, hr⟩ := ofSpan_eq_iff.mp w
  change D.domain.obj.obj ≅ D.domain.obj.obj at e
  change e.hom ≫ 𝟙 _ = 𝟙 _ at hr
  change e.hom ≫ g.hom = f.hom at hl
  rw [Category.comp_id] at hr
  exact CoverHom.ext (by simpa [hr] using hl.symm)

/-- Pullback of a cover has the original kernel, and is therefore an extension
of the new base by that kernel. -/
private theorem pullback_cover_inImage (hExt : ClosedUnderExtensions B F)
    (hSub : ClosedUnderAdmissibleSubobjects B F)
    {U V M W : H} {p : U ⟶ M} (hp : B.AdmissibleEpi p) {q : V ⟶ M}
    {a : W ⟶ U} {b : W ⟶ V} (sq : IsPullback a b p q)
    (hU : InImage F U) (hV : InImage F V) : InImage F W := by
  obtain ⟨K, i, w, h⟩ := hp
  let k := sq.lift i 0 (by simpa using w)
  have hk : k ≫ b = 0 := sq.lift_snd _ _ _
  let L := B.fIsKernel h
  have isK : IsLimit (KernelFork.ofι k hk) := by
    have zero_a {T : H} (t : T ⟶ W) (ht : t ≫ b = 0) : (t ≫ a) ≫ p = 0 := by
      rw [Category.assoc, sq.w, ← Category.assoc, ht, zero_comp]
    refine KernelFork.IsLimit.ofι k hk
      (fun t ht => L.lift (KernelFork.ofι (t ≫ a) (zero_a t ht))) ?_ ?_
    · intro T t ht
      apply sq.hom_ext
      · rw [Category.assoc, sq.lift_fst]
        exact L.fac _ WalkingParallelPair.zero
      · simp only [Category.assoc, hk, comp_zero, ht]
    · intro T t ht f hf
      apply Fork.IsLimit.hom_ext L
      change f ≫ i = L.lift (KernelFork.ofι (t ≫ a) (zero_a t ht)) ≫ i
      rw [show L.lift (KernelFork.ofι (t ≫ a) (zero_a t ht)) ≫ i = t ≫ a from
        L.fac _ WalkingParallelPair.zero, ← hf, Category.assoc, sq.lift_fst]
  exact hExt (ShortComplex.mk k b hk)
    (B.conflation_of_isKernel (B.admissibleEpi_of_isPullback ⟨K, i, w, h⟩ sq) isK)
    (hSub i hU (B.admissibleMono_f h)) hV

private instance coverPullbackExists {M : QuillenCategory B} (C D : Cover (F := F) M) :
    HasPullback C.p D.p := B.hasPullback C.hp D.p

private def pullbackCover {M : QuillenCategory B} (hExt : ClosedUnderExtensions B F)
    (hSub : ClosedUnderAdmissibleSubobjects B F) (C D : Cover (F := F) M) :
    Cover (F := F) M :=
  let sq := IsPullback.of_hasPullback C.p D.p
  ⟨⟨of B (pullback C.p D.p), pullback_cover_inImage hExt hSub C.hp sq
      C.domain.property D.domain.property⟩,
    pullback.fst C.p D.p ≫ C.p,
    B.admissibleEpi_comp (B.admissibleEpi_of_isPullback D.hp sq.flip) C.hp⟩

private def pullbackCoverFst {M : QuillenCategory B} (hExt : ClosedUnderExtensions B F)
    (hSub : ClosedUnderAdmissibleSubobjects B F) (C D : Cover (F := F) M) :
    C ⟶ pullbackCover hExt hSub C D :=
  ⟨pullback.fst C.p D.p, B.admissibleEpi_of_isPullback D.hp
    (IsPullback.of_hasPullback C.p D.p).flip, rfl⟩

private def pullbackCoverSnd {M : QuillenCategory B} (hExt : ClosedUnderExtensions B F)
    (hSub : ClosedUnderAdmissibleSubobjects B F) (C D : Cover (F := F) M) :
    D ⟶ pullbackCover hExt hSub C D :=
  ⟨pullback.snd C.p D.p, B.admissibleEpi_of_isPullback C.hp
    (IsPullback.of_hasPullback C.p D.p), pullback.condition.symm⟩

private def pullbackCoverMap {M : QuillenCategory B} (hExt : ClosedUnderExtensions B F)
    (hSub : ClosedUnderAdmissibleSubobjects B F) {C C' : Cover (F := F) M}
    (D : Cover (F := F) M) (f : C ⟶ C') :
    pullbackCover hExt hSub C D ⟶ pullbackCover hExt hSub C' D := by
  let t := pullback.lift (pullback.fst C'.p D.p ≫ f.hom) (pullback.snd C'.p D.p)
    (by rw [Category.assoc, f.over, pullback.condition])
  have outer : IsPullback (t ≫ pullback.snd C.p D.p) (pullback.fst C'.p D.p)
      D.p (f.hom ≫ C.p) := by
    rw [pullback.lift_snd, f.over]
    exact (IsPullback.of_hasPullback C'.p D.p).flip
  have sq : IsPullback t (pullback.fst C'.p D.p) (pullback.fst C.p D.p) f.hom :=
    IsPullback.of_right outer (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback C.p D.p).flip
  exact ⟨t, B.admissibleEpi_of_isPullback f.adm sq.flip, by
    change t ≫ pullback.fst C.p D.p ≫ C.p = pullback.fst C'.p D.p ≫ C'.p
    rw [← Category.assoc, pullback.lift_fst, Category.assoc, f.over]⟩

@[simp, reassoc]
private theorem pullbackCoverMap_fst {M : QuillenCategory B} (hExt : ClosedUnderExtensions B F)
    (hSub : ClosedUnderAdmissibleSubobjects B F) {C C' : Cover (F := F) M}
    (D : Cover (F := F) M) (f : C ⟶ C') :
    (pullbackCoverMap hExt hSub D f).hom ≫ pullback.fst C.p D.p =
      pullback.fst C'.p D.p ≫ f.hom :=
  pullback.lift_fst _ _ _

@[simp, reassoc]
private theorem pullbackCoverMap_snd {M : QuillenCategory B} (hExt : ClosedUnderExtensions B F)
    (hSub : ClosedUnderAdmissibleSubobjects B F) {C C' : Cover (F := F) M}
    (D : Cover (F := F) M) (f : C ⟶ C') :
    (pullbackCoverMap hExt hSub D f).hom ≫ pullback.snd C.p D.p =
      pullback.snd C'.p D.p :=
  pullback.lift_snd _ _ _

private def pullbackCoverFunctor {M : QuillenCategory B} (hExt : ClosedUnderExtensions B F)
    (hSub : ClosedUnderAdmissibleSubobjects B F) (D : Cover (F := F) M) :
    Cover (F := F) M ⥤ Cover (F := F) M where
  obj C := pullbackCover hExt hSub C D
  map f := pullbackCoverMap hExt hSub D f
  map_id C := by
    apply CoverHom.ext
    change (pullbackCoverMap hExt hSub D (𝟙 C)).hom = 𝟙 (pullback C.p D.p)
    apply pullback.hom_ext (f := C.p) (g := D.p)
    · erw [pullbackCoverMap_fst, cover_id_hom, Category.comp_id, Category.id_comp]
    · erw [pullbackCoverMap_snd, Category.id_comp]
  map_comp {X Y Z} f g := by
    apply CoverHom.ext
    change (pullbackCoverMap hExt hSub D (f ≫ g)).hom =
      (pullbackCoverMap hExt hSub D g).hom ≫ (pullbackCoverMap hExt hSub D f).hom
    apply pullback.hom_ext (f := X.p) (g := D.p)
    · erw [pullbackCoverMap_fst, Category.assoc, pullbackCoverMap_fst, cover_comp_hom]
      have w := congrArg (fun k : pullback Z.p D.p ⟶ Y.domain.obj.obj => k ≫ f.hom)
        (pullbackCoverMap_fst hExt hSub D g)
      exact (Category.assoc _ _ _).symm.trans (w.symm.trans (Category.assoc _ _ _))
    · erw [pullbackCoverMap_snd, Category.assoc, pullbackCoverMap_snd, pullbackCoverMap_snd]

private def pullbackCoverFirstNat {M : QuillenCategory B} (hExt : ClosedUnderExtensions B F)
    (hSub : ClosedUnderAdmissibleSubobjects B F) (D : Cover (F := F) M) :
    𝟭 _ ⟶ pullbackCoverFunctor hExt hSub D where
  app C := pullbackCoverFst hExt hSub C D
  naturality X Y f := by
    apply CoverHom.ext
    exact (pullbackCoverMap_fst hExt hSub D f).symm

private def pullbackCoverSecondNat {M : QuillenCategory B} (hExt : ClosedUnderExtensions B F)
    (hSub : ClosedUnderAdmissibleSubobjects B F) (D : Cover (F := F) M) :
    (Functor.const _).obj D ⟶ pullbackCoverFunctor hExt hSub D where
  app C := pullbackCoverSnd hExt hSub C D
  naturality X Y f := by
    apply CoverHom.ext
    change pullback.snd Y.p D.p ≫ 𝟙 D.domain.obj.obj =
      (pullbackCoverMap hExt hSub D f).hom ≫ pullback.snd X.p D.p
    rw [Category.comp_id, pullbackCoverMap_snd]

private def rightSpan {M : QuillenCategory B} (X : RightComma (F := F) M) :
    Span B M.obj X.right.obj.obj :=
  (exists_span X.hom).choose

private theorem rightSpan_eq {M : QuillenCategory B} (X : RightComma (F := F) M) :
    ofSpan (rightSpan X) = X.hom := (exists_span X.hom).choose_spec

private def apexCover (hSub : ClosedUnderAdmissibleSubobjects B F)
    {M : QuillenCategory B} (X : RightComma (F := F) M) : Cover (F := F) M :=
  let S := rightSpan X
  ⟨⟨of B S.apex, hSub S.r X.right.property S.wr⟩, S.l, S.wl⟩

private def apexCounit (hSub : ClosedUnderAdmissibleSubobjects B F)
    {M : QuillenCategory B} (X : RightComma (F := F) M) :
    coverArrow (apexCover hSub X) ⟶ X :=
  StructuredArrow.homMk (ObjectProperty.homMk (ofSpan (monoSpan (rightSpan X).wr))) (by
    let S := rightSpan X
    change ofSpan (X := M) (Y := of B S.apex) (epiSpan (A := B) S.wl) ≫
      ofSpan (X := of B S.apex) (Y := X.right.obj) (monoSpan (A := B) S.wr) = X.hom
    erw [epiSpan_monoSpan]
    exact rightSpan_eq X)

private theorem epiSpan_comp_span {M U V : QuillenCategory B}
    {p : U.obj ⟶ M.obj} (hp : B.AdmissibleEpi p) (T : Span B U.obj V.obj) :
    ofSpan (epiSpan hp) ≫ ofSpan T =
      ofSpan (X := M) (Y := V) ⟨T.apex, T.l ≫ p, T.r, B.admissibleEpi_comp T.wl hp, T.wr⟩ := by
  rw [comp_of_pullback (epiSpan hp) T (IsPullback.of_id_snd (f := T.l))]
  exact ofSpan_eq_iff.mpr ⟨Iso.refl _, by simp [spanOfPullback, epiSpan],
    by simp [spanOfPullback]⟩

/-- Factoring through the apex counit amounts to taking the left leg of the
representative whose right leg is the chosen inflation of the target. -/
private theorem apexCounit_bijective (hSub : ClosedUnderAdmissibleSubobjects B F)
    {M : QuillenCategory B} (C : Cover (F := F) M) (X : RightComma (F := F) M) :
    Function.Bijective (fun f : C ⟶ apexCover hSub X =>
      (coverInclusion M).map f ≫ apexCounit hSub X) := by
  let S := rightSpan X
  constructor
  · intro f g h
    apply coverInclusion_injective
    apply StructuredArrow.hom_ext
    apply ObjectProperty.hom_ext
    let i := ofSpan (X := of B S.apex) (Y := X.right.obj) (monoSpan S.wr)
    let : Mono i := mono_of_monoSpan (A := B) (X := of B S.apex) (Y := X.right.obj) S.wr
    apply (cancel_mono i).mp
    exact congrArg (fun k : coverArrow C ⟶ X => k.right.hom) h
  · intro f
    obtain ⟨T, hT⟩ := exists_span f.right.hom
    have w := StructuredArrow.w f
    change ofSpan (epiSpan C.hp) ≫ f.right.hom = X.hom at w
    rw [← hT] at w
    erw [epiSpan_comp_span] at w
    rw [← rightSpan_eq X] at w
    obtain ⟨e, hl, hr⟩ := ofSpan_eq_iff.mp w
    change T.apex ≅ S.apex at e
    change e.hom ≫ S.l = T.l ≫ C.p at hl
    change e.hom ≫ S.r = T.r at hr
    let q : S.apex ⟶ C.domain.obj.obj := e.inv ≫ T.l
    let k : C ⟶ apexCover hSub X := ⟨q,
      B.admissibleEpi_comp (admissible_epi_of_iso e.symm) T.wl, by
        change (e.inv ≫ T.l) ≫ C.p = S.l
        rw [Category.assoc, ← hl, Iso.inv_hom_id_assoc]⟩
    refine ⟨k, ?_⟩
    apply StructuredArrow.hom_ext
    apply ObjectProperty.hom_ext
    change ofSpan (X := C.domain.obj) (Y := of B S.apex) (epiSpan (A := B) k.adm) ≫
      ofSpan (X := of B S.apex) (Y := X.right.obj) (monoSpan (A := B) S.wr) = f.right.hom
    erw [epiSpan_monoSpan]
    rw [← hT]
    refine ofSpan_eq_iff.mpr ⟨e.symm, rfl, ?_⟩
    change e.inv ≫ T.r = S.r
    rw [← hr, Iso.inv_hom_id_assoc]

private def apexHomEquiv (hSub : ClosedUnderAdmissibleSubobjects B F)
    {M : QuillenCategory B} (C : Cover (F := F) M) (X : RightComma (F := F) M) :
    ((coverInclusion M).obj C ⟶ X) ≃ (C ⟶ apexCover hSub X) :=
  (Equiv.ofBijective _ (apexCounit_bijective hSub C X)).symm

private theorem apexHomEquiv_natural (hSub : ClosedUnderAdmissibleSubobjects B F)
    {M : QuillenCategory B} (C' C : Cover (F := F) M) (X : RightComma (F := F) M)
    (f : C' ⟶ C) (g : (coverInclusion M).obj C ⟶ X) :
    apexHomEquiv hSub C' X ((coverInclusion M).map f ≫ g) =
      f ≫ apexHomEquiv hSub C X g := by
  let E := apexHomEquiv hSub C X
  have h : (coverInclusion M).map (E g) ≫ apexCounit hSub X = g := E.symm_apply_apply g
  apply (apexHomEquiv hSub C' X).symm.injective
  rw [Equiv.symm_apply_apply]
  change (coverInclusion M).map f ≫ g =
    (coverInclusion M).map (f ≫ E g) ≫ apexCounit hSub X
  rw [Functor.map_comp]
  erw [Category.assoc, h]

private theorem rightContractible (hExt : ClosedUnderExtensions B F)
    (hSub : ClosedUnderAdmissibleSubobjects B F) (hRes : HasShortResolutions B F)
    (M : QuillenCategory B) :
    ContractibleSpace (Topology.classifyingSpace.obj (Cat.of (RightComma (F := F) M))) := by
  obtain ⟨L, U, i, p, w, _, hU, h⟩ := hRes M.obj
  let D : Cover (F := F) M := ⟨⟨of B U, hU⟩, p, B.admissibleEpi_g h⟩
  let incl := coverInclusion (F := F) M
  let E (C : Cover (F := F) M) (X : RightComma (F := F) M) :
      (incl.obj C ⟶ X) ≃ (C ⟶ apexCover hSub X) := apexHomEquiv hSub C X
  let hE (C' C : Cover (F := F) M) (X : RightComma (F := F) M)
      (f : C' ⟶ C) (g : incl.obj C ⟶ X) :
      E C' X (incl.map f ≫ g) = f ≫ E C X g := apexHomEquiv_natural hSub C' C X f g
  let R := Adjunction.rightAdjointOfEquiv E hE
  let adj : incl ⊣ R := Adjunction.adjunctionOfEquivRight E hE
  let G := pullbackCoverFunctor hExt hSub D
  let Z := (R ⋙ G) ⋙ incl
  let α : R ⋙ incl ⟶ Z := Functor.whiskerRight (Functor.whiskerLeft R (pullbackCoverFirstNat hExt hSub D)) incl
  let β : (Functor.const _).obj (incl.obj D) ⟶ Z :=
    Functor.whiskerRight (Functor.whiskerLeft R (pullbackCoverSecondNat hExt hSub D)) incl
  exact contractible_of_homotopies
    ((Topology.classifyingNatTrans adj.counit).symm.trans (Topology.classifyingNatTrans α))
    (Topology.classifyingNatTrans β).symm

end Covers

section LoopComparison

open ContinuousMap
open P202Specs.Topology (PointedMap higherInduced)
open QuillenKSpace (zeroAdjunctionIso zeroAdjunction_natural
  positiveAdjunctionIso positiveAdjunction_natural)

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

private theorem higher_bijective_iff {x : X} {y : Y} (f : Topology.BasedMap x y) (n : ℕ) :
    Function.Bijective (Topology.piSuccMap n f) ↔ Function.Bijective (higherInduced n f) := by
  let g := Topology.piSuccMap n f
  change Function.Bijective g ↔ Function.Bijective ((MulOpposite.op ∘ g) ∘ MulOpposite.unop)
  exact (MulOpposite.op_bijective.of_comp_iff' g).symm.trans
    (Function.Bijective.of_comp_iff _ MulOpposite.unop_bijective).symm

private def higherAt (n : ℕ) (f : C(X, Y)) (x : X) :
    Topology.PiSucc n x →* Topology.PiSucc n (f x) :=
  Topology.piSuccMap n ⟨f, rfl⟩

private theorem higherAt_bijective_of_homotopy {f g : C(X, Y)} (h : f.Homotopic g)
    (n : ℕ) (x : X) (hf : Function.Bijective (higherAt n f x)) :
    Function.Bijective (higherAt n g x) := by
  obtain ⟨H⟩ := h
  obtain ⟨e, _, he⟩ := P202.Topology.higherUnbasedHomotopy n X Y f g H x
  have hb := e.bijective.comp ((higher_bijective_iff ⟨f, rfl⟩ n).mp hf)
  change Function.Bijective (e.toMonoidHom.comp (higherInduced n ⟨f, rfl⟩)) at hb
  rw [he] at hb
  exact (higher_bijective_iff ⟨g, rfl⟩ n).mpr hb

private theorem higherAt_comp (f : C(X, Y)) (g : C(Y, Z)) (n : ℕ) (x : X) :
    higherAt n (g.comp f) x = (higherAt n g (f x)).comp (higherAt n f x) :=
  piSuccMap_comp ⟨f, rfl⟩ ⟨g, rfl⟩ n

private theorem higherAt_id_bijective (n : ℕ) (x : X) :
    Function.Bijective (higherAt n (ContinuousMap.id X) x) := by
  change Function.Bijective (Topology.piSuccMap n (PointedMap.id x))
  rw [piSuccMap_id]
  exact Function.bijective_id

private theorem higherAt_bijective_of_inverse
    {f : C(X, Y)} {g : C(Y, X)} (h : (g.comp f).Homotopic (ContinuousMap.id X))
    (k : (f.comp g).Homotopic (ContinuousMap.id Y)) (n : ℕ) (x : X) :
    Function.Bijective (higherAt n f x) := by
  have hgf := higherAt_bijective_of_homotopy h.symm n x (higherAt_id_bijective n x)
  have hfg := higherAt_bijective_of_homotopy k.symm n (f x) (higherAt_id_bijective n (f x))
  rw [higherAt_comp, MonoidHom.coe_comp] at hgf hfg
  exact hgf.of_comp_left hfg.injective.of_comp

variable {x : X} {y : Y}

private def appendLoop (p : Path x x) : C(Path x x, Path x x) :=
  ⟨fun a => a.trans p, Path.continuous_trans.comp (continuous_id.prodMk continuous_const)⟩

private def prependLoop (p : Path x x) : C(Path x x, Path x x) :=
  ⟨p.trans, Path.continuous_trans.comp (continuous_const.prodMk continuous_id)⟩

private theorem appendLoop_refl : (appendLoop (Path.refl x)).Homotopic (ContinuousMap.id _) :=
  ⟨⟨⟨fun z => Path.delayReflRight z.1 z.2, Path.continuous_delayReflRight⟩,
    Path.delayReflRight_zero, Path.delayReflRight_one⟩⟩

private theorem prependLoop_refl : (prependLoop (Path.refl x)).Homotopic (ContinuousMap.id _) :=
  ⟨⟨⟨fun z => Path.delayReflLeft z.1 z.2, Path.continuous_delayReflLeft⟩,
    Path.delayReflLeft_zero, Path.delayReflLeft_one⟩⟩

private theorem appendLoop_homotopic {p q : Path x x} (H : p.Homotopy q) :
    (appendLoop p).Homotopic (appendLoop q) := by
  have hc : Continuous H.eval := Path.continuous_uncurry_iff.mp H.continuous
  exact ⟨⟨⟨fun z => z.2.trans (H.eval z.1),
    Path.continuous_trans.comp (continuous_snd.prodMk (hc.comp continuous_fst))⟩,
    fun a => congrArg a.trans H.eval_zero, fun a => congrArg a.trans H.eval_one⟩⟩

private theorem appendLoop_assoc (p q : Path x x) :
    ((appendLoop q).comp (appendLoop p)).Homotopic (appendLoop (p.trans q)) := by
  let r : I → I := fun t =>
    ⟨Path.Homotopy.transAssocReparamAux t, Path.Homotopy.transAssocReparamAux_mem_I t⟩
  have hr : Continuous r := Path.Homotopy.continuous_transAssocReparamAux.subtype_mk _
  let H (a : Path x x) := Path.Homotopy.reparam (a.trans (p.trans q)) r hr
    (Subtype.ext Path.Homotopy.transAssocReparamAux_zero)
    (Subtype.ext Path.Homotopy.transAssocReparamAux_one)
  apply ContinuousMap.Homotopic.symm
  refine ⟨⟨⟨fun z => (H z.2).eval z.1, ?_⟩, fun a => (H a).eval_zero, ?_⟩⟩
  · apply Path.continuous_uncurry_iff.mp
    let t : (I × Path x x) × I → I := fun z =>
      ⟨((σ z.1.1 : I) : ℝ) * (z.2 : ℝ) + (z.1.1 : ℝ) * (r z.2 : ℝ),
        show ((σ z.1.1 : I) : ℝ) • (z.2 : ℝ) + (z.1.1 : ℝ) • (r z.2 : ℝ) ∈ I from
          convex_Icc _ _ z.2.2 (r z.2).2 (by unit_interval) (by unit_interval) (by simp)⟩
    have ht : Continuous t := by
      apply Continuous.subtype_mk
      change Continuous (fun z : (I × Path x x) × I =>
        ((σ z.1.1 : I) : ℝ) * (z.2 : ℝ) + (z.1.1 : ℝ) * (r z.2 : ℝ))
      fun_prop
    change Continuous (fun z : (I × Path x x) × I => (z.1.2.trans (p.trans q)) (t z))
    exact ((appendLoop (p.trans q)).continuous.comp (continuous_snd.comp continuous_fst)).eval ht
  · intro a
    exact (H a).eval_one.trans (Path.Homotopy.trans_assoc_reparam a p q).symm

private theorem appendLoop_inverse (p : Path x x) :
    ((appendLoop p.symm).comp (appendLoop p)).Homotopic (ContinuousMap.id _) :=
  (appendLoop_assoc p p.symm).trans
    ((appendLoop_homotopic (Path.Homotopy.reflTransSymm p).symm).trans appendLoop_refl)

private theorem appendLoop_higher_bijective (p a : Path x x) (n : ℕ) :
    Function.Bijective (higherAt n (appendLoop p) a) :=
  higherAt_bijective_of_inverse (appendLoop_inverse p)
    (by simpa only [Path.symm_symm] using appendLoop_inverse p.symm) n a

private theorem loopMap_append (f : Topology.BasedMap x y) (p : Path x x) :
    (Topology.loopMap f).map.comp (appendLoop p) =
      (appendLoop ((Topology.loopMap f).map p)).comp (Topology.loopMap f).map := by
  ext a t
  change f.map ((a.trans p) t) =
    (((Topology.loopMap f).map a).trans ((Topology.loopMap f).map p)) t
  simp only [Path.trans_apply]
  split_ifs <;> rfl

/-- Delooping gives the homotopy-group comparison at the constant loop.
Translations by loops transport it to all basepoints of the loop space. -/
private theorem loopMap_weak (f : Topology.BasedMap x y)
    (hf : Topology.IsWeakEquivalence f.map) :
    Topology.IsWeakEquivalence (Topology.loopMap f).map := by
  rcases f with ⟨f, rfl⟩
  let f₀ : Topology.BasedMap x (f x) := ⟨f, rfl⟩
  let g := (Topology.loopMap f₀).map
  refine ⟨?_, ?_⟩
  · have h := (hf.2 0 x).comp (zeroAdjunctionIso x).bijective
    change Function.Bijective (fun a => Topology.piSuccMap 0 f₀ (zeroAdjunctionIso x a)) at h
    simp only [← zeroAdjunction_natural f₀] at h
    exact h.of_comp_left (zeroAdjunctionIso (f x)).injective
  · intro n p
    change Function.Bijective (higherAt n g p)
    have h₀ : Function.Bijective (higherAt n g (Path.refl x)) := by
      have h := (hf.2 (n + 1) x).comp (positiveAdjunctionIso x n).bijective
      change Function.Bijective ((Topology.piSuccMap (n + 1) f₀).comp
        (positiveAdjunctionIso x n).toMonoidHom) at h
      rw [← positiveAdjunction_natural f₀ n, MonoidHom.coe_comp] at h
      exact h.of_comp_left (positiveAdjunctionIso (f x) n).injective
    have h : Function.Bijective (higherAt n (g.comp (appendLoop p)) (Path.refl x)) := by
      rw [loopMap_append, higherAt_comp, MonoidHom.coe_comp]
      exact (appendLoop_higher_bijective _ _ _).comp h₀
    rw [higherAt_comp, MonoidHom.coe_comp] at h
    have hp := (Function.Bijective.of_comp_iff _
      (appendLoop_higher_bijective p (Path.refl x) n)).mp h
    have hu := higherAt_bijective_of_homotopy (prependLoop_refl (x := x)).symm n p
      (higherAt_id_bijective n p)
    have hh : Function.Bijective (higherAt n (g.comp (prependLoop (Path.refl x))) p) := by
      rw [higherAt_comp, MonoidHom.coe_comp]
      exact hp.comp hu
    have homotopy : (g.comp (prependLoop (Path.refl x))).Homotopic g := by
      simpa only [ContinuousMap.comp_id] using (ContinuousMap.Homotopic.refl g).comp prependLoop_refl
    exact higherAt_bijective_of_homotopy homotopy n p hh

end LoopComparison

section Comparison

variable {P H : Type u} [Category.{v} P] [Preadditive P] [HasFiniteBiproducts P]
  [Category.{v} H] [Preadditive H] [HasFiniteBiproducts H]
  {A : ExactStructure P} {B : ExactStructure H} {F : P ⥤ H} [F.Full] [F.Faithful]

/-- The canonical maps of Q-classifying spaces and K-spaces are weak equivalences
under the short-resolution hypotheses. -/
theorem shortResolutionComparison_maps (hF : A.IsExactFunctor B F)
    (hR : ReflectsConflations hF) (hExt : ClosedUnderExtensions B F)
    (hSub : ClosedUnderAdmissibleSubobjects B F) (hRes : HasShortResolutions B F) :
    Topology.IsWeakEquivalence (QuillenKSpace.bqMap hF).map ∧
      Topology.IsWeakEquivalence (QuillenKSpace.spaceMap hF).map := by
  let incl := imageInclusion (F := F) (B := B)
  have hf : Topology.IsWeakEquivalence (classifyingMap (toImage hF)) :=
    QuillenA.costructuredArrowCriterion (toImage hF) (leftContractible hF hR hSub)
  have hg : Topology.IsWeakEquivalence (classifyingMap incl) :=
    QuillenA.structuredArrowCriterion incl (rightContractible hExt hSub hRes)
  have hcomp : Topology.IsWeakEquivalence (classifyingMap (toImage hF ⋙ incl)) := by
    rw [classifyingMap_comp]
    exact (Topology.whiteheadCompatibility _).2
      (P202.Topology.weakHomotopyEquivalence_comp _ _
        ((Topology.whiteheadCompatibility _).1 hf) ((Topology.whiteheadCompatibility _).1 hg))
  have hq : Topology.IsWeakEquivalence (classifyingMap (QuillenCategory.map hF)) := hcomp
  have h : Topology.IsWeakEquivalence (QuillenKSpace.bqMap hF).map :=
    weak_of_homotopic (Topology.classifyingNatTrans (QuillenKSpace.pointedQIso hF).hom) hq
  exact ⟨h, loopMap_weak (QuillenKSpace.bqMap hF) h⟩

end Comparison

theorem shortResolutionComparison : ShortResolutionComparison.{u,v} := by
  intro P H _ _ _ _ _ _ A B F _ _ hF hR hExt hSub hRes
  exact ⟨QuillenKSpace.exactMaps hF, shortResolutionComparison_maps hF hR hExt hSub hRes⟩

end KTheoryFoundations.Resolution
