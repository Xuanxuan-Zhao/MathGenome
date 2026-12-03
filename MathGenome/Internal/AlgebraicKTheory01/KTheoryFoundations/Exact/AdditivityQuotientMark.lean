import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.AdditivityQuotientMark
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.AdditivitySourceMark
import Batteries.Tactic.OpenPrivate

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

namespace KTheoryFoundations.AdditivityQuotientMark

noncomputable section

abbrev MonoQuotient := @QuotientMarkData.MonoQuotient
abbrev Normalized := @QuotientMarkData.Normalized

open ExtensionCategoryData (Extensions source middle quotient termwise)
open QuillenCategory

open private s m q f g sMap mMap qMap commLeft commRight rowHom row_ext
  kernel_pullback mixed_pushout row_left_pushout identity_zero_row zero_identity_row row_iso
  monoSpan epi_normalized eq_induced nerve_homotopy from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.AdditivitySourceMark
open private admissible_mono_of_iso admissible_epi_of_iso epiSpan_comp from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.QuillenCategory

section Rows

variable {E : Type*} [Category* E] [Preadditive E] [HasFiniteBiproducts E]
  {A : ExactStructure E} [HasFiniteBiproducts (Extensions A)]
  {T : ExactStructure (Extensions A)}
  (hT : ∀ S, T.IsConflation S ↔ termwise A S)

include hT

/-- Pull an extension back along a deflation of its quotient term. -/
private theorem pullRowEpi (X : Extensions A) {Q : E} {p : Q ⟶ q X}
    (hp : A.AdmissibleEpi p) :
    ∃ (D : Extensions A) (r : D ⟶ X) (e : q D ≅ Q),
      IsIso (sMap r) ∧ qMap r = e.hom ≫ p ∧
      IsPullback (mMap r) (g D) (g X) (qMap r) ∧ T.AdmissibleEpi r := by
  obtain ⟨B, b, c, sq, hc⟩ := A.admissibleEpi_pullback (A.admissibleEpi_g X.property) p
  let d := sq.lift (f X) 0 (by simp [X.obj.zero])
  have wd : d ≫ c = 0 := sq.lift_snd _ _ _
  have hd := A.conflation_of_isKernel (S := ShortComplex.mk d c wd) hc
    (kernel_pullback (A.fIsKernel X.property) sq)
  let D : Extensions A := ⟨ShortComplex.mk d c wd, hd⟩
  let r : D ⟶ X := rowHom (𝟙 _) b p
    (by change d ≫ b = 𝟙 _ ≫ f X; rw [Category.id_comp]; exact sq.lift_fst _ _ _) sq.w
  obtain ⟨K, k, wk, hk⟩ := hp
  let l := sq.flip.lift k 0 (by simp [wk])
  have wl : l ≫ b = 0 := sq.flip.lift_snd _ _ _
  have hl := A.conflation_of_isKernel (S := ShortComplex.mk l b wl)
    (A.admissibleEpi_of_isPullback (A.admissibleEpi_g hk) sq.flip)
    (kernel_pullback (A.fIsKernel hk) sq.flip)
  let K' : Extensions A :=
    ⟨ShortComplex.mk (0 : (0 : E) ⟶ K) (𝟙 K) (by simp), zero_identity_row K⟩
  let u : K' ⟶ D := rowHom 0 l k
    (by change 0 ≫ l = 0 ≫ d; simp)
    (by change l ≫ c = 𝟙 _ ≫ k; rw [Category.id_comp]; exact sq.flip.lift_fst _ _ _)
  have w : u ≫ r = 0 := row_ext (by change 0 ≫ 𝟙 _ = 0; simp) wl wk
  exact ⟨D, r, Iso.refl Q, by change IsIso (𝟙 _); infer_instance,
    (Category.id_comp _).symm, sq,
    ⟨K', u, w, (hT _).2 ⟨zero_identity_row (s X), hl, hk⟩⟩⟩

/-- Changing the source by a deflation while keeping the quotient up to
isomorphism gives a deflation of extensions. -/
private theorem rowEpiOfSource {P D : Extensions A} (t : P ⟶ D)
    (ht : A.AdmissibleEpi (sMap t)) (hq : IsIso (qMap t)) :
    T.AdmissibleEpi t := by
  have sq := row_left_pushout t hq
  have hm := (mixed_pushout A (A.admissibleMono_f P.property) ht sq).2
  obtain ⟨K, k, wk, hk⟩ := ht
  have w : (k ≫ f P) ≫ mMap t = 0 := by
    rw [Category.assoc, commLeft, ← Category.assoc, wk, zero_comp]
  have hc : IsColimit (CokernelCofork.ofπ (mMap t) w) := by
    let : Epi (mMap t) := A.epi_of_admissibleEpi hm
    apply CokernelCofork.IsColimit.ofπ' (mMap t) w
    intro W a ha
    let b := CokernelCofork.IsColimit.desc' (A.gIsCokernel hk) (f P ≫ a)
      (by simpa only [Category.assoc] using ha)
    exact ⟨sq.desc a b.1 b.2.symm, sq.inl_desc _ _ _⟩
  have hm' := A.conflation_of_isCokernel (S := ShortComplex.mk (k ≫ f P) (mMap t) w)
    (A.admissibleMono_comp (A.admissibleMono_f hk) (A.admissibleMono_f P.property)) hc
  let K' : Extensions A :=
    ⟨ShortComplex.mk (𝟙 K) (0 : K ⟶ (0 : E)) (by simp), identity_zero_row K⟩
  let u : K' ⟶ P := rowHom k (k ≫ f P) 0
    (by change 𝟙 _ ≫ (k ≫ f P) = k ≫ f P; simp)
    (by change (k ≫ f P) ≫ g P = 0 ≫ 0; simp [P.obj.zero])
  have wu : u ≫ t = 0 := row_ext wk w (by change 0 ≫ qMap t = 0; simp)
  refine ⟨K', u, wu, (hT _).2 ⟨hk, hm', ?_⟩⟩
  let S := ShortComplex.mk (0 : (0 : E) ⟶ q P) (qMap t) (by simp)
  refine A.conflation_of_iso (S := ShortComplex.mk (0 : (0 : E) ⟶ q P) (𝟙 (q P)) (by simp))
    (T := S)
    (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (asIso (qMap t))
      (by simp [S]) (by simp [S])) (zero_identity_row (q P))

omit hT [HasFiniteBiproducts (Extensions A)] in
private theorem liftToRowPullback {P D X : Extensions A} (r : D ⟶ X)
    (hs : IsIso (sMap r)) (sq : IsPullback (mMap r) (g D) (g X) (qMap r))
    (a : P ⟶ X) (c : q P ⟶ q D) (hc : c ≫ qMap r = qMap a) :
    ∃ t : P ⟶ D, t ≫ r = a ∧ qMap t = c := by
  let b := sq.lift (mMap a) (g P ≫ c) (by rw [commRight, Category.assoc, hc])
  let k := sMap a ≫ inv (sMap r)
  have hk : k ≫ sMap r = sMap a := by simp [k]
  have h₁ : f P ≫ b = k ≫ f D := by
    apply sq.hom_ext
    · rw [Category.assoc, sq.lift_fst, commLeft, Category.assoc, commLeft, ← Category.assoc, hk]
    · rw [Category.assoc, sq.lift_snd, ← Category.assoc, P.obj.zero, zero_comp,
        Category.assoc, D.obj.zero, comp_zero]
  let t : P ⟶ D := rowHom k b c h₁ (sq.lift_snd _ _ _)
  exact ⟨t, row_ext hk (sq.lift_fst _ _ _) hc, rfl⟩

omit hT [HasFiniteBiproducts (Extensions A)] in
private theorem rowPullback_hom_ext {P D X : Extensions A} {r : D ⟶ X}
    (hs : IsIso (sMap r)) (sq : IsPullback (mMap r) (g D) (g X) (qMap r))
    {a b : P ⟶ D} (h : a ≫ r = b ≫ r) (hq : qMap a = qMap b) : a = b := by
  apply row_ext
  · exact (cancel_mono (sMap r)).1 (congrArg (fun z => sMap z) h)
  · apply sq.hom_ext
    · exact congrArg (fun z => mMap z) h
    · rw [commRight, commRight, hq]
  · exact hq

end Rows

section Spans

variable {E : Type*} [Category* E] [Preadditive E] [HasFiniteBiproducts E]
  {A : ExactStructure E}

private theorem precompEpiSpan {X D Y : QuillenCategory A}
    {r : D.obj ⟶ X.obj} (hr : A.AdmissibleEpi r) (P : Span A D.obj Y.obj) :
    ofSpan (epiSpan hr) ≫ ofSpan P =
      ofSpan (X := X) (Y := Y)
        ⟨P.apex, P.l ≫ r, P.r, A.admissibleEpi_comp P.wl hr, P.wr⟩ := by
  rw [comp_of_pullback (epiSpan hr) P (IsPullback.of_id_snd (f := P.l))]
  exact ofSpan_eq_iff.mpr ⟨Iso.refl _, by simp [spanOfPullback, epiSpan],
    by simp [spanOfPullback]⟩

private theorem postcompMonoSpan {X Y Z : QuillenCategory A}
    (P : Span A X.obj Y.obj) {i : Y.obj ⟶ Z.obj} (hi : A.AdmissibleMono i) :
    ofSpan P ≫ ofSpan (monoSpan hi) =
      ofSpan (X := X) (Y := Z)
        ⟨P.apex, P.l, P.r ≫ i, P.wl, A.admissibleMono_comp P.wr hi⟩ := by
  rw [comp_of_pullback P (monoSpan hi) (IsPullback.of_id_fst (f := P.r))]
  exact ofSpan_eq_iff.mpr ⟨Iso.refl _, by simp [spanOfPullback],
    by simp [spanOfPullback, monoSpan]⟩

private theorem mapEpiSpan {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C]
    {B : ExactStructure C} {F : C ⥤ E} (hF : B.IsExactFunctor A F)
    {X Y : QuillenCategory B} {r : Y.obj ⟶ X.obj} (hr : B.AdmissibleEpi r) :
    (map hF).map (ofSpan (epiSpan hr)) = ofSpan (epiSpan (hF.map_admissibleEpi hr)) := by
  rw [map_ofSpan]
  exact ofSpan_eq_iff.mpr ⟨Iso.refl _, by simp [mapSpan, epiSpan], by simp [mapSpan, epiSpan]⟩

end Spans

section Reflection

variable {E : Type*} [Category* E] [Preadditive E] [HasFiniteBiproducts E]
  {A : ExactStructure E} [HasFiniteBiproducts (Extensions A)]
  {T : ExactStructure (Extensions A)}
  (hT : ∀ S, T.IsConflation S ↔ termwise A S)
  (hs : T.IsExactFunctor A (source A)) (hq : T.IsExactFunctor A (quotient A))

include hT hs in
set_option backward.isDefEq.respectTransparency false in
/-- Factoring across the pullback leaves the right leg of the span unchanged.
The quotient mark forces the quotient component of the new left leg. -/
private theorem liftQuotientSpan {X D Y : QuillenCategory T} {N : E}
    {r : D.obj ⟶ X.obj} (hr : T.AdmissibleEpi r) (hsr : IsIso (sMap r))
    (sq : IsPullback (mMap r) (g D.obj) (g X.obj) (qMap r))
    {i : q D.obj ⟶ N} (hi : A.AdmissibleMono i)
    {j : q Y.obj ⟶ N} (hj : A.AdmissibleMono j)
    (P : Span T X.obj Y.obj)
    (hP : ofSpan (X := (map hq).obj X) (Y := (map hq).obj Y) (mapSpan hq P) ≫
        ofSpan (Y := ⟨N⟩) (monoSpan hj) =
      ofSpan (X := (map hq).obj X) (Y := ⟨N⟩)
        ⟨q D.obj, qMap r, i, hq.map_admissibleEpi hr, hi⟩) :
    ∃! d : D ⟶ Y, ofSpan (epiSpan hr) ≫ d = ofSpan P ∧
      (map hq).map d ≫ ofSpan (Y := ⟨N⟩) (monoSpan hj) =
        ofSpan (X := (map hq).obj D) (monoSpan hi) := by
  erw [postcompMonoSpan] at hP
  obtain ⟨e₀, hel, her⟩ := ofSpan_eq_iff.mp hP
  let e : q P.apex ≅ q D.obj := e₀
  change e.hom ≫ qMap r = qMap P.l at hel
  change e.hom ≫ i = qMap P.r ≫ j at her
  obtain ⟨t, ht, hqt⟩ := liftToRowPullback r hsr sq P.l e.hom hel
  have hst : A.AdmissibleEpi (sMap t) := by
    have h := congrArg (fun a => sMap a) ht
    change sMap t ≫ sMap r = sMap P.l at h
    let es := @asIso E _ _ _ (sMap r) hsr
    change sMap t ≫ es.hom = sMap P.l at h
    exact A.admissibleEpi_of_iso (hs.map_admissibleEpi P.wl) (Iso.refl _)
      es.symm (by
        change 𝟙 _ ≫ sMap t = sMap P.l ≫ es.inv
        rw [Category.id_comp, ← h, Category.assoc, es.hom_inv_id, Category.comp_id])
  have htEpi := rowEpiOfSource hT t hst (by rw [hqt]; exact e.isIso_hom)
  let R : Span T D.obj Y.obj := ⟨P.apex, t, P.r, htEpi, P.wr⟩
  refine ⟨ofSpan R, ⟨?_, ?_⟩, ?_⟩
  · rw [precompEpiSpan]
    exact ofSpan_eq_iff.mpr ⟨Iso.refl _, by simpa [R] using ht.symm, by simp [R]⟩
  · erw [map_ofSpan, postcompMonoSpan]
    apply ofSpan_eq_iff.mpr
    refine ⟨e, ?_, her⟩
    change e.hom ≫ 𝟙 _ = qMap t
    rw [Category.comp_id, hqt]
  · intro d hd
    obtain ⟨V, rfl⟩ := exists_span d
    erw [precompEpiSpan] at hd
    erw [map_ofSpan, postcompMonoSpan] at hd
    obtain ⟨a₀, hal, har⟩ := ofSpan_eq_iff.mp hd.1
    obtain ⟨b₀, hbl, hbr⟩ := ofSpan_eq_iff.mp hd.2
    let a : V.apex ≅ P.apex := a₀
    let b : q V.apex ≅ q D.obj := b₀
    change a.hom ≫ P.l = V.l ≫ r at hal
    change a.hom ≫ P.r = V.r at har
    have hb : b.hom = qMap V.l := by
      change b.hom ≫ 𝟙 _ = qMap V.l at hbl
      rwa [Category.comp_id] at hbl
    change b.hom ≫ i = qMap V.r ≫ j at hbr
    have hq' : qMap (a.hom ≫ t) = qMap V.l := by
      have hm : Mono i := A.mono_of_admissibleMono hi
      apply (cancel_mono i).1
      change (qMap a.hom ≫ qMap t) ≫ i = qMap V.l ≫ i
      erw [Category.assoc, hqt, her, ← Category.assoc, ← hb, hbr]
      exact congrArg (fun k => qMap k ≫ j) har
    have h' : a.hom ≫ t = V.l :=
      rowPullback_hom_ext hsr sq (by rw [Category.assoc, ht, hal]) hq'
    exact ofSpan_eq_iff.mpr ⟨a, h', har⟩

include hT in
set_option backward.isDefEq.respectTransparency false in
private theorem quotientUniversalArrow {M N : E}
    (X : SourceMarkData.Normalized (map hs) (map hq) M N) :
    HasInitial (StructuredArrow X (QuotientMarkData.inclusion (map hs) (map hq) M N)) := by
  classical
  let I := QuotientMarkData.inclusion (map hs) (map hq) M N
  obtain ⟨b, hb, hbX⟩ := X.property
  change X.obj.hom.1 = ofSpan (epiSpan hb) at hbX
  obtain ⟨U, hU⟩ := exists_span X.obj.hom.2
  obtain ⟨D, r, e, hsr, hqr, sq, hr⟩ := pullRowEpi hT X.obj.left.obj U.wl
  let es := @asIso E _ _ _ (sMap r) hsr
  let D' : QuillenCategory T := ⟨D⟩
  let η : X.obj.left ⟶ D' := ofSpan (epiSpan hr)
  let i : q D ⟶ N := e.hom ≫ U.r
  have hi := A.admissibleMono_comp (admissible_mono_of_iso e) U.wr
  let a : M ⟶ s D := b ≫ es.inv
  have ha : A.AdmissibleEpi a :=
    A.admissibleEpi_comp hb (admissible_epi_of_iso es.symm)
  let u : (map hs).obj D' ⟶ (⟨M⟩ : QuillenCategory A) := ofSpan (epiSpan ha)
  let v : (map hq).obj D' ⟶ (⟨N⟩ : QuillenCategory A) := ofSpan (monoSpan hi)
  have hηs : (map hs).map η ≫ u = X.obj.hom.1 := by
    change (map hs).map (ofSpan (epiSpan hr)) ≫ ofSpan (epiSpan ha) = _
    rw [mapEpiSpan]
    erw [epiSpan_comp, hbX]
    apply ofSpan_eq_iff.mpr
    refine ⟨Iso.refl _, ?_, by simp [epiSpan]⟩
    change 𝟙 _ ≫ b = (b ≫ es.inv) ≫ es.hom
    rw [Category.id_comp, Category.assoc, es.inv_hom_id]
    exact (Category.comp_id b).symm
  have hηq : (map hq).map η ≫ v =
      ofSpan (X := (map hq).obj X.obj.left) (Y := ⟨N⟩)
        ⟨q D, qMap r, i, hq.map_admissibleEpi hr, hi⟩ := by
    change (map hq).map (ofSpan (epiSpan hr)) ≫ ofSpan (monoSpan hi) = _
    rw [mapEpiSpan]
    erw [precompEpiSpan]
    apply ofSpan_eq_iff.mpr
    exact ⟨Iso.refl _, by change 𝟙 _ ≫ qMap r = 𝟙 _ ≫ qMap r; rfl,
      Category.id_comp i⟩
  have hηqX : (map hq).map η ≫ v = X.obj.hom.2 :=
    hηq.trans ((ofSpan_eq_iff.mpr ⟨e, hqr.symm, rfl⟩).trans hU)
  let : IsIso ((map hs).map η) := by
    change IsIso ((map hs).map (ofSpan (epiSpan hr) : X.obj.left ⟶ D'))
    rw [mapEpiSpan]
    have he : (ofSpan (epiSpan (hs.map_admissibleEpi hr)) :
        (map hs).obj X.obj.left ⟶ (map hs).obj D') =
          (ofIso es.symm).hom :=
      ofSpan_eq_iff.mpr ⟨es, Category.comp_id _, es.hom_inv_id⟩
    erw [he]
    infer_instance
  let DX : SourceMarkData.Marked (map hs) (map hq) M N :=
    CostructuredArrow.mk (Y := D') (u, v)
  let D₁ : SourceMarkData.Normalized (map hs) (map hq) M N := ⟨DX, ⟨a, ha, rfl⟩⟩
  let D₂ : Normalized (map hs) (map hq) M N := ⟨D₁, ⟨i, hi, rfl⟩⟩
  let η' : X ⟶ I.obj D₂ := ObjectProperty.homMk
    (CostructuredArrow.homMk η (Prod.ext hηs hηqX))
  let Z : StructuredArrow X I := StructuredArrow.mk (Y := D₂) η'
  have factor (Y : StructuredArrow X I) : ∃! z : Z ⟶ Y, True := by
    obtain ⟨j, hj, hjY⟩ := Y.right.property
    change Y.right.obj.obj.hom.2 = ofSpan (monoSpan hj) at hjY
    obtain ⟨P, hP⟩ := exists_span Y.hom.hom.left
    have hy : (map hq).map (ofSpan P) ≫ ofSpan (monoSpan hj) = (map hq).map η ≫ v := by
      rw [hP, ← hjY, hηqX]
      exact congrArg Prod.snd (CostructuredArrow.w Y.hom.hom)
    rw [map_ofSpan, hηq] at hy
    obtain ⟨d, hd, hu⟩ := liftQuotientSpan hT hs hq hr hsr sq hi hj P hy
    have hd₁ : η ≫ d = Y.hom.hom.left := hd.1.trans hP
    have hd₂ : (map hs).map d ≫ Y.right.obj.obj.hom.1 = u := by
      apply (cancel_epi ((map hs).map η)).1
      rw [← Category.assoc, ← Functor.map_comp, hd₁, hηs]
      exact congrArg Prod.fst (CostructuredArrow.w Y.hom.hom)
    have hd₃ : (map hq).map d ≫ Y.right.obj.obj.hom.2 = v := by
      rw [hjY]
      exact hd.2
    let hd' : D₂ ⟶ Y.right := ObjectProperty.homMk (ObjectProperty.homMk
      (CostructuredArrow.homMk d (Prod.ext hd₂ hd₃)))
    let F : Z ⟶ Y := StructuredArrow.homMk hd' (by
      apply (SourceMarkData.inclusion (map hs) (map hq) M N).map_injective
      apply CostructuredArrow.hom_ext
      exact hd₁)
    refine ⟨F, trivial, ?_⟩
    intro z _
    have hz₁ : η ≫ z.right.hom.hom.left = Y.hom.hom.left :=
      congrArg (fun k => k.hom.left) (StructuredArrow.w z)
    have hz₂ : (map hq).map z.right.hom.hom.left ≫ Y.right.obj.obj.hom.2 = v :=
      congrArg Prod.snd (CostructuredArrow.w z.right.hom.hom)
    apply StructuredArrow.hom_ext
    apply I.map_injective
    apply (SourceMarkData.inclusion (map hs) (map hq) M N).map_injective
    apply CostructuredArrow.hom_ext
    change z.right.hom.hom.left = d
    exact hu _ ⟨hz₁.trans hP.symm, by rw [← hjY]; exact hz₂⟩
  let unique (Y : StructuredArrow X I) : Unique (Z ⟶ Y) :=
    ⟨⟨(factor Y).choose⟩, fun z => (factor Y).choose_spec.2 z trivial⟩
  let := unique
  exact (IsInitial.ofUnique Z).hasInitial

end Reflection

/-- Pullback of the extension defines the second reflection of marked categories. -/
theorem quotient_reflection : Specs.C05QuotientMark.QuotientReflection := by
  intro E _ _ _ A _ T hT hs hq Qs Qq hQs hQq M N
  have eS := eq_induced hQs
  have eQ := eq_induced hQq
  subst Qs
  subst Qq
  let I := QuotientMarkData.inclusion (map hs) (map hq) M N
  let : ∀ X, HasInitial (StructuredArrow X I) := quotientUniversalArrow hT hs hq
  exact ⟨leftAdjointOfStructuredArrowInitials I, ⟨adjunctionOfStructuredArrowInitials I⟩⟩

/-- The unit and counit of the second reflection act on the nerves. -/
theorem quotient_nerve_equivalence : Specs.C05QuotientMark.QuotientNerveEquivalence := by
  intro E _ _ _ A _ T hT hs hq Qs Qq hQs hQq M N
  obtain ⟨L, ⟨adj⟩⟩ := quotient_reflection hT hQs hQq M N
  exact ⟨L, ⟨nerve_homotopy adj.unit⟩, ⟨nerve_homotopy adj.counit⟩⟩

section Initial

variable {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C]

private theorem epiToZero (B : ExactStructure C) {Z : C} (hz : IsZero Z) (X : C) :
    B.AdmissibleEpi (0 : X ⟶ Z) := by
  refine ⟨X, 𝟙 X, by simp, B.split_isConflation ?_⟩
  exact ⟨{ r := 𝟙 X, s := 0, f_r := by simp, s_g := hz.eq_of_tgt _ _, id := by simp }⟩

variable {E : Type*} [Category* E] [Preadditive E] [HasFiniteBiproducts E]
  {A : ExactStructure E} [HasFiniteBiproducts (Extensions A)]
  {T : ExactStructure (Extensions A)}
  (hT : ∀ S, T.IsConflation S ↔ termwise A S)
  (hs : T.IsExactFunctor A (source A)) (hq : T.IsExactFunctor A (quotient A))

private abbrev sourceRow (Y : E) : Extensions A :=
  ⟨ShortComplex.mk (𝟙 Y) (0 : Y ⟶ (0 : E)) (by simp), identity_zero_row Y⟩

private abbrev sourceInclusion (Y : Extensions A) : sourceRow (s Y) ⟶ Y :=
  rowHom (𝟙 (s Y)) (f Y) 0
    (by change 𝟙 _ ≫ f Y = 𝟙 _ ≫ f Y; rfl)
    (by change f Y ≫ g Y = 0 ≫ 0; simp [Y.obj.zero])

include hT in
private theorem sourceInclusion_admissible (Y : Extensions A) :
    T.AdmissibleMono (sourceInclusion Y) := by
  let Q : Extensions A :=
    ⟨ShortComplex.mk (0 : (0 : E) ⟶ q Y) (𝟙 (q Y)) (by simp), zero_identity_row (q Y)⟩
  let b : Y ⟶ Q := rowHom 0 (g Y) (𝟙 (q Y))
    (by change f Y ≫ g Y = 0 ≫ 0; simp [Y.obj.zero])
    (by change g Y ≫ 𝟙 _ = g Y ≫ 𝟙 _; rfl)
  have w : sourceInclusion Y ≫ b = 0 := row_ext
    (by change (𝟙 (s Y)) ≫ (0 : s Y ⟶ (0 : E)) = 0; simp) Y.obj.zero (by change 0 ≫ 𝟙 _ = 0; simp)
  exact ⟨Q, b, w, (hT _).2 ⟨identity_zero_row (s Y), Y.property, zero_identity_row (q Y)⟩⟩

omit [HasFiniteBiproducts (Extensions A)] in
set_option backward.isDefEq.respectTransparency false in
private theorem sourceInclusion_factor {P Y : Extensions A} (a : P ⟶ Y)
    (hs : IsIso (sMap a)) (hq : IsZero (q P)) :
    ∃ e : P ≅ sourceRow (s Y), e.hom ≫ sourceInclusion Y = a := by
  have hq₀ : qMap a = 0 := hq.eq_of_src _ _
  let b := KernelFork.IsLimit.lift' (A.fIsKernel Y.property) (mMap a)
    (by rw [commRight, hq₀, comp_zero])
  have h₁ : f P ≫ b.1 = sMap a ≫ 𝟙 (s Y) := by
    have hm : Mono (f Y) := A.mono_of_admissibleMono (A.admissibleMono_f Y.property)
    apply (cancel_mono (f Y)).1
    have hb : b.1 ≫ f Y = mMap a := b.2
    rw [Category.assoc, hb, commLeft, Category.comp_id]
  let k : P ⟶ sourceRow (s Y) := rowHom a.hom.τ₁ b.1 0 h₁
    (by change b.1 ≫ 0 = g P ≫ 0; simp)
  have hi : IsIso k := row_iso k hs (by
    change IsIso (0 : q P ⟶ (0 : E))
    rw [← hq.eq_of_src hq.isoZero.hom 0]
    infer_instance)
  exact ⟨asIso k, row_ext (by change sMap a ≫ 𝟙 _ = sMap a; simp)
    b.2 (by change 0 ≫ 0 = qMap a; simp [hq₀])⟩

include hT in
set_option backward.isDefEq.respectTransparency false in
private theorem zeroExtensionInitial (M N : E) :
    ∃ Z : Normalized (map hs) (map hq) M N, IsZero Z.obj.obj.left.obj ∧ Nonempty (IsInitial Z) := by
  let O : Extensions A := sourceRow (0 : E)
  have ho : IsZero O := (IsZero.iff_id_eq_zero O).2 (row_ext
    (by change 𝟙 (0 : E) = 0; simp) (by change 𝟙 (0 : E) = 0; simp)
    (by change 𝟙 (0 : E) = 0; simp))
  let O' : QuillenCategory T := ⟨O⟩
  have hM : A.AdmissibleEpi (0 : M ⟶ (0 : E)) :=
    A.admissibleEpi_g (identity_zero_row M)
  have hN : A.AdmissibleMono (0 : (0 : E) ⟶ N) :=
    A.admissibleMono_f (zero_identity_row N)
  let Z₀ : SourceMarkData.Marked (map hs) (map hq) M N :=
    CostructuredArrow.mk (Y := O') (ofSpan (epiSpan hM), ofSpan (monoSpan hN))
  let Z₁ : SourceMarkData.Normalized (map hs) (map hq) M N := ⟨Z₀, ⟨0, hM, rfl⟩⟩
  let Z : Normalized (map hs) (map hq) M N := ⟨Z₁, ⟨0, hN, rfl⟩⟩
  refine ⟨Z, ho, ?_⟩
  have factor (Y : Normalized (map hs) (map hq) M N) : ∃! a : Z ⟶ Y, True := by
    let Y' := Y.obj.obj.left
    obtain ⟨b, hb, hbY⟩ := Y.obj.property
    obtain ⟨j, hj, hjY⟩ := Y.property
    change Y.obj.obj.hom.1 = ofSpan (epiSpan hb) at hbY
    change Y.obj.obj.hom.2 = ofSpan (monoSpan hj) at hjY
    let P : Span T O Y'.obj :=
      ⟨sourceRow (s Y'.obj), 0, sourceInclusion Y'.obj, epiToZero T ho _,
        sourceInclusion_admissible hT Y'.obj⟩
    have hP₁ : (map hs).map (ofSpan P : O' ⟶ Y') ≫ Y.obj.obj.hom.1 =
        ofSpan (X := (map hs).obj O') (Y := ⟨M⟩) (epiSpan hM) := by
      rw [hbY, map_ofSpan]
      have hleft : ofSpan (X := (map hs).obj O') (Y := (map hs).obj Y') (mapSpan hs P) =
          ofSpan (epiSpan (A.admissibleEpi_g (identity_zero_row (s Y'.obj)))) :=
        ofSpan_eq_iff.mpr ⟨Iso.refl _, by change 𝟙 (s Y'.obj) ≫ (0 : s Y'.obj ⟶ (0 : E)) = 0; simp,
          by change 𝟙 _ ≫ 𝟙 _ = 𝟙 _; simp⟩
      erw [hleft]
      erw [epiSpan_comp]
      exact ofSpan_eq_iff.mpr ⟨Iso.refl _, by change 𝟙 _ ≫ 0 = b ≫ 0; simp,
        by simp [epiSpan]⟩
    have hP₂ : (map hq).map (ofSpan P : O' ⟶ Y') ≫ Y.obj.obj.hom.2 =
        ofSpan (X := (map hq).obj O') (Y := ⟨N⟩) (monoSpan hN) := by
      erw [hjY, map_ofSpan, postcompMonoSpan]
      exact ofSpan_eq_iff.mpr ⟨Iso.refl _, by change 𝟙 (0 : E) ≫ 𝟙 (0 : E) = 0; simp,
        by change 𝟙 _ ≫ 0 = 0 ≫ j; simp⟩
    let a : Z ⟶ Y := ObjectProperty.homMk (ObjectProperty.homMk
      (CostructuredArrow.homMk (ofSpan P) (Prod.ext hP₁ hP₂)))
    refine ⟨a, trivial, ?_⟩
    intro d _
    obtain ⟨R, hR⟩ := exists_span d.hom.hom.left
    have hR₁ := congrArg Prod.fst (CostructuredArrow.w d.hom.hom)
    have hR₂ := congrArg Prod.snd (CostructuredArrow.w d.hom.hom)
    change (map hs).map d.hom.hom.left ≫ Y.obj.obj.hom.1 = ofSpan (epiSpan hM) at hR₁
    change (map hq).map d.hom.hom.left ≫ Y.obj.obj.hom.2 = ofSpan (monoSpan hN) at hR₂
    rw [← hR, hbY, map_ofSpan] at hR₁
    erw [← hR, hjY, map_ofSpan, postcompMonoSpan] at hR₂
    obtain ⟨eS, heS, _⟩ := epi_normalized (mapSpan hs R) hM hb hR₁
    obtain ⟨eQ, _, _⟩ := ofSpan_eq_iff.mp hR₂
    let eS' : s R.apex ≅ s Y'.obj := eS
    have hS : IsIso (sMap R.r) := by
      change eS'.hom = sMap R.r at heS
      rw [← heS]
      exact eS'.isIso_hom
    have hQ : IsZero (q R.apex) := (isZero_zero E).of_iso eQ
    obtain ⟨e, he⟩ := sourceInclusion_factor R.r hS hQ
    have hEq : ofSpan R = (ofSpan P : O' ⟶ Y') :=
      ofSpan_eq_iff.mpr ⟨e, ho.eq_of_tgt _ _, he⟩
    apply (QuotientMarkData.inclusion (map hs) (map hq) M N).map_injective
    apply (SourceMarkData.inclusion (map hs) (map hq) M N).map_injective
    apply CostructuredArrow.hom_ext
    exact hR.symm.trans hEq
  let unique (Y : Normalized (map hs) (map hq) M N) : Unique (Z ⟶ Y) :=
    ⟨⟨(factor Y).choose⟩, fun z => (factor Y).choose_spec.2 z trivial⟩
  let := unique
  exact ⟨IsInitial.ofUnique Z⟩

end Initial

/-- The zero extension with its two normalized marks is initial. -/
theorem zero_extension_initial : Specs.C05QuotientMark.ZeroExtensionInitial := by
  intro E _ _ _ A _ T hT hs hq Qs Qq hQs hQq M N
  have eS := eq_induced hQs
  have eQ := eq_induced hQq
  subst Qs
  subst Qq
  exact zeroExtensionInitial hT hs hq M N

end
end KTheoryFoundations.AdditivityQuotientMark
