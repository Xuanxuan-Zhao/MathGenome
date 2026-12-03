import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.QuillenWaldhausenFlagComparison
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.QuillenCategory
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.IntervalNerve
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.SConstruction
import Batteries.Tactic.OpenPrivate

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v u' v'

namespace KTheoryFoundations.QuillenWaldhausen

open Waldhausen
open Specs.C09Flags
open IntervalNerveSpec
open QuillenCategory hiding map

open private admissible_mono_of_iso comp_isoSpan isoSpan_comp
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.QuillenCategory

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
variable {A : ExactStructure E} {W : WaldhausenStructure E}

private theorem gluingIso {Z L R P Z' L' R' P' : E}
    {i : Z ⟶ L} {f : Z ⟶ R} {j : L ⟶ P} {k : R ⟶ P}
    {i' : Z' ⟶ L'} {f' : Z' ⟶ R'} {j' : L' ⟶ P'} {k' : R' ⟶ P'}
    (h : IsPushout i f j k) (h' : IsPushout i' f' j' k')
    (a : Z ≅ Z') (b : L ≅ L') (c : R ≅ R')
    (hb : i ≫ b.hom = a.hom ≫ i') (hc : f ≫ c.hom = a.hom ≫ f') :
    IsIso (h.desc (b.hom ≫ j') (c.hom ≫ k') (by
      simpa only [← Category.assoc, hb, hc] using congrArg (fun t => a.hom ≫ t) h'.w)) := by
  have ht : IsPushout i f (b.hom ≫ j') (c.hom ≫ k') :=
    h'.of_iso' a b c (Iso.refl _) hb.symm hc.symm (by simp) (by simp)
  let e := h.isoIsPushout _ _ ht
  have he (w) : h.desc (b.hom ≫ j') (c.hom ≫ k') w = e.hom := by
    apply h.hom_ext
    · rw [h.inl_desc, h.inl_isoIsPushout_hom _ _ ht]
    · rw [h.inr_desc, h.inr_isoIsPushout_hom _ _ ht]
  rw [he]
  infer_instance

/-- An exact category as a Waldhausen category with isomorphisms as weak equivalences. -/
def exactWaldhausen (A : ExactStructure E) : WaldhausenStructure E where
  zero := A.zeroObject
  zeroIsZero := A.isZero_zeroObject
  cofibrations := Specs.C03.inflations A
  weakEquivalences := MorphismProperty.isomorphisms E
  cofibrations_comp := ⟨fun _ _ hi hj => A.admissibleMono_comp hi hj⟩
  weakEquivalences_comp := inferInstance
  isomorphisms_le_cofibrations := fun {_ _} f hf => by
    letI : IsIso f := hf
    exact admissible_mono_of_iso (A := A) (asIso f)
  isomorphisms_le_weakEquivalences := le_rfl
  cofibration_from_zero X f := by
    let S := ShortComplex.mk f (𝟙 X) (A.isZero_zeroObject.eq_of_src _ _)
    exact A.admissibleMono_f (A.conflation_of_isKernel (S := S) (A.admissibleEpi_id X)
      (KernelFork.IsLimit.ofMonoOfIsZero _ (inferInstanceAs (Mono (𝟙 X))) A.isZero_zeroObject))
  hasPushout i f hi := A.hasPushout hi f
  cofibration_of_isPushout sq hi := A.admissibleMono_of_isPushout hi sq
  gluing h h' a b c hb hc _ _ ha hbi hci := by
    letI : IsIso a := ha
    letI : IsIso b := hbi
    letI : IsIso c := hci
    exact gluingIso h h' (asIso a) (asIso b) (asIso c) hb hc

theorem exactWaldhausen_models (A : ExactStructure E) : Models A (exactWaldhausen A) :=
  ⟨rfl, rfl, rfl⟩

theorem waldhausenModel : WaldhausenModel.{u,v} := by
  intro E _ _ _ A
  exact ⟨exactWaldhausen A, exactWaldhausen_models A⟩

private theorem Models.isCofibration_iff (hW : Models A W) {X Y : E} (f : X ⟶ Y) :
    W.cofibrations f ↔ A.AdmissibleMono f := by
  rw [hW.2.1]
  rfl

private theorem Models.isWeakEquivalence_iff (hW : Models A W) {X Y : E} (f : X ⟶ Y) :
    W.weakEquivalences f ↔ IsIso f := by
  rw [hW.2.2]

/-- A chosen cokernel of an inclusion, retaining the quotient arrow. -/
private structure QuotientOf {L U : E} (a : L ⟶ U) (Y : E) where
  π : U ⟶ Y
  w : a ≫ π = 0
  isColimit : IsColimit (CokernelCofork.ofπ π w)

private def quotientOfPushout {L U Y Z : E} {a : L ⟶ U} {b : L ⟶ Z}
    {π : U ⟶ Y} {c : Z ⟶ Y} (hz : IsZero Z) (sq : IsPushout a b π c) :
    QuotientOf a Y := by
  have hb : b = 0 := hz.eq_of_tgt _ _
  have w : a ≫ π = 0 := sq.w.trans (by rw [hb, zero_comp])
  refine ⟨π, w, CokernelCofork.IsColimit.ofπ π w
    (fun t ht => sq.desc t 0 (ht.trans comp_zero.symm)) ?_ ?_⟩
  · intro T t ht
    exact sq.inl_desc _ _ _
  · intro T t ht f hf
    exact sq.hom_ext (hf.trans (sq.inl_desc _ _ _).symm) (hz.eq_of_src _ _)

section QuotientDiagrams

variable {N : ℕ} (X : S W N)

private abbrev entry (p : Ar N) := X.obj.obj p

/-- The two consecutive maps in a quotient diagram form a conflation. -/
private theorem entryConflation (hW : Models A W)
    {a b c : Fin (N + 1)} (h : a ≤ b) (k : b ≤ c) :
    ∃ w : X.obj.map (across h k) ≫ X.obj.map (down h k) = 0,
      A.IsConflation (ShortComplex.mk (X.obj.map (across h k)) (X.obj.map (down h k)) w) := by
  let Q := quotientOfPushout (diagonalIsZero X b) (X.property.2.2 a b c h k)
  let T := ShortComplex.mk (X.obj.map (across h k)) (X.obj.map (down h k)) Q.w
  exact ⟨Q.w, A.conflation_of_isCokernel (S := T)
    ((Models.isCofibration_iff hW _).mp (X.property.2.1 a b c h k)) Q.isColimit⟩

private theorem admissibleVertical (hW : Models A W)
    {a b c : Fin (N + 1)} (h : a ≤ b) (k : b ≤ c) :
    A.AdmissibleEpi (X.obj.map (down h k)) := by
  obtain ⟨w, hc⟩ := entryConflation X hW h k
  exact ⟨_, _, w, hc⟩

/-- Inverse images of subquotients are computed by the corresponding rectangle
of the flag diagram. Both horizontal inclusions have the same quotient. -/
private theorem entryPullback (hW : Models A W)
    {a b c d : Fin (N + 1)} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    IsPullback
      (X.obj.map (down hab hbc))
      (X.obj.map (across (hab.trans hbc) hcd))
      (X.obj.map (across hbc hcd))
      (X.obj.map (down hab (hbc.trans hcd))) := by
  obtain ⟨w₁, hc₁⟩ := entryConflation X hW (hab.trans hbc) hcd
  obtain ⟨w₂, hc₂⟩ := entryConflation X hW hbc hcd
  let i := X.obj.map (across (hab.trans hbc) hcd)
  let j := X.obj.map (across hbc hcd)
  let p := X.obj.map (down hab hbc)
  let q := X.obj.map (down hab (hbc.trans hcd))
  let r := X.obj.map (down (hab.trans hbc) hcd)
  let s := X.obj.map (down hbc hcd)
  have w : p ≫ j = i ≫ q := by simp [p, j, i, q, ← X.obj.map_comp]
  have hrs : q ≫ s = r := by simp [q, s, r, ← X.obj.map_comp]
  letI : Mono i := A.mono_of_admissibleMono (A.admissibleMono_f hc₁)
  letI : Mono j := A.mono_of_admissibleMono (A.admissibleMono_f hc₂)
  refine IsPullback.mk' w (fun _ _ _ _ hb => (cancel_mono i).mp hb) ?_
  intro T x y hxy
  have hyr : y ≫ r = 0 := by
    rw [← hrs, ← Category.assoc, ← hxy, Category.assoc]
    change x ≫ (X.obj.map (across hbc hcd) ≫ X.obj.map (down hbc hcd)) = 0
    rw [w₂, comp_zero]
  let l := KernelFork.IsLimit.lift' (A.fIsKernel hc₁) y hyr
  have hl : l.val ≫ i = y := l.property
  refine ⟨l.val, (cancel_mono j).mp ?_, hl⟩
  rw [Category.assoc, w, ← Category.assoc, hl, ← hxy]

end QuotientDiagrams

private theorem spanSquare {x y x' y' : QuillenCategory A}
    (S : Span A x.obj y.obj) (T : Span A x'.obj y'.obj)
    (ex : x.obj ≅ x'.obj) (ey : y.obj ≅ y'.obj) :
    ofSpan S ≫ (ofIso ey).hom = (ofIso ex).hom ≫ ofSpan T ↔
      ∃ e : S.apex ≅ T.apex,
        S.l ≫ ex.hom = e.hom ≫ T.l ∧ S.r ≫ ey.hom = e.hom ≫ T.r := by
  change ofSpan S ≫ ofSpan (isoSpan ey) = ofSpan (isoSpan ex) ≫ ofSpan T ↔ _
  rw [comp_isoSpan, isoSpan_comp, ofSpan_eq_iff]
  constructor
  · rintro ⟨e, h₁, h₂⟩
    exact ⟨e, (ex.eq_comp_inv.mp (by simpa only [Category.assoc] using h₁.symm)), h₂.symm⟩
  · rintro ⟨e, h₁, h₂⟩
    exact ⟨e, by simpa only [Category.assoc] using (ex.eq_comp_inv.mpr h₁).symm, h₂.symm⟩

@[simp]
private theorem ofIso_refl (X : QuillenCategory A) :
    (ofIso (Iso.refl X.obj)).hom = 𝟙 X := rfl

private theorem ofIso_trans {X Y Z : QuillenCategory A}
    (e : X.obj ≅ Y.obj) (f : Y.obj ≅ Z.obj) :
    (ofIso e).hom ≫ (ofIso f).hom = (ofIso (e.trans f)).hom := by
  change ofSpan (isoSpan e) ≫ ofSpan (isoSpan f) = ofSpan (isoSpan (e.trans f))
  rw [comp_isoSpan]
  exact ofSpan_eq_iff.mpr ⟨Iso.refl _, by simp [isoSpan], by simp [isoSpan]⟩

/-- The span of a nested pair of intervals in a quotient diagram. -/
def intervalSpan (hW : Models A W) {N : ℕ} (X : S W N)
    {c a b d : Fin (N + 1)} (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d) :
    Span A (entry X (interval a b hab)) (entry X (interval c d ((hca.trans hab).trans hbd))) :=
  ⟨entry X (interval c b (hca.trans hab)), X.obj.map (down hca hab),
    X.obj.map (across (hca.trans hab) hbd), admissibleVertical X hW hca hab,
    (Models.isCofibration_iff hW _).mp (X.property.2.1 _ _ _ (hca.trans hab) hbd)⟩

section Degree

variable (hW : Models A W) {n : SimplexCategory}

private def nestedSpan (X : S W (doubled n).len)
    {i j : Fin (n.len + 1)} (h : i ≤ j) :
    Span A (entry X (pairedEntry n i)) (entry X (pairedEntry n j)) :=
  intervalSpan hW X (leftEnd_antitone n h) (leftEnd_le_rightEnd n i i)
    (rightEnd_monotone n h)

private def quotientString (X : S W (doubled n).len) :
    Fin (n.len + 1) ⥤ QuillenCategory A where
  obj i := of A (entry X (pairedEntry n i))
  map f := ofSpan (nestedSpan hW X (leOfHom f))
  map_id i := by
    rw [id_eq_ofSpan]
    apply ofSpan_eq_iff.mpr
    refine ⟨Iso.refl _, ?_, ?_⟩ <;>
      change 𝟙 _ ≫ 𝟙 _ = X.obj.map (𝟙 _) <;> rw [X.obj.map_id, Category.id_comp]
  map_comp {i j k} f g := by
    let S := nestedSpan hW X (leOfHom f)
    let T := nestedSpan hW X (leOfHom g)
    change ofSpan _ = ofSpan S ≫ ofSpan T
    have pb : IsPullback
        (X.obj.map (down (leftEnd_antitone n (leOfHom g)) (leftEnd_le_rightEnd n j i)))
        (X.obj.map (across (leftEnd_le_rightEnd n k i) (rightEnd_monotone n (leOfHom f))))
        S.r T.l :=
      entryPullback X hW (leftEnd_antitone n (leOfHom g))
        (leftEnd_le_rightEnd n j i) (rightEnd_monotone n (leOfHom f))
    rw [comp_of_pullback S T pb]
    apply ofSpan_eq_iff.mpr
    refine ⟨Iso.refl _, ?_, ?_⟩
    · change 𝟙 _ ≫ (_ ≫ X.obj.map (spanLeft (leOfHom f))) =
        X.obj.map (spanLeft (leOfHom (f ≫ g)))
      rw [Category.id_comp, ← X.obj.map_comp]
      rfl
    · change 𝟙 _ ≫ (_ ≫ X.obj.map (spanRight (leOfHom g))) =
        X.obj.map (spanRight (leOfHom (f ≫ g)))
      rw [Category.id_comp, ← X.obj.map_comp]
      rfl

private def entryIso {X Y : wS W (doubled n).len} (f : X ⟶ Y) (p : Ar (doubled n).len) :
    entry X.obj p ≅ entry Y.obj p :=
  letI : IsIso (f.hom.hom.app p) := (Models.isWeakEquivalence_iff hW _).mp (f.property p)
  asIso (f.hom.hom.app p)

private def quotientStringIso {X Y : wS W (doubled n).len} (f : X ⟶ Y) :
    quotientString hW X.obj ≅ quotientString hW Y.obj :=
  NatIso.ofComponents (fun i => ofIso (entryIso hW f (pairedEntry n i))) (fun {i j} g => by
    apply (spanSquare (nestedSpan hW X.obj (leOfHom g)) (nestedSpan hW Y.obj (leOfHom g))
      _ _).mpr
    exact ⟨entryIso hW f (spanEntry n i j), f.hom.hom.naturality (spanLeft (leOfHom g)),
      f.hom.hom.naturality (spanRight (leOfHom g))⟩)

/-- Read the paired quotients of a flag as a string in the Q-category. -/
def degreeComparison (n : SimplexCategory) : wS W (doubled n).len ⥤ Strings A n where
  obj X := ⟨quotientString hW X.obj⟩
  map f := ⟨quotientStringIso hW f⟩
  map_id X := by
    apply Core.hom_ext
    apply NatTrans.ext
    funext i
    change (ofIso (entryIso hW (𝟙 X) (pairedEntry n i))).hom = 𝟙 _
    have h : (entryIso hW (𝟙 X) (pairedEntry n i)) = Iso.refl _ := Iso.ext rfl
    rw [h, ofIso_refl]
  map_comp f g := by
    apply Core.hom_ext
    apply NatTrans.ext
    funext i
    change (ofIso (entryIso hW (f ≫ g) (pairedEntry n i))).hom =
      (ofIso (entryIso hW f (pairedEntry n i))).hom ≫
        (ofIso (entryIso hW g (pairedEntry n i))).hom
    rw [ofIso_trans]
    exact congrArg (fun e => (ofIso e).hom) (Iso.ext rfl)

theorem degreeComparison_formula (n : SimplexCategory) :
    IsDegreeComparison (degreeComparison hW n) :=
  ⟨fun _ _ => rfl,
    fun X _ _ h => ⟨(nestedSpan hW X.obj h).wl, (nestedSpan hW X.obj h).wr, HEq.rfl⟩,
    fun f i => ⟨entryIso hW f (pairedEntry n i), rfl, HEq.rfl⟩⟩

end Degree

private theorem spanClass_heq {N : ℕ} (X : Ar N ⥤ E)
    {p l r p' l' r' : Ar N} (hp : p = p') (hl : l = l') (hr : r = r')
    {fl : p ⟶ l} {fr : p ⟶ r} {gl : p' ⟶ l'} {gr : p' ⟶ r'}
    (hfl : A.AdmissibleEpi (X.map fl)) (hfr : A.AdmissibleMono (X.map fr))
    (hgl : A.AdmissibleEpi (X.map gl)) (hgr : A.AdmissibleMono (X.map gr)) :
    HEq (ofSpan (X := of A (X.obj l)) (Y := of A (X.obj r))
      ⟨X.obj p, X.map fl, X.map fr, hfl, hfr⟩)
      (ofSpan (X := of A (X.obj l')) (Y := of A (X.obj r'))
      ⟨X.obj p', X.map gl, X.map gr, hgl, hgr⟩) := by
  subst p' l' r'
  have el := Subsingleton.elim gl fl
  have er := Subsingleton.elim gr fr
  subst gl gr
  rfl

private theorem isoClass_heq {N : ℕ} {X Y : Ar N ⥤ E} (f : X ⟶ Y)
    {p q : Ar N} (h : p = q) (e : X.obj p ≅ Y.obj p) (e' : X.obj q ≅ Y.obj q)
    (he : e.hom = f.app p) (he' : e'.hom = f.app q) :
    HEq ((ofIso (X := of A _) (Y := of A _) e).hom)
      ((ofIso (X := of A _) (Y := of A _) e').hom) := by
  subst q
  rw [show e = e' from Iso.ext (he.trans he'.symm)]

private theorem coreMap_heq {n : SimplexCategory}
    {X Y X' Y' : Strings A n} (hX : X = X') (hY : Y = Y')
    (a : X ⟶ Y) (b : X' ⟶ Y')
    (h : ∀ i, HEq (a.iso.hom.app i) (b.iso.hom.app i)) : HEq a b := by
  subst X' Y'
  exact heq_of_eq (Core.hom_ext (NatTrans.ext (funext fun i => eq_of_heq (h i))))

private theorem reindex_span {m n : SimplexCategory} (α : m ⟶ n)
    (i j : Fin (m.len + 1)) :
    SConstructionSpec.arMap (pairedOrdinal.map α) (spanEntry m i j) =
      spanEntry n (α.toOrderHom i) (α.toOrderHom j) := by
  apply Subtype.ext
  exact Prod.ext (pairedOrdinal_map_left α j) (pairedOrdinal_map_right α i)

theorem degreeComparison_restrict (hW : Models A W)
    {m n : SimplexCategory} (α : m ⟶ n) :
    restrictWeak W (pairedOrdinal.map α) ⋙ degreeComparison hW m =
      degreeComparison hW n ⋙ restrictStrings A α := by
  let L := restrictWeak W (pairedOrdinal.map α) ⋙ degreeComparison hW m
  let R := degreeComparison hW n ⋙ restrictStrings A α
  have hObj (X) : L.obj X = R.obj X := by
    refine congrArg Core.mk (show (L.obj X).of = (R.obj X).of from ?_)
    apply Functor.hext
    · intro i
      exact congrArg (fun p => of A (X.obj.obj.obj p)) (reindex_span α i i)
    · intro i j f
      apply spanClass_heq X.obj.obj (reindex_span α i j) (reindex_span α i i)
        (reindex_span α j j)
  apply Functor.hext hObj
  intro X Y f
  apply coreMap_heq (hObj X) (hObj Y)
  intro i
  exact isoClass_heq f.hom.hom (reindex_span α i i) _ _ rfl rfl

/-- The paired quotient functors commute with all simplex operators. -/
def comparison (hW : Models A W) : Comparison A W :=
  ⟨degreeComparison hW, degreeComparison_formula hW, degreeComparison_restrict hW⟩

private theorem formula_unique {n : SimplexCategory}
    {T U : wS W (doubled n).len ⥤ Strings A n}
    (hT : IsDegreeComparison T) (hU : IsDegreeComparison U) : T = U := by
  have hObj (X) : T.obj X = U.obj X := by
    refine congrArg Core.mk (show (T.obj X).of = (U.obj X).of from ?_)
    apply Functor.hext
    · intro i
      exact congrArg QuillenObject.mk ((hT.1 X i).trans (hU.1 X i).symm)
    · intro i j f
      obtain ⟨_, _, h₁⟩ := hT.2.1 X i j (leOfHom f)
      obtain ⟨_, _, h₂⟩ := hU.2.1 X i j (leOfHom f)
      exact h₁.trans h₂.symm
  apply Functor.hext hObj
  intro X Y f
  apply coreMap_heq (hObj X) (hObj Y)
  intro i
  obtain ⟨e, he, h₁⟩ := hT.2.2 f i
  obtain ⟨g, hg, h₂⟩ := hU.2.2 f i
  have eg : e = g := Iso.ext (he.trans hg.symm)
  subst g
  exact h₁.trans h₂.symm

section Naturality

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasFiniteBiproducts D]
  {B : ExactStructure D} {V : WaldhausenStructure D} {F : E ⥤ D}
  (hW : Models A W) (hV : Models B V) (hF : A.IsExactFunctor B F)

include hW hV hF in
private theorem exactWaldhausenFunctor : IsExact W V F := by
  letI := ExactStructure.IsExactFunctor.additive hF
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (Functor.map_isZero F W.zeroIsZero)
  · intro X Y f hf
    exact (Models.isCofibration_iff hV _).mpr
      (hF.map_admissibleMono ((Models.isCofibration_iff hW _).mp hf))
  · intro X Y f hf
    letI := (Models.isWeakEquivalence_iff hW _).mp hf
    exact (Models.isWeakEquivalence_iff hV _).mpr inferInstance
  · intro X Y Z P i f j k hi h
    exact hF.map_admissible_pushout ((Models.isCofibration_iff hW _).mp hi) h

include hW hV hF in
private theorem exactNormalized : IsExact W V (F ⋙ normalizeZeros V) := by
  have hf := exactWaldhausenFunctor hW hV hF
  have hg := SConstructionSpec.normalize_isExact V
  refine ⟨hg.1.of_iso ((normalizeZeros V).mapIso (hf.1.iso V.zeroIsZero)),
    fun {_ _} f h => hg.2.1 _ (hf.2.1 f h), fun {_ _} f h => hg.2.2.1 _ (hf.2.2.1 f h), ?_⟩
  intro X Y Z P i f j k h s
  exact hg.2.2.2 (hf.2.1 i h) (hf.2.2.2 h s)

include hW hV hF in
private theorem normalizedZero : (F ⋙ normalizeZeros V).obj W.zero = V.zero :=
  ite_eq_left (exactWaldhausenFunctor hW hV hF).1

private def exactDegreeIso (n : SimplexCategory) :
    degreeComparison hW n ⋙ mapStrings (QuillenCategory.map hF) n ≅
      mapWeakSStrict W V (F ⋙ normalizeZeros V) (exactNormalized hW hV hF)
        (normalizedZero hW hV hF) (doubled n).len ⋙ degreeComparison hV n := by
  let X' (X : wS W (doubled n).len) :=
    (mapWeakSStrict W V (F ⋙ normalizeZeros V) (exactNormalized hW hV hF)
      (normalizedZero hW hV hF) (doubled n).len).obj X
  let nor (X : wS W (doubled n).len) (p : Ar (doubled n).len) :=
    normalizationIso V (F.obj (X.obj.obj.obj p))
  refine NatIso.ofComponents (fun X => Core.isoMk (NatIso.ofComponents
    (fun i => ofIso (nor X (pairedEntry n i))) (fun {i j} f => ?_))) ?_
  · let S := QuillenCategory.mapSpan hF (nestedSpan hW X.obj (leOfHom f))
    let T := nestedSpan hV (X' X).obj (leOfHom f)
    change ofSpan S ≫ (ofIso (nor X (pairedEntry n j))).hom =
      (ofIso (nor X (pairedEntry n i))).hom ≫ ofSpan T
    apply (spanSquare S T _ _).mpr
    refine ⟨nor X (spanEntry n i j), ?_, ?_⟩
    · change F.map _ ≫ (nor X (pairedEntry n i)).hom =
        (nor X (spanEntry n i j)).hom ≫ (normalizeZeros V).map (F.map _)
      simp [nor, normalizeZeros, SConstructionSpec.normalizeZeros, nestedSpan, intervalSpan]
    · change F.map _ ≫ (nor X (pairedEntry n j)).hom =
        (nor X (spanEntry n i j)).hom ≫ (normalizeZeros V).map (F.map _)
      simp [nor, normalizeZeros, SConstructionSpec.normalizeZeros, nestedSpan, intervalSpan]
  · intro X Y f
    apply Core.hom_ext
    apply NatTrans.ext
    funext i
    change (QuillenCategory.map hF).map (ofIso (entryIso hW f (pairedEntry n i))).hom ≫
        (ofIso (nor Y (pairedEntry n i))).hom =
      (ofIso (nor X (pairedEntry n i))).hom ≫
        (ofIso (entryIso hV ((mapWeakSStrict W V (F ⋙ normalizeZeros V)
          (exactNormalized hW hV hF) (normalizedZero hW hV hF) (doubled n).len).map f)
          (pairedEntry n i))).hom
    have map_graph {P Q : E} (e : P ≅ Q) :
        (QuillenCategory.map hF).map (ofIso (X := of A P) (Y := of A Q) e).hom =
          (ofIso (X := of B (F.obj P)) (Y := of B (F.obj Q)) (F.mapIso e)).hom := by
      change ofSpan (QuillenCategory.mapSpan hF (isoSpan e)) =
        ofSpan (isoSpan (F.mapIso e))
      exact ofSpan_eq_iff.mpr ⟨Iso.refl _, by simp [QuillenCategory.mapSpan, isoSpan],
        by simp [QuillenCategory.mapSpan, isoSpan]⟩
    let e := entryIso hW f (pairedEntry n i)
    let e' := entryIso hV ((mapWeakSStrict W V (F ⋙ normalizeZeros V)
      (exactNormalized hW hV hF) (normalizedZero hW hV hF) (doubled n).len).map f)
      (pairedEntry n i)
    have he : (F.mapIso e).trans (nor Y (pairedEntry n i)) =
        (nor X (pairedEntry n i)).trans e' := by
      apply Iso.ext
      change F.map (f.hom.hom.app _) ≫ (nor Y _).hom =
        (nor X _).hom ≫ (normalizeZeros V).map (F.map (f.hom.hom.app _))
      simp [nor, normalizeZeros, SConstructionSpec.normalizeZeros]
    exact (congrArg (fun t => t ≫ (ofIso (nor Y (pairedEntry n i))).hom) (map_graph e)).trans
      ((ofIso_trans _ _).trans ((congrArg (fun e => (ofIso e).hom) he).trans
        (ofIso_trans _ _).symm))

end Naturality

private theorem normalizationGraph_heq {D : Type u'} [Category.{v'} D]
    [Preadditive D] [HasFiniteBiproducts D] {B : ExactStructure D}
    (V : WaldhausenStructure D) {X Y : D} (h : X = Y) :
    HEq (ofIso (X := of B X) (Y := of B (SConstructionSpec.normalizedObj V X))
      (normalizationIso V X)).hom
      (ofIso (X := of B Y) (Y := of B (SConstructionSpec.normalizedObj V Y))
        (normalizationIso V Y)).hom := by
  subst Y
  rfl

theorem exactNaturality : ExactNaturality.{u,v,u',v'} := by
  intro E D _ _ _ _ _ _ A B W V hW hV F hF T U
  refine ⟨QuillenCategory.map hF, induced_map hF, exactNormalized hW hV hF,
    normalizedZero hW hV hF, ?_⟩
  have existsIso (n : SimplexCategory) :
      ∃ η : T.degree n ⋙ mapStrings (QuillenCategory.map hF) n ≅
          mapWeakSStrict W V (F ⋙ normalizeZeros V) (exactNormalized hW hV hF)
            (normalizedZero hW hV hF) (doubled n).len ⋙ U.degree n,
        ∀ X i, HEq ((η.hom.app X).iso.hom.app i)
          (ofIso (X := of B (F.obj (X.obj.obj.obj (pairedEntry n i))))
            (Y := of B (SConstructionSpec.normalizedObj V (F.obj (X.obj.obj.obj (pairedEntry n i)))))
            (normalizationIso V _)).hom := by
    rw [formula_unique (T.formula n) (degreeComparison_formula hW n),
      formula_unique (U.formula n) (degreeComparison_formula hV n)]
    exact ⟨exactDegreeIso hW hV hF n, fun _ _ => HEq.rfl⟩
  choose η hη using existsIso
  refine ⟨η, hη, ?_⟩
  intro m n f X i
  refine (hη m _ i).trans (HEq.trans ?_ (hη n X (f.toOrderHom i)).symm)
  have h : ((restrictWeak W (pairedOrdinal.map f)).obj X).obj.obj.obj (pairedEntry m i) =
      X.obj.obj.obj (pairedEntry n (f.toOrderHom i)) :=
    congrArg X.obj.obj.obj (reindex_span f i i)
  exact normalizationGraph_heq (B := B) V (congrArg F.obj h)

section FullFaithfulness

variable {n : SimplexCategory}

private abbrev lastPair (n : SimplexCategory) := Fin.last n.len

@[simp]
private theorem leftEnd_lastPair (n : SimplexCategory) :
    leftEnd n (lastPair n) = 0 := by
  apply Fin.ext
  change (Fin.last n.len).rev.val = 0
  rw [Fin.rev_last]
  rfl

private theorem le_rightEnd_lastPair (j : Fin ((doubled n).len + 1)) :
    j ≤ rightEnd n (lastPair n) := by
  change j.val ≤ n.len + 1 + n.len
  have hj := j.isLt
  change j.val < n.len + n.len + 1 + 1 at hj
  omega

private abbrev outer (n : SimplexCategory) := pairedEntry n (lastPair n)

private abbrev toOuter {p : Ar (doubled n).len}
    (h : p.val.1 ≤ (outer n).val.1 := by first | exact Fin.zero_le _ | exact le_rfl) :
    p ⟶ outer n :=
  homOfLE ⟨h, le_rightEnd_lastPair p.val.2⟩

private theorem mono_entryMap_of_same_left {N : ℕ} (hW : Models A W)
    (X : S W N) {p q : Ar N} (f : p ⟶ q) (he : p.val.1 = q.val.1) :
    Mono (X.obj.map f) := by
  obtain ⟨⟨i, j⟩, hij⟩ := p
  obtain ⟨⟨i', k⟩, hik⟩ := q
  change i = i' at he
  subst i'
  have hjk : j ≤ k := (leOfHom f).2
  exact A.mono_of_admissibleMono
    ((Models.isCofibration_iff hW _).mp (X.property.2.1 i j k hij hjk))

private theorem mono_rowToOuter (hW : Models A W) (X : S W (doubled n).len)
    (j : Fin ((doubled n).len + 1)) :
    Mono (X.obj.map (toOuter (p := row j))) :=
  mono_entryMap_of_same_left hW X _ (leftEnd_lastPair n).symm

private theorem rowIso_transfer {X Y : S W (doubled n).len} {p : Ar (doubled n).len}
    {j : Fin ((doubled n).len + 1)} (hp : row j = p)
    (e : entry X p ≅ entry Y p) (eo : entry X (outer n) ≅ entry Y (outer n))
    (h : X.obj.map (toOuter (p := p) (hp ▸ Fin.zero_le _)) ≫ eo.hom =
      e.hom ≫ Y.obj.map (toOuter (hp ▸ Fin.zero_le _))) :
    ∃ e' : entry X (row j) ≅ entry Y (row j),
      X.obj.map (toOuter (p := row j)) ≫ eo.hom = e'.hom ≫ Y.obj.map toOuter := by
  subst p
  exact ⟨e, h⟩

private theorem recoverRows (hW : Models A W)
    {X Y : wS W (doubled n).len}
    (η : (degreeComparison hW n).obj X ⟶ (degreeComparison hW n).obj Y) :
    ∃ (e : ∀ i : Fin (n.len + 1),
      entry X.obj (pairedEntry n i) ≅ entry Y.obj (pairedEntry n i)),
      (∀ i, η.iso.hom.app i = (ofIso (X := of A _) (Y := of A _) (e i)).hom) ∧
      ∀ j : Fin ((doubled n).len + 1), ∃ e' : entry X.obj (row j) ≅ entry Y.obj (row j),
        X.obj.obj.map (toOuter (p := row j)) ≫ (e (lastPair n)).hom =
          e'.hom ≫ Y.obj.obj.map toOuter := by
  have H (i : Fin (n.len + 1)) := ((isIso_iff_existsUnique (η.iso.hom.app i)).mp
    (inferInstanceAs (IsIso (η.iso.hom.app i)))).exists
  choose e he using H
  refine ⟨e, he, ?_⟩
  intro j
  rcases paired_ends_cover n j with ⟨i, rfl⟩ | ⟨i, rfl⟩
  all_goals
    let h : i ≤ lastPair n := Fin.le_last i
    let P := nestedSpan hW X.obj h
    let Q := nestedSpan hW Y.obj h
    have nat := η.iso.hom.naturality (homOfLE h)
    change ofSpan P ≫ η.iso.hom.app (lastPair n) = η.iso.hom.app i ≫ ofSpan Q at nat
    rw [he i, he (lastPair n)] at nat
    obtain ⟨ep, hp, hq⟩ := (spanSquare P Q (e i) (e (lastPair n))).mp nat
  · let l := leftEnd_antitone n h
    let k := leftEnd_le_rightEnd n i i
    obtain ⟨wx, hx⟩ := entryConflation X.obj hW l k
    obtain ⟨wy, hy⟩ := entryConflation Y.obj hW l k
    let ker := KernelFork.mapIsoOfIsLimit (A.fIsKernel hx) (A.fIsKernel hy)
      (Arrow.isoMk ep (e i) hp.symm)
    have hk : ker.hom ≫ Y.obj.obj.map (across l k) =
        X.obj.obj.map (across l k) ≫ ep.hom := by
      exact KernelFork.mapOfIsLimit_ι _ _ _
    refine rowIso_transfer (p := interval _ _ l)
      (Subtype.ext (Prod.ext (leftEnd_lastPair n).symm rfl)) ker (e (lastPair n)) ?_
    change X.obj.obj.map toOuter ≫ (e (lastPair n)).hom =
      ker.hom ≫ Y.obj.obj.map toOuter
    have eqX : X.obj.obj.map toOuter = X.obj.obj.map (across l k) ≫ P.r :=
      X.obj.obj.map_comp _ _
    have eqY : Y.obj.obj.map toOuter = Y.obj.obj.map (across l k) ≫ Q.r :=
      Y.obj.obj.map_comp _ _
    exact (congrArg (fun f => f ≫ (e (lastPair n)).hom) eqX).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun f => X.obj.obj.map (across l k) ≫ f) hq).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (fun f => f ≫ Q.r) hk.symm).trans
              ((Category.assoc _ _ _).trans (congrArg (fun f => ker.hom ≫ f) eqY.symm))))))
  · exact rowIso_transfer (p := spanEntry n i (lastPair n))
      (Subtype.ext (Prod.ext (leftEnd_lastPair n).symm rfl)) ep (e (lastPair n)) hq

private theorem iso_from_outer (hW : Models A W)
    {X Y : S W (doubled n).len} (eo : entry X (outer n) ≅ entry Y (outer n))
    (e : ∀ j : Fin ((doubled n).len + 1), entry X (row j) ≅ entry Y (row j))
    (he : ∀ j, X.obj.map (toOuter (p := row j)) ≫ eo.hom = (e j).hom ≫ Y.obj.map toOuter) :
    ∃ g : X ≅ Y, g.hom.hom.app (outer n) = eo.hom := by
  let rowIso : (firstRow W (doubled n).len).obj X ≅ (firstRow W (doubled n).len).obj Y :=
    ObjectProperty.isoMk (SConstructionSpec.IsFlag W) (NatIso.ofComponents e (fun {i j} f => by
      letI := mono_rowToOuter hW Y j
      change X.obj.map (row.toFunctor.map f) ≫ (e j).hom =
        (e i).hom ≫ Y.obj.map (row.toFunctor.map f)
      apply (cancel_mono (Y.obj.map (toOuter (p := row j) (Fin.zero_le _)))).mp
      change (X.obj.map (row.toFunctor.map f) ≫ (e j).hom) ≫ Y.obj.map toOuter =
        ((e i).hom ≫ Y.obj.map (row.toFunctor.map f)) ≫ Y.obj.map toOuter
      rw [Category.assoc, ← he j, ← Category.assoc, ← X.obj.map_comp,
        Category.assoc, ← Y.obj.map_comp]
      exact he i))
  let ff := firstRowFullyFaithful W (doubled n).len
  let g := ff.preimageIso rowIso
  have hg (j) : g.hom.hom.app (row j) = (e j).hom := by
    exact congrArg (fun f => f.hom.app j) (ff.map_preimage rowIso.hom)
  refine ⟨g, ?_⟩
  have hr : row (rightEnd n (lastPair n)) = outer n :=
    Subtype.ext (Prod.ext (leftEnd_lastPair n).symm rfl)
  let t : row (rightEnd n (lastPair n)) ⟶ outer n := toOuter
  letI : IsIso t := by
    have ht : t = eqToHom hr := Subsingleton.elim _ _
    rw [ht]
    infer_instance
  apply (cancel_epi (X.obj.map t)).mp
  rw [g.hom.hom.naturality, hg]
  exact (he (rightEnd n (lastPair n))).symm

theorem degreeComparison_faithful (hW : Models A W) (n : SimplexCategory) :
    (degreeComparison hW n).Faithful where
  map_injective {X Y} {f g} eq := by
    have hlast : f.hom.hom.app (outer n) = g.hom.hom.app (outer n) :=
      congrArg Iso.hom (ofIso_hom_injective (congrArg
        (fun a => a.iso.hom.app (lastPair n)) eq))
    apply WideSubcategory.hom_ext
    apply (firstRowFullyFaithful W (doubled n).len).map_injective
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext j
    let t : row j ⟶ outer n := toOuter
    letI := mono_rowToOuter hW Y.obj j
    apply (cancel_mono (Y.obj.obj.map t)).mp
    change f.hom.hom.app (row j) ≫ Y.obj.obj.map t =
      g.hom.hom.app (row j) ≫ Y.obj.obj.map t
    rw [← f.hom.hom.naturality, ← g.hom.hom.naturality, hlast]

theorem degreeComparison_full (hW : Models A W) (n : SimplexCategory) :
    (degreeComparison hW n).Full where
  map_surjective {X Y} η := by
    obtain ⟨e, he, hrow⟩ := recoverRows hW η
    choose ej hej using hrow
    obtain ⟨g, hg⟩ := iso_from_outer hW (e (lastPair n)) ej hej
    let f : X ⟶ Y := ⟨g.hom, fun p => (Models.isWeakEquivalence_iff hW _).mpr
      (((ObjectProperty.ι (SConstructionSpec.IsSObject W)).mapIso g).app p).isIso_hom⟩
    refine ⟨f, ?_⟩
    apply Core.hom_ext
    apply NatTrans.ext
    funext i
    change (ofIso (entryIso hW f (pairedEntry n i))).hom = η.iso.hom.app i
    rw [he i]
    apply congrArg (fun e => (ofIso e).hom)
    apply Iso.ext
    let h : i ≤ lastPair n := Fin.le_last i
    let P := nestedSpan hW X.obj h
    let Q := nestedSpan hW Y.obj h
    have nat := η.iso.hom.naturality (homOfLE h)
    change ofSpan P ≫ η.iso.hom.app (lastPair n) = η.iso.hom.app i ≫ ofSpan Q at nat
    rw [he i, he (lastPair n)] at nat
    obtain ⟨ep, hp, hq⟩ := (spanSquare P Q (e i) (e (lastPair n))).mp nat
    letI : Mono Q.r := A.mono_of_admissibleMono Q.wr
    have hep : f.hom.hom.app (spanEntry n i (lastPair n)) = ep.hom := by
      apply (cancel_mono Q.r).mp
      exact (f.hom.hom.naturality (spanRight h)).symm.trans
        ((congrArg (fun t => P.r ≫ t) hg).trans hq)
    letI : Epi P.l := A.epi_of_admissibleEpi P.wl
    apply (cancel_epi P.l).mp
    change P.l ≫ f.hom.hom.app (pairedEntry n i) = P.l ≫ (e i).hom
    exact (f.hom.hom.naturality (spanLeft h)).trans
      ((congrArg (fun t => t ≫ Q.l) hep).trans hp.symm)

end FullFaithfulness

section InverseImages

private structure Layer (A : ExactStructure E) (Y : E) where
  lower : E
  upper : E
  inc : lower ⟶ upper
  quo : upper ⟶ Y
  zero : inc ≫ quo = 0
  conflation : A.IsConflation (ShortComplex.mk inc quo zero)

private def Layer.interval (L : Layer A Y) :
    IntervalNerveSpec.AdmissibleInterval A :=
  ⟨⟨L.lower⟩, ⟨L.upper⟩, ⟨L.inc, A.admissibleMono_f L.conflation⟩⟩

private def initialLayer (A : ExactStructure E) (Y : E) : Layer A Y where
  lower := A.zeroObject
  upper := Y
  inc := 0
  quo := 𝟙 Y
  zero := zero_comp
  conflation := A.conflation_of_isKernel (A.admissibleEpi_id Y)
    (KernelFork.IsLimit.ofMonoOfIsZero _ (inferInstanceAs (Mono (𝟙 Y))) A.isZero_zeroObject)

private structure LayerArrow {X Y : E} (S : Span A X Y) (inner : Layer A X) (L : Layer A Y) where
  nesting : inner.interval ⟶ L.interval
  proj : inner.upper ⟶ S.apex
  left_eq : proj ≫ S.l = inner.quo
  right_eq : proj ≫ S.r = nesting.rightLeg.hom ≫ L.quo
  zero : (nesting.leftLeg.hom ≫ inner.inc) ≫ proj = 0
  cokernel : IsColimit (CokernelCofork.ofπ proj zero)

/-- The kernel of a pullback deflation is the original kernel, with its
inclusion lifted to the pullback. -/
private theorem kernel_of_pullback {P U V Y K : E} {a : P ⟶ U} {b : P ⟶ V}
    {p : U ⟶ Y} {f : V ⟶ Y} (sq : IsPullback a b p f)
    {k : K ⟶ U} {w : k ≫ p = 0} (hk : IsLimit (KernelFork.ofι k w)) :
    ∃ (i : K ⟶ P) (wi : i ≫ b = 0),
      i ≫ a = k ∧ Nonempty (IsLimit (KernelFork.ofι i wi)) := by
  let i := sq.lift k 0 (by rw [w, zero_comp])
  have wi : i ≫ b = 0 := sq.lift_snd _ _ _
  have hi : i ≫ a = k := sq.lift_fst _ _ _
  refine ⟨i, wi, hi, ⟨KernelFork.IsLimit.ofι i wi (fun t ht =>
    (KernelFork.IsLimit.lift' hk (t ≫ a) (by
      rw [Category.assoc, sq.w, ← Category.assoc, ht, zero_comp])).val) ?_ ?_⟩⟩
  · intro T t ht
    apply sq.hom_ext
    · rw [Category.assoc, hi]
      exact (KernelFork.IsLimit.lift' hk (t ≫ a) _).property
    · rw [Category.assoc, wi, comp_zero, ht]
  · intro T t ht m hm
    letI : Mono k := mono_of_isLimit_fork hk
    apply (cancel_mono k).mp
    calc
      m ≫ k = (m ≫ i) ≫ a :=
        (congrArg (fun t => m ≫ t) hi.symm).trans (Category.assoc _ _ _).symm
      _ = t ≫ a := congrArg (fun t => t ≫ a) hm
      _ = _ := (KernelFork.IsLimit.lift' hk (t ≫ a) _).property.symm

private def kernel_of_comp_pullback {P U V Y Z : E} {i : P ⟶ U} {d : P ⟶ V}
    {p : U ⟶ Y} {k : V ⟶ Y} {q : Y ⟶ Z} {w : k ≫ q = 0}
    (sq : IsPullback i d p k) (hk : IsLimit (KernelFork.ofι k w))
    (h : i ≫ (p ≫ q) = 0) : IsLimit (KernelFork.ofι i h) := by
  let l {T : E} (t : T ⟶ U) (ht : t ≫ (p ≫ q) = 0) :=
    KernelFork.IsLimit.lift' hk (t ≫ p) ((Category.assoc _ _ _).trans ht)
  refine KernelFork.IsLimit.ofι i h
    (fun t ht => sq.lift t (l t ht).val (l t ht).property.symm)
    (fun _ _ => sq.lift_fst _ _ _) ?_
  intro T t ht f hf
  apply sq.hom_ext
  · exact hf.trans (sq.lift_fst _ _ _).symm
  · letI : Mono k := mono_of_isLimit_fork hk
    apply (cancel_mono k).mp
    calc
      (f ≫ d) ≫ k = (f ≫ i) ≫ p :=
        (Category.assoc _ _ _).trans
          ((congrArg (fun t => f ≫ t) sq.w.symm).trans (Category.assoc _ _ _).symm)
      _ = (l t ht).val ≫ k := (congrArg (fun g => g ≫ p) hf).trans (l t ht).property.symm
      _ = _ := (congrArg (fun a => a ≫ k) (sq.lift_snd _ _ _)).symm

private theorem exists_liftLayer {X Y : E} (S : Span A X Y) (L : Layer A Y) :
    Nonempty (Σ inner : Layer A X, LayerArrow S inner L) := by
  obtain ⟨U, r, p, sq, hp⟩ := A.admissibleEpi_pullback
    (A.admissibleEpi_g L.conflation) S.r
  have hr := (admissible_projections S.wr (A.admissibleEpi_g L.conflation) sq.flip).2
  obtain ⟨K, k, wk, hk⟩ := S.wl
  obtain ⟨P, i, d, sq', hd⟩ := A.admissibleEpi_pullback hp k
  have wp : i ≫ (p ≫ S.l) = 0 := by rw [← Category.assoc, sq'.w, Category.assoc, wk, comp_zero]
  let inner : Layer A X := ⟨P, U, i, p ≫ S.l, wp,
    A.conflation_of_isKernel (A.admissibleEpi_comp hp S.wl)
      (kernel_of_comp_pullback sq' (A.fIsKernel hk) wp)⟩
  obtain ⟨j, wj, hjr, ⟨hj⟩⟩ := kernel_of_pullback sq (A.fIsKernel L.conflation)
  obtain ⟨a, wa, hai, ⟨ha⟩⟩ := kernel_of_pullback sq' hj
  have aa : A.AdmissibleMono a := A.admissibleMono_f (A.conflation_of_isKernel
    (S := ShortComplex.mk a d wa) hd ha)
  let nest : inner.interval ⟶ L.interval :=
    ⟨⟨a, aa⟩, ⟨r, hr⟩, WideSubcategory.hom_ext _ (by
      change a ≫ i ≫ r = L.inc
      rw [← Category.assoc, hai, hjr])⟩
  have wz : (a ≫ i) ≫ p = 0 := by rw [hai, wj]
  have hcp : IsColimit (CokernelCofork.ofπ p wj) :=
    A.gIsCokernel (A.conflation_of_isKernel (S := ShortComplex.mk j p wj) hp hj)
  have hcp' : IsColimit (CokernelCofork.ofπ p wz) := by
    subst j
    exact hcp
  exact ⟨⟨inner, ⟨nest, p, rfl, sq.w.symm, wz, hcp'⟩⟩⟩

private def liftLayer {X Y : E} (S : Span A X Y) (L : Layer A Y) : Σ inner : Layer A X, LayerArrow S inner L :=
  (exists_liftLayer S L).some

end InverseImages

section EssentialSurjectivity

open private expandIntervals collectIntervals collect_expand from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.IntervalNerve
open private π_map from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.SConstruction

variable {n : SimplexCategory} (T : Fin (n.len + 1) ⥤ QuillenCategory A)

private def arrowSpan (i : Fin n.len) :
    Span A (T.obj i.castSucc).obj (T.obj i.succ).obj :=
  (exists_span (T.map (homOfLE i.castSucc_le_succ))).choose

private theorem arrowSpan_class (i : Fin n.len) :
    ofSpan (arrowSpan T i) = T.map (homOfLE i.castSucc_le_succ) :=
  (exists_span (T.map (homOfLE i.castSucc_le_succ))).choose_spec

private def layers (i : Fin (n.len + 1)) : Layer A (T.obj i).obj :=
  Fin.reverseInduction (initialLayer A (T.obj (lastPair n)).obj)
    (fun j L => (liftLayer (arrowSpan T j) L).1) i

private def layerArrow (i : Fin n.len) :
    LayerArrow (arrowSpan T i) (layers T i.castSucc) (layers T i.succ) := by
  have eq : layers T i.castSucc = (liftLayer (arrowSpan T i) (layers T i.succ)).1 :=
    Fin.reverseInduction_castSucc i
  exact eq ▸ (liftLayer (arrowSpan T i) (layers T i.succ)).2

private def intervalString : Fin (n.len + 1) ⥤ AdmissibleInterval A :=
  ComposableArrows.mkOfObjOfMapSucc (fun i => (layers T i).interval)
    (fun i => (layerArrow T i).nesting)

private theorem intervalString_map (i : Fin n.len) :
    (intervalString T).map (homOfLE i.castSucc_le_succ) = (layerArrow T i).nesting :=
  ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ i.val i.isLt

private abbrev stages : Fin ((doubled n).len + 1) ⥤ AdmissibleMonomorphisms A :=
  expandIntervals (intervalString T)

private abbrev stagesE : Fin ((doubled n).len + 1) ⥤ E :=
  stages T ⋙ wideSubcategoryInclusion (admissibleMonos A)

private theorem collect_stages : collectIntervals n (stages T) = intervalString T :=
  collect_expand (intervalString T)

private def reconstructedFlag (hW : Models A W) : Flag W (doubled n).len := by
  refine ⟨stagesE T, ?_, fun _ _ h => (Models.isCofibration_iff hW _).mpr
    ((stages T).map (homOfLE h)).property⟩
  have h := congrArg (fun x => (x.obj (lastPair n)).left.obj) (collect_stages T)
  change (stagesE T).obj (leftEnd n (lastPair n)) = (layers T (lastPair n)).lower at h
  rw [leftEnd_lastPair] at h
  exact h.trans ((congrArg Layer.lower (Fin.reverseInduction_last
    (motive := fun i => Layer A (T.obj i).obj))).trans hW.1.symm)

private def QuotientOf.changeInclusion {L U Y : E} {a b : L ⟶ U}
    (Q : QuotientOf a Y) (h : a = b) : QuotientOf b Y where
  π := Q.π
  w := h ▸ Q.w
  isColimit := by subst b; exact Q.isColimit

private abbrev nextMap (i : Fin n.len) : i.castSucc ⟶ i.succ :=
  homOfLE i.castSucc_le_succ

/-- The quotients of all the paired stages and the intermediate stage for
every consecutive span, together with both quotient compatibility equations. -/
private structure StringQuotients (x : Fin (n.len + 1) ⥤ AdmissibleInterval A) where
  pair (i : Fin (n.len + 1)) : QuotientOf (x.obj i).arrow.hom (T.obj i).obj
  middle (i : Fin n.len) :
    QuotientOf ((x.map (nextMap i)).leftLeg.hom ≫ (x.obj i.castSucc).arrow.hom) (arrowSpan T i).apex
  left_eq (i : Fin n.len) : (middle i).π ≫ (arrowSpan T i).l = (pair i.castSucc).π
  right_eq (i : Fin n.len) :
    (middle i).π ≫ (arrowSpan T i).r = (x.map (nextMap i)).rightLeg.hom ≫ (pair i.succ).π

private def intervalQuotients : StringQuotients T (intervalString T) := by
  let atPair (i) : QuotientOf ((intervalString T).obj i).arrow.hom (T.obj i).obj :=
    ⟨(layers T i).quo, (layers T i).zero, A.gIsCokernel (layers T i).conflation⟩
  let atMiddle (i : Fin n.len) : QuotientOf
      (((intervalString T).map (nextMap i)).leftLeg.hom ≫
        ((intervalString T).obj i.castSucc).arrow.hom) (arrowSpan T i).apex :=
    QuotientOf.changeInclusion
      ⟨(layerArrow T i).proj, (layerArrow T i).zero, (layerArrow T i).cokernel⟩
      (congrArg (fun (f : (intervalString T).obj i.castSucc ⟶ (intervalString T).obj i.succ) =>
        f.leftLeg.hom ≫ (layers T i.castSucc).inc) (intervalString_map T i).symm)
  refine ⟨atPair, atMiddle, fun i => (layerArrow T i).left_eq, ?_⟩
  intro i
  exact (layerArrow T i).right_eq.trans
    (congrArg (fun (f : (intervalString T).obj i.castSucc ⟶ (intervalString T).obj i.succ) =>
      f.rightLeg.hom ≫ (layers T i.succ).quo) (intervalString_map T i).symm)

private def quotientIso {L U Y Y' : E} {a : L ⟶ U}
    (Q : QuotientOf a Y) (Q' : QuotientOf a Y') : Y ≅ Y' :=
  IsColimit.coconePointUniqueUpToIso Q.isColimit Q'.isColimit

@[reassoc]
private theorem quotientIso_fac {L U Y Y' : E} {a : L ⟶ U}
    (Q : QuotientOf a Y) (Q' : QuotientOf a Y') :
    Q.π ≫ (quotientIso Q Q').hom = Q'.π :=
  IsColimit.comp_coconePointUniqueUpToIso_hom Q.isColimit Q'.isColimit WalkingParallelPair.one

private abbrev chosenQuotient {N : ℕ} {X : Flag W N} (Q : FlagQuotients W X) (p : Ar N) :
    QuotientOf (X.obj.map (homOfLE p.property)) (Q.obj p) :=
  quotientOfPushout W.zeroIsZero (Q.pushout p)

private theorem quotientIso_naturality {N : ℕ} {X : Flag W N} (Q : FlagQuotients W X)
    {p q : Ar N} (h : p ≤ q) {Y Z : E}
    (P : QuotientOf (X.obj.map (homOfLE p.property)) Y)
    (R : QuotientOf (X.obj.map (homOfLE q.property)) Z)
    (f : Y ⟶ Z) (hf : P.π ≫ f = X.obj.map (homOfLE h.2) ≫ R.π) :
    Q.diagram.map (homOfLE h) ≫ (quotientIso (chosenQuotient Q q) R).hom =
      (quotientIso (chosenQuotient Q p) P).hom ≫ f := by
  letI : Epi (Q.π p) := epi_of_isColimit_cofork (chosenQuotient Q p).isColimit
  apply (cancel_epi (Q.π p)).mp
  have hQ : Q.π p ≫ Q.diagram.map (homOfLE h) =
      X.obj.map (homOfLE h.2) ≫ Q.π q := π_map Q h
  have ep : Q.π p ≫ (quotientIso (chosenQuotient Q p) P).hom = P.π :=
    quotientIso_fac (chosenQuotient Q p) P
  have eq : Q.π q ≫ (quotientIso (chosenQuotient Q q) R).hom = R.π :=
    quotientIso_fac (chosenQuotient Q q) R
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun t => t ≫ (quotientIso (chosenQuotient Q q) R).hom) hQ).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun t => X.obj.map (homOfLE h.2) ≫ t) eq).trans
          (hf.symm.trans
            ((congrArg (fun t => t ≫ f) ep.symm).trans (Category.assoc _ _ _))))))

private theorem realizedString (hW : Models A W)
    (st : Fin ((doubled n).len + 1) ⥤ AdmissibleMonomorphisms A)
    (hs : IsFlag W (st ⋙ wideSubcategoryInclusion (admissibleMonos A)))
    (R : StringQuotients T (collectIntervals n st)) :
    ∃ X : wS W (doubled n).len, Nonempty ((degreeComparison hW n).obj X ≅ ⟨T⟩) := by
  let X : Flag W (doubled n).len := ⟨st ⋙ wideSubcategoryInclusion (admissibleMonos A), hs⟩
  let Q := FlagQuotients.choose X
  refine ⟨⟨Q.extend⟩, ⟨Core.isoMk (ComposableArrows.isoMk (fun i =>
    ofIso (quotientIso (chosenQuotient Q (pairedEntry n i)) (R.pair i))) ?_)⟩⟩
  intro k hk
  let i : Fin n.len := ⟨k, hk⟩
  let p := spanEntry n i.castSucc i.succ
  let S := nestedSpan hW Q.extend i.castSucc_le_succ
  let P : QuotientOf (X.obj.map (homOfLE p.property)) (arrowSpan T i).apex :=
    (R.middle i).changeInclusion ((X.obj.map_comp
      (homOfLE (leftEnd_antitone n i.castSucc_le_succ))
      (homOfLE (leftEnd_le_rightEnd n i.castSucc i.castSucc))).symm)
  change ofSpan S ≫ (ofIso (quotientIso (chosenQuotient Q (pairedEntry n i.succ))
      (R.pair i.succ))).hom =
    (ofIso (quotientIso (chosenQuotient Q (pairedEntry n i.castSucc)) (R.pair i.castSucc))).hom ≫
      T.map (nextMap i)
  have ee : T.map (nextMap i) = ofSpan (arrowSpan T i) := (arrowSpan_class T i).symm
  rw [ee]
  apply (spanSquare S (arrowSpan T i) _ _).mpr
  refine ⟨quotientIso (chosenQuotient Q p) P, ?_, ?_⟩
  · apply quotientIso_naturality Q (leOfHom (spanLeft i.castSucc_le_succ))
      P (R.pair i.castSucc) (arrowSpan T i).l
    change P.π ≫ (arrowSpan T i).l = X.obj.map (𝟙 _) ≫ (R.pair i.castSucc).π
    exact (R.left_eq i).trans
      (((congrArg (fun t => t ≫ (R.pair i.castSucc).π) (X.obj.map_id _)).trans
        (Category.id_comp _)).symm)
  · exact quotientIso_naturality Q (leOfHom (spanRight i.castSucc_le_succ))
      P (R.pair i.succ) (arrowSpan T i).r (R.right_eq i)

theorem degreeComparison_essSurj (hW : Models A W) (n : SimplexCategory) :
    (degreeComparison hW n).EssSurj where
  mem_essImage T := by
    let X := reconstructedFlag T.of hW
    let R : StringQuotients T.of (collectIntervals n (stages T.of)) :=
      (collect_stages T.of).symm ▸ intervalQuotients T.of
    exact realizedString T.of hW (stages T.of) X.property R

end EssentialSurjectivity

theorem flagComparison : FlagComparison.{u,v} := by
  intro E _ _ _ A W hW
  exact ⟨comparison hW, fun n =>
    ⟨degreeComparison_faithful hW n, degreeComparison_full hW n, degreeComparison_essSurj hW n⟩⟩

end KTheoryFoundations.QuillenWaldhausen
