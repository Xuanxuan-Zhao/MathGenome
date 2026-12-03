import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Localization.MarkedQuotientObjects
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Localization.SerreQuotient
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.QuillenCategory
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.QuillenA
import Mathlib.CategoryTheory.Abelian.Subobject
import Batteries.Tactic.OpenPrivate

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u v u' v'

namespace KTheoryFoundations.MarkedQuotientObjects

open QuillenCategory
open Specs.D04Marked

attribute [local instance] Abelian.hasFiniteBiproducts

set_option linter.style.haveILetI false

noncomputable section

abbrev Comma := @commaValue
abbrev Marked := @markedValue
abbrev inclusion := @inclusionValue
abbrev layers := @layersValue
abbrev Lifts := @liftsValue

section AbelianSpans

variable {E : Type u} [Category.{v} E] [Abelian E] {D : ExactStructure E}

private theorem leg_mono {X Y : E} {i : X ⟶ Y} (hi : D.AdmissibleMono i) : Mono i := by
  obtain ⟨_, _, _, h⟩ := hi
  exact mono_of_isLimit_fork (D.fIsKernel h)

private theorem leg_epi {X Y : E} {p : X ⟶ Y} (hp : D.AdmissibleEpi p) : Epi p := by
  obtain ⟨_, _, _, h⟩ := hp
  exact epi_of_isColimit_cofork (D.gIsCokernel h)

private def abelianSpan (hD : Usual D) {X Y W : E}
    (p : W ⟶ X) (i : W ⟶ Y) [Epi p] [Mono i] : QuillenCategory.Span D X Y :=
  ⟨W, p, i,
    ⟨kernel p, kernel.ι p, kernel.condition p, (hD _).mpr
      (ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact p) inferInstance inferInstance)⟩,
    ⟨cokernel i, cokernel.π i, cokernel.condition i, (hD _).mpr
      (ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact i)
        inferInstance inferInstance)⟩⟩

private theorem layers_nested {X M : E} (S : QuillenCategory.Span D X M) :
    (layers S).1 ≤ (layers S).2 := by
  letI := leg_mono S.wr
  exact Subobject.mk_le_mk_of_comm (kernel.ι S.l) rfl

/-- A square with epic horizontal arrows and monic vertical arrows is a
pullback if the left term contains the kernel of the bottom arrow. -/
private theorem pullback_of_contains_kernel {W W' H Y : E}
    {a : W ⟶ W'} {b : W ⟶ H} {p : W' ⟶ Y} {i : H ⟶ Y}
    [Mono a] [Epi b] [Epi p] [Mono i]
    (w : b ≫ i = a ≫ p) (k : kernel p ⟶ W) (hk : k ≫ a = kernel.ι p) :
    IsPullback b a i p := by
  have h : kernel.ι p ≫ cokernel.π a = 0 := by rw [← hk, Category.assoc, cokernel.condition, comp_zero]
  let d := Abelian.epiDesc p (cokernel.π a) h
  have hd : p ≫ d = cokernel.π a := Abelian.comp_epiDesc _ _ _
  have hid : i ≫ d = 0 := by
    apply (cancel_epi b).mp
    rw [← Category.assoc, w, Category.assoc, hd, cokernel.condition, comp_zero]
  have hz (s : PullbackCone i p) : s.snd ≫ cokernel.π a = 0 := by
    rw [← hd, ← Category.assoc, ← s.condition, Category.assoc, hid, comp_zero]
  refine IsPullback.of_isLimit' ⟨w⟩ (PullbackCone.IsLimit.mk w
    (fun s => Abelian.monoLift a s.snd (hz s)) ?_ (fun s => Abelian.monoLift_comp a _ _) ?_)
  · intro s
    apply (cancel_mono i).mp
    rw [Category.assoc, w, ← Category.assoc, Abelian.monoLift_comp, s.condition]
  · intro s m _ hm
    exact (cancel_mono a).mp (hm.trans (Abelian.monoLift_comp a _ _).symm)

private structure SpanFactorization {X Y M : QuillenCategory D}
    (S : QuillenCategory.Span D X.obj M.obj) (T : QuillenCategory.Span D Y.obj M.obj)
    (H : QuillenCategory.Span D X.obj Y.obj) where
  intoTarget : S.apex ⟶ T.apex
  ontoFactor : S.apex ⟶ H.apex
  [epi_ontoFactor : Epi ontoFactor]
  right : intoTarget ≫ T.r = S.r
  left : ontoFactor ≫ H.l = S.l
  middle : ontoFactor ≫ H.r = intoTarget ≫ T.l

attribute [instance] SpanFactorization.epi_ontoFactor

private def spanFactorization {X Y M : QuillenCategory D}
    {S : QuillenCategory.Span D X.obj M.obj} {T : QuillenCategory.Span D Y.obj M.obj}
    {H : QuillenCategory.Span D X.obj Y.obj}
    (h : ofSpan H ≫ ofSpan T = ofSpan S) : SpanFactorization S T H := by
  let sq := IsPullback.of_hasPullback H.r T.l
  rw [comp_of_pullback H T sq] at h
  let e : S.apex ≅ pullback H.r T.l := (ofSpan_eq_iff.mp h.symm).choose
  have he₁ : e.hom ≫ (pullback.fst H.r T.l ≫ H.l) = S.l :=
    (ofSpan_eq_iff.mp h.symm).choose_spec.1
  have he₂ : e.hom ≫ (pullback.snd H.r T.l ≫ T.r) = S.r :=
    (ofSpan_eq_iff.mp h.symm).choose_spec.2
  letI := leg_epi T.wl
  exact {
    intoTarget := e.hom ≫ pullback.snd H.r T.l
    ontoFactor := e.hom ≫ pullback.fst H.r T.l
    epi_ontoFactor := inferInstance
    right := by simpa only [spanOfPullback, Category.assoc] using he₂
    left := by simpa only [spanOfPullback, Category.assoc] using he₁
    middle := by simp only [Category.assoc, sq.w] }

private theorem layers_of_factor {X Y M : QuillenCategory D}
    {S : QuillenCategory.Span D X.obj M.obj} {T : QuillenCategory.Span D Y.obj M.obj}
    (H : QuillenCategory.Span D X.obj Y.obj)
    (h : ofSpan H ≫ ofSpan T = ofSpan S) :
    (layers T).1 ≤ (layers S).1 ∧ (layers S).2 ≤ (layers T).2 := by
  letI := leg_mono S.wr
  letI := leg_mono T.wr
  let sq := IsPullback.of_hasPullback H.r T.l
  rw [comp_of_pullback H T sq] at h
  obtain ⟨e, he₁, he₂⟩ := ofSpan_eq_iff.mp h
  change pullback H.r T.l ≅ S.apex at e
  change e.hom ≫ S.l = pullback.fst H.r T.l ≫ H.l at he₁
  change e.hom ≫ S.r = pullback.snd H.r T.l ≫ T.r at he₂
  let t := sq.lift (0 : kernel T.l ⟶ H.apex) (kernel.ι T.l) (by simp)
  have hz : (t ≫ e.hom) ≫ S.l = 0 := by
    rw [Category.assoc, he₁, ← Category.assoc, sq.lift_fst, zero_comp]
  constructor
  · apply Subobject.mk_le_mk_of_comm (kernel.lift _ (t ≫ e.hom) hz)
    rw [kernel.lift_ι_assoc, Category.assoc, he₂, ← Category.assoc, sq.lift_snd]
  · exact Subobject.mk_le_mk_of_comm (e.inv ≫ pullback.snd H.r T.l) (by simp [← he₂])

private theorem factor_unique {X Y M : QuillenCategory D}
    {S : QuillenCategory.Span D X.obj M.obj} {T : QuillenCategory.Span D Y.obj M.obj}
    {H H' : QuillenCategory.Span D X.obj Y.obj}
    (h : ofSpan H ≫ ofSpan T = ofSpan S) (h' : ofSpan H' ≫ ofSpan T = ofSpan S) :
    ofSpan H = ofSpan H' := by
  let F := spanFactorization h
  let G := spanFactorization h'
  letI := leg_mono T.wr
  letI := leg_mono H.wr
  letI := leg_mono H'.wr
  have ha : F.intoTarget = G.intoTarget := (cancel_mono T.r).mp (F.right.trans G.right.symm)
  have hr : F.ontoFactor ≫ H.r = G.ontoFactor ≫ H'.r := by rw [F.middle, G.middle, ha]
  have hzero : kernel.ι F.ontoFactor ≫ G.ontoFactor = 0 := by
    apply (cancel_mono H'.r).mp
    rw [Category.assoc, ← hr, ← Category.assoc, kernel.condition, zero_comp, zero_comp]
  have hzero' : kernel.ι G.ontoFactor ≫ F.ontoFactor = 0 := by
    apply (cancel_mono H.r).mp
    rw [Category.assoc, hr, ← Category.assoc, kernel.condition, zero_comp, zero_comp]
  let e := Abelian.epiDesc F.ontoFactor G.ontoFactor hzero
  let e' := Abelian.epiDesc G.ontoFactor F.ontoFactor hzero'
  have he : F.ontoFactor ≫ e = G.ontoFactor := Abelian.comp_epiDesc _ _ _
  have he' : G.ontoFactor ≫ e' = F.ontoFactor := Abelian.comp_epiDesc _ _ _
  refine ofSpan_eq_iff.mpr ⟨⟨e, e', ?_, ?_⟩, ?_, ?_⟩
  · exact (cancel_epi F.ontoFactor).mp (by rw [← Category.assoc, he, he', Category.comp_id])
  · exact (cancel_epi G.ontoFactor).mp (by rw [← Category.assoc, he', he, Category.comp_id])
  · exact (cancel_epi F.ontoFactor).mp (by rw [← Category.assoc, he, F.left, G.left])
  · exact (cancel_epi F.ontoFactor).mp (by rw [← Category.assoc, he, hr])

private theorem exists_factor (hD : Usual D) {X Y M : QuillenCategory D}
    (S : QuillenCategory.Span D X.obj M.obj) (T : QuillenCategory.Span D Y.obj M.obj)
    (hl : (layers T).1 ≤ (layers S).1) (hu : (layers S).2 ≤ (layers T).2) :
    ∃ f : X ⟶ Y, f ≫ ofSpan T = ofSpan S := by
  letI := leg_mono S.wr
  letI := leg_mono T.wr
  letI := leg_epi S.wl
  letI := leg_epi T.wl
  let a := Subobject.ofMkLEMk S.r T.r hu
  have ha : a ≫ T.r = S.r := Subobject.ofMkLEMk_comp hu
  letI : Mono a := mono_of_mono_fac ha
  let d := Subobject.ofMkLEMk (kernel.ι T.l ≫ T.r) (kernel.ι S.l ≫ S.r) hl
  let k := d ≫ kernel.ι S.l
  have hk : k ≫ a = kernel.ι T.l := by
    apply (cancel_mono T.r).mp
    simpa only [k, Category.assoc, ha] using Subobject.ofMkLEMk_comp hl
  let b := factorThruImage (a ≫ T.l)
  let i := image.ι (a ≫ T.l)
  have hb : b ≫ i = a ≫ T.l := image.fac _
  have hz : kernel.ι b ≫ S.l = 0 := by
    have ht : (kernel.ι b ≫ a) ≫ T.l = 0 := by
      calc
        (kernel.ι b ≫ a) ≫ T.l = kernel.ι b ≫ (b ≫ i) := by rw [Category.assoc, hb]
        _ = 0 := by rw [← Category.assoc, kernel.condition, zero_comp]
    let t := kernel.lift T.l (kernel.ι b ≫ a) ht
    have he : kernel.ι b = t ≫ k := by
      apply (cancel_mono a).mp
      rw [Category.assoc, hk, kernel.lift_ι]
    rw [he]
    simp [k]
  let f := Abelian.epiDesc b S.l hz
  have hf : b ≫ f = S.l := Abelian.comp_epiDesc _ _ _
  letI : Epi f := epi_of_epi_fac hf
  let H := abelianSpan hD f i
  let sq := pullback_of_contains_kernel hb k hk
  refine ⟨ofSpan H, ?_⟩
  rw [comp_of_pullback H T sq]
  exact ofSpan_eq_iff.mpr ⟨Iso.refl _, by simpa [spanOfPullback, H, abelianSpan] using hf.symm,
    by simpa [spanOfPullback] using ha.symm⟩

/-- Between two arrows with fixed codomain in the abelian Q-category, a
factorization is unique and exists precisely in the layer order. -/
private theorem layer_order (hD : Usual D) {X Y M : QuillenCategory D}
    (S : QuillenCategory.Span D X.obj M.obj) (T : QuillenCategory.Span D Y.obj M.obj) :
    (∃! f : X ⟶ Y, f ≫ ofSpan T = ofSpan S) ↔
      (layers T).1 ≤ (layers S).1 ∧ (layers S).2 ≤ (layers T).2 := by
  constructor
  · rintro ⟨f, hf, _⟩
    obtain ⟨H, rfl⟩ := exists_span f
    exact layers_of_factor H hf
  · rintro ⟨hl, hu⟩
    obtain ⟨f, hf⟩ := exists_factor hD S T hl hu
    refine ⟨f, hf, ?_⟩
    intro g hg
    obtain ⟨H, rfl⟩ := exists_span g
    obtain ⟨H', rfl⟩ := exists_span f
    exact factor_unique hg hf

private theorem factor_hom_ext {X Y M : QuillenCategory D}
    {a : X ⟶ M} {b : Y ⟶ M} {f g : X ⟶ Y}
    (hf : f ≫ b = a) (hg : g ≫ b = a) : f = g := by
  obtain ⟨S, rfl⟩ := exists_span a
  obtain ⟨T, rfl⟩ := exists_span b
  obtain ⟨H, rfl⟩ := exists_span f
  obtain ⟨H', rfl⟩ := exists_span g
  exact factor_unique hf hg

private def iso_of_same_layers (hD : Usual D) {X Y M : QuillenCategory D}
    (S : QuillenCategory.Span D X.obj M.obj) (T : QuillenCategory.Span D Y.obj M.obj)
    (h : layers S = layers T) : { e : X ≅ Y // e.hom ≫ ofSpan T = ofSpan S } := by
  have hl := congrArg Prod.fst h
  have hu := congrArg Prod.snd h
  let f := (exists_factor hD S T hl.ge hu.le).choose
  let g := (exists_factor hD T S hl.le hu.ge).choose
  have hf : f ≫ ofSpan T = ofSpan S := (exists_factor hD S T hl.ge hu.le).choose_spec
  have hg : g ≫ ofSpan S = ofSpan T := (exists_factor hD T S hl.le hu.ge).choose_spec
  exact ⟨⟨f, g, factor_hom_ext (by rw [Category.assoc, hg, hf]) (by simp),
    factor_hom_ext (by rw [Category.assoc, hf, hg]) (by simp)⟩, hf⟩

private def span_of_layer (hD : Usual D) {M : E} {L U : Subobject M} (h : L ≤ U) :
    Σ X : QuillenCategory D, {S : QuillenCategory.Span D X.obj M // layers S = (L, U)} := by
  let j := Subobject.ofLE L U h
  let S := abelianSpan hD (cokernel.π j) U.arrow
  refine ⟨⟨cokernel j⟩, S, Prod.ext ?_ (Subobject.mk_arrow U)⟩
  change Subobject.mk (kernel.ι (cokernel.π j) ≫ U.arrow) = L
  let K := Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel j)
  let e : kernel (cokernel.π j) ≅ (L : E) := (limit.isLimit _).conePointUniqueUpToIso K
  have he : e.hom ≫ j = kernel.ι (cokernel.π j) :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ K WalkingParallelPair.zero
  calc
    _ = Subobject.mk L.arrow := Subobject.mk_eq_mk_of_comm _ _ e (by
      rw [← Subobject.ofLE_arrow h, ← Category.assoc, he])
    _ = L := Subobject.mk_arrow L

end AbelianSpans


section ExactFunctor

private theorem induced_eq_map {E : Type u} [Category.{v} E] [Preadditive E]
    [HasFiniteBiproducts E] {D : Type u'} [Category.{v'} D] [Preadditive D]
    [HasFiniteBiproducts D] {EA : ExactStructure E} {ED : ExactStructure D}
    {F : E ⥤ D} {h : EA.IsExactFunctor ED F}
    {QF : QuillenCategory EA ⥤ QuillenCategory ED} (hQF : Specs.C03.IsInduced h QF) :
    QF = QuillenCategory.map h := by
  refine Functor.hext hQF.1 ?_
  intro X Y f
  obtain ⟨S, rfl⟩ := exists_span f
  exact hQF.2 S

private theorem exact_of_preserves {E : Type u} [Category.{v} E] [Abelian E]
    {D : Type u'} [Category.{v'} D] [Abelian D] {EA : ExactStructure E} {ED : ExactStructure D}
    (hA : Usual EA) (hD : Usual ED) (F : E ⥤ D)
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] : EA.IsExactFunctor ED F := by
  letI : F.Additive := Functor.additive_of_preserves_binary_products F
  exact ⟨inferInstance, fun {_} h => (hD _).mpr (((hA _).mp h).map_of_exact F)⟩

end ExactFunctor

section Quotient

open SerreQuotient

variable {A : Type u} [Category.{v} A] [Abelian A] (P : ObjectProperty A) [P.IsSerreClass]
variable {EA : ExactStructure A} {ED : ExactStructure (Quotient P)}

open private subobjectImage_mk from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Localization.SerreQuotient

private theorem map_subobject_mono {M : A} :
    Monotone (subobjectImage P (M := M)) := by
  intro U V h
  exact Subobject.mk_le_mk_of_comm ((s P).map (Subobject.ofLE U V h)) (by
    rw [← Functor.map_comp, Subobject.ofLE_arrow])

private theorem map_subobject_inf {M : A} (U V : Subobject M) :
    subobjectImage P (U ⊓ V) = subobjectImage P U ⊓ subobjectImage P V := by
  apply le_antisymm (le_inf (map_subobject_mono P inf_le_left) (map_subobject_mono P inf_le_right))
  let W := subobjectImage P U ⊓ subobjectImage P V
  let a := Subobject.ofLEMk W ((s P).map U.arrow) inf_le_left
  let b := Subobject.ofLEMk W ((s P).map V.arrow) inf_le_right
  have ha : a ≫ (s P).map U.arrow = W.arrow := Subobject.ofLEMk_comp _
  have hb : b ≫ (s P).map V.arrow = W.arrow := Subobject.ofLEMk_comp _
  let sq := (Subobject.inf_isPullback U V).map (s P)
  apply Subobject.le_mk_of_comm (sq.lift a b (ha.trans hb.symm))
  calc
    _ = sq.lift a b (ha.trans hb.symm) ≫
        (s P).map (Subobject.ofLE (U ⊓ V) U inf_le_left) ≫ (s P).map U.arrow := by
          rw [← Functor.map_comp, Subobject.ofLE_arrow]
    _ = W.arrow := by rw [← Category.assoc, sq.lift_fst, ha]

private theorem map_subobject_sup {M : A} (U V : Subobject M) :
    subobjectImage P (U ⊔ V) = subobjectImage P U ⊔ subobjectImage P V := by
  apply le_antisymm _ (sup_le (map_subobject_mono P le_sup_left) (map_subobject_mono P le_sup_right))
  let W := subobjectImage P U ⊔ subobjectImage P V
  let a := Subobject.ofMkLE ((s P).map U.arrow) W le_sup_left
  let b := Subobject.ofMkLE ((s P).map V.arrow) W le_sup_right
  have ha : a ≫ W.arrow = (s P).map U.arrow := Subobject.ofMkLE_arrow _
  have hb : b ≫ W.arrow = (s P).map V.arrow := Subobject.ofMkLE_arrow _
  let F := Subobject.supMonoFactorisation U V
  let q := F.e
  let e := Subobject.supIsoImage U V
  have he : factorThruImage (coprod.desc U.arrow V.arrow) ≫ e.inv = q :=
    IsImage.e_isoExt_inv _ _
  letI : Epi q := by rw [← he]; infer_instance
  letI : Epi ((s P).map q) := (s P).map_epi q
  let C := isColimitOfHasBinaryCoproductOfPreservesColimit (s P) (U : A) (V : A)
  let d := C.desc (BinaryCofan.mk a b)
  have hq : q ≫ (U ⊔ V).arrow = coprod.desc U.arrow V.arrow := F.fac
  have hd : d ≫ W.arrow = (s P).map q ≫ (s P).map (U ⊔ V).arrow := by
    apply BinaryCofan.IsColimit.hom_ext C
    · change (s P).map coprod.inl ≫ _ = (s P).map coprod.inl ≫ _
      rw [← Category.assoc]
      have hCa : (s P).map coprod.inl ≫ d = a := C.fac (BinaryCofan.mk a b) ⟨WalkingPair.left⟩
      rw [hCa, ha, ← Functor.map_comp, ← Functor.map_comp, hq, coprod.inl_desc]
    · change (s P).map coprod.inr ≫ _ = (s P).map coprod.inr ≫ _
      rw [← Category.assoc]
      have hCb : (s P).map coprod.inr ≫ d = b := C.fac (BinaryCofan.mk a b) ⟨WalkingPair.right⟩
      rw [hCb, hb, ← Functor.map_comp, ← Functor.map_comp, hq, coprod.inr_desc]
  have hz : kernel.ι ((s P).map q) ≫ d = 0 := by
    apply (cancel_mono W.arrow).mp
    rw [Category.assoc, hd, ← Category.assoc, kernel.condition, zero_comp, zero_comp]
  apply Subobject.mk_le_of_comm (Abelian.epiDesc ((s P).map q) d hz)
  apply (cancel_epi ((s P).map q)).mp
  rw [← Category.assoc, Abelian.comp_epiDesc, hd]

private theorem layers_map {h : EA.IsExactFunctor ED (s P)} {X M : A}
    (S : QuillenCategory.Span EA X M) :
    layers (mapSpan h S) =
      (subobjectImage P (layers S).1, subobjectImage P (layers S).2) := by
  letI := leg_mono S.wr
  letI := leg_mono (mapSpan h S).wr
  apply Prod.ext
  · change Subobject.mk (kernel.ι ((s P).map S.l) ≫ (s P).map S.r) =
      subobjectImage P (Subobject.mk (kernel.ι S.l ≫ S.r))
    rw [subobjectImage_mk]
    exact Subobject.mk_eq_mk_of_comm _ _ (PreservesKernel.iso (s P) S.l).symm (by
      rw [Functor.map_comp, Iso.symm_hom, PreservesKernel.iso_inv_ι_assoc])
  · exact (subobjectImage_mk P S.r).symm

variable {P} {h : EA.IsExactFunctor ED (s P)} {V : Quotient P}
variable {m : Comma (QuillenCategory.map h) V}

private abbrev OverMark (h : EA.IsExactFunctor ED (s P)) (V : Quotient P)
    (m : Comma (QuillenCategory.map h) V) :=
  CostructuredArrow (inclusion (QuillenCategory.map h) V) m

private def arrowSpan (x : OverMark h V m) :
    QuillenCategory.Span EA x.left.obj.right.obj m.right.obj :=
  (exists_span x.hom.right).choose

private theorem arrowSpan_spec (x : OverMark h V m) : ofSpan (arrowSpan x) = x.hom.right :=
  (exists_span x.hom.right).choose_spec

private theorem layer_eq_of_iso_factor {E : Type u} [Category.{v} E] [Abelian E]
    {D : ExactStructure E} {X Y M : QuillenCategory D}
    {S : QuillenCategory.Span D X.obj M.obj} {T : QuillenCategory.Span D Y.obj M.obj}
    {f : X ⟶ Y} (hi : IsIso f) (hf : f ≫ ofSpan T = ofSpan S) : layers S = layers T := by
  letI := hi
  have hg : inv f ≫ ofSpan S = ofSpan T := by rw [← hf, IsIso.inv_hom_id_assoc]
  obtain ⟨H, hH⟩ := exists_span f
  obtain ⟨G, hG⟩ := exists_span (inv f)
  obtain ⟨hl, hu⟩ := layers_of_factor (S := S) (T := T) H (by rwa [hH])
  obtain ⟨hl', hu'⟩ := layers_of_factor (S := T) (T := S) G (by rwa [hG])
  exact Prod.ext (le_antisymm hl' hl) (le_antisymm hu hu')

private theorem mapped_layers (S : QuillenCategory.Span ED V ((s P).obj m.right.obj))
    (hS : ofSpan S = m.hom) (x : OverMark h V m) :
    layers (mapSpan h (arrowSpan x)) = layers S := by
  symm
  refine layer_eq_of_iso_factor (S := S) (T := mapSpan h (arrowSpan x)) (f := x.left.obj.hom)
    x.left.property ?_
  change x.left.obj.hom ≫ (QuillenCategory.map h).map (ofSpan (arrowSpan x)) =
    (ofSpan S : (⟨V⟩ : QuillenCategory ED) ⟶ (QuillenCategory.map h).obj m.right)
  rw [arrowSpan_spec]
  exact (StructuredArrow.w x.hom).trans hS.symm

private def liftOfArrow (S : QuillenCategory.Span ED V ((s P).obj m.right.obj))
    (hS : ofSpan S = m.hom) (x : OverMark h V m) :
    Lifts P m.right.obj (layers S).1 (layers S).2 := by
  have he := mapped_layers S hS x
  rw [layers_map P] at he
  exact ⟨(OrderDual.toDual (layers (arrowSpan x)).1, (layers (arrowSpan x)).2),
    layers_nested _, congrArg Prod.fst he, congrArg Prod.snd he⟩

private theorem arrow_relation {x y : OverMark h V m} (f : x ⟶ y) :
    f.left.hom.right ≫ ofSpan (arrowSpan y) = ofSpan (arrowSpan x) := by
  rw [arrowSpan_spec, arrowSpan_spec]
  exact congrArg StructuredArrow.Hom.right (CostructuredArrow.w f)

private theorem lift_mono (S : QuillenCategory.Span ED V ((s P).obj m.right.obj))
    (hS : ofSpan S = m.hom) {x y : OverMark h V m} (f : x ⟶ y) :
    liftOfArrow S hS x ≤ liftOfArrow S hS y := by
  obtain ⟨T, hT⟩ := exists_span f.left.hom.right
  exact layers_of_factor T (by rw [hT]; exact arrow_relation f)

private def liftFunctor (S : QuillenCategory.Span ED V ((s P).obj m.right.obj))
    (hS : ofSpan S = m.hom) :
    OverMark h V m ⥤ Lifts P m.right.obj (layers S).1 (layers S).2 where
  obj := liftOfArrow S hS
  map f := homOfLE (lift_mono S hS f)

private theorem liftFunctor_faithful (S : QuillenCategory.Span ED V ((s P).obj m.right.obj))
    (hS : ofSpan S = m.hom) : (liftFunctor S hS).Faithful where
  map_injective {x y} {f g} _ := by
    apply CostructuredArrow.ext
    apply ObjectProperty.hom_ext
    apply StructuredArrow.ext
    exact factor_hom_ext (arrow_relation f) (arrow_relation g)

private theorem liftFunctor_full (hA : Usual EA)
    (S : QuillenCategory.Span ED V ((s P).obj m.right.obj))
    (hS : ofSpan S = m.hom) : (liftFunctor S hS).Full where
  map_surjective {x y} f := by
    have hle := leOfHom f
    obtain ⟨g, hg, _⟩ :=
      (layer_order hA (arrowSpan x) (arrowSpan y)).mpr ⟨hle.1, hle.2⟩
    rw [arrowSpan_spec, arrowSpan_spec] at hg
    have hw : x.left.obj.hom ≫ (QuillenCategory.map h).map g = y.left.obj.hom := by
      apply factor_hom_ext (b := (QuillenCategory.map h).map y.hom.right) (a := m.hom)
      · rw [Category.assoc, ← Functor.map_comp, hg]
        exact StructuredArrow.w x.hom
      · exact StructuredArrow.w y.hom
    refine ⟨CostructuredArrow.homMk (ObjectProperty.homMk (StructuredArrow.homMk g hw)) ?_,
      Subsingleton.elim _ _⟩
    exact StructuredArrow.ext _ _ hg

private theorem liftFunctor_essSurj (hA : Usual EA) (hD : Usual ED)
    (S : QuillenCategory.Span ED V ((s P).obj m.right.obj))
    (hS : ofSpan S = m.hom) : (liftFunctor S hS).EssSurj where
  mem_essImage t := by
    obtain ⟨X, T, hT⟩ := span_of_layer hA t.property.1
    have he : layers S = layers (mapSpan h T) := by
      rw [layers_map P, hT]
      exact (Prod.ext t.property.2.1 t.property.2.2).symm
    let e := iso_of_same_layers hD S (mapSpan h T) he
    have hIso : IsIso e.val.hom := e.val.isIso_hom
    let x : Marked (QuillenCategory.map h) V := ⟨StructuredArrow.mk e.val.hom, hIso⟩
    have he' : e.val.hom ≫ (QuillenCategory.map h).map (ofSpan T) = m.hom := by
      rw [map_ofSpan, ← hS]
      exact e.property
    let y : OverMark h V m := CostructuredArrow.mk (Y := x) (StructuredArrow.homMk (ofSpan T) he')
    have hy : ofSpan (arrowSpan y) = ofSpan T := arrowSpan_spec y
    have hxy : layers (arrowSpan y) = layers T :=
      layer_eq_of_iso_factor (S := arrowSpan y) (T := T) (f := 𝟙 X)
        (IsIso.id X) ((Category.id_comp _).trans hy.symm)
    exact ⟨y, ⟨eqToIso (Subtype.ext (by
      change (OrderDual.toDual (layers (arrowSpan y)).1, (layers (arrowSpan y)).2) = t.val
      rw [hxy, hT]
      rfl))⟩⟩

private def liftEquivalence (hA : Usual EA) (hD : Usual ED)
    (S : QuillenCategory.Span ED V ((s P).obj m.right.obj))
    (hS : ofSpan S = m.hom) :
    OverMark h V m ≌ Lifts P m.right.obj (layers S).1 (layers S).2 := by
  letI : (liftFunctor S hS).IsEquivalence :=
    ⟨liftFunctor_faithful S hS, liftFunctor_full hA S hS, liftFunctor_essSurj hA hD S hS⟩
  exact (liftFunctor S hS).asEquivalence

theorem layerComparison : LayerComparison.{u,v} := by
  intro A _ _ P _ EA ED hA hD h Qs hQs
  have hQs_eq := induced_eq_map hQs
  subst Qs
  intro V m S hS
  change Nonempty (OverMark h V m ≌ Lifts P m.right.obj
    ((Subobject.map (𝟙 _)).obj (layers S).1) ((Subobject.map (𝟙 _)).obj (layers S).2))
  exact (congrArg₂ (fun L U => Nonempty (OverMark h V m ≌ Lifts P m.right.obj L U))
    (Subobject.map_id (layers S).1) (Subobject.map_id (layers S).2)).mpr
      ⟨liftEquivalence hA hD S hS⟩


private def joinLifts {M : A} {L U : Subobject ((s P).obj M)} (x y : Lifts P M L U) :
    Lifts P M L U := by
  refine ⟨(OrderDual.toDual (OrderDual.ofDual x.val.1 ⊓ OrderDual.ofDual y.val.1),
    x.val.2 ⊔ y.val.2), inf_le_left.trans (x.property.1.trans le_sup_left), ?_, ?_⟩
  · change subobjectImage P (_ ⊓ _) = _
    exact (map_subobject_inf P _ _).trans
      ((congrArg₂ (· ⊓ ·) x.property.2.1 y.property.2.1).trans (inf_idem L))
  · change subobjectImage P (_ ⊔ _) = _
    exact (map_subobject_sup P _ _).trans
      ((congrArg₂ (· ⊔ ·) x.property.2.2 y.property.2.2).trans (sup_idem U))

private theorem le_joinLifts_left {M : A} {L U : Subobject ((s P).obj M)} (x y : Lifts P M L U) :
    x ≤ joinLifts x y := by
  change (OrderDual.ofDual x.val.1 ⊓ OrderDual.ofDual y.val.1 ≤ OrderDual.ofDual x.val.1) ∧
    x.val.2 ≤ x.val.2 ⊔ y.val.2
  exact ⟨inf_le_left, le_sup_left⟩

private theorem le_joinLifts_right {M : A} {L U : Subobject ((s P).obj M)} (x y : Lifts P M L U) :
    y ≤ joinLifts x y := by
  change (OrderDual.ofDual x.val.1 ⊓ OrderDual.ofDual y.val.1 ≤ OrderDual.ofDual y.val.1) ∧
    y.val.2 ≤ x.val.2 ⊔ y.val.2
  exact ⟨inf_le_right, le_sup_right⟩

private theorem joinLifts_mono {M : A} {L U : Subobject ((s P).obj M)} (x : Lifts P M L U) :
    Monotone (joinLifts x) := by
  intro y z hz
  change (OrderDual.ofDual x.val.1 ⊓ OrderDual.ofDual z.val.1 ≤
    OrderDual.ofDual x.val.1 ⊓ OrderDual.ofDual y.val.1) ∧
    x.val.2 ⊔ y.val.2 ≤ x.val.2 ⊔ z.val.2
  exact ⟨inf_le_inf le_rfl hz.1, sup_le_sup le_rfl hz.2⟩

open private classifyingMap classifyingMap_id classifyingMap_const
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

private theorem overMark_contractible (hA : Usual EA) (hD : Usual ED) :
    ContractibleSpace (TopologyModelSpec.classifyingSpace.obj (Cat.of (OverMark h V m))) := by
  obtain ⟨S, hS⟩ := exists_span m.hom
  let e := liftEquivalence hA hD S hS
  obtain ⟨L, U, hLU, hL, hU⟩ :=
    lift_nested_subobjects P _ _ (layers_nested S)
  let t : Lifts P m.right.obj (layers S).1 (layers S).2 := ⟨(OrderDual.toDual L, U), hLU, hL, hU⟩
  let J := (joinLifts_mono t).functor
  let C := OverMark h V m
  let F : C ⥤ C := e.functor ⋙ J ⋙ e.inverse
  let d : C := e.inverse.obj t
  let α : 𝟭 _ ⟶ J :=
    { app := fun x => homOfLE (le_joinLifts_right t x)
      naturality := fun _ _ _ => Subsingleton.elim _ _ }
  let η : 𝟭 C ⟶ F :=
    e.unitIso.hom ≫ Functor.whiskerLeft e.functor (Functor.whiskerRight α e.inverse)
  let ε : (Functor.const C).obj d ⟶ F :=
    { app := fun x => e.inverse.map (homOfLE (le_joinLifts_left t (e.functor.obj x)))
      naturality := by
        intro x y f
        change 𝟙 d ≫ _ = _ ≫ e.inverse.map _
        refine (Category.id_comp _).trans ?_
        exact (congrArg (fun g => e.inverse.map g) (Subsingleton.elim _ _)).trans
          (Functor.map_comp e.inverse _ _) }
  have H := (Topology.classifyingNatTrans η).trans (Topology.classifyingNatTrans ε).symm
  change (classifyingMap (𝟭 C)).Homotopic (classifyingMap ((Functor.const C).obj d)) at H
  rw [classifyingMap_id, classifyingMap_const] at H
  exact (contractible_iff_id_nullhomotopic _).2 ⟨_, H⟩

theorem inclusionWeakEquivalence : InclusionWeakEquivalence.{u,v} := by
  intro A _ _ P _ EA ED hA hD h Qs hQs V
  have he := induced_eq_map hQs
  subst Qs
  apply QuillenA.costructuredArrowCriterion (inclusion (QuillenCategory.map h) V)
  intro m
  exact overMark_contractible hA hD

end Quotient


section Zero

open SerreQuotient

variable {A : Type u} [Category.{v} A] [Abelian A]
  {P : ObjectProperty A} [P.IsSerreClass]
  {EA : ExactStructure A} {EB : ExactStructure (Subcategory P)}
  {ED : ExactStructure (Quotient P)}
  {hs : EA.IsExactFunctor ED (s P)} {hi : EB.IsExactFunctor EA (SerreQuotient.inclusion P)}

private theorem zero_hom_ext {E : Type u} [Category.{v} E] [Abelian E]
    {D : ExactStructure E} {X Y : QuillenCategory D} (hY : IsZero Y.obj) (f g : X ⟶ Y) :
    f = g := by
  obtain ⟨S, rfl⟩ := exists_span f
  obtain ⟨T, rfl⟩ := exists_span g
  letI := leg_mono S.wr
  letI := leg_mono T.wr
  have hS := IsZero.of_mono S.r hY
  have hT := IsZero.of_mono T.r hY
  exact ofSpan_eq_iff.mpr ⟨hS.iso hT, hS.eq_of_src _ _, hS.eq_of_src _ _⟩

private def zeroMark (X : QuillenCategory EB) :
    (⟨(0 : Quotient P)⟩ : QuillenCategory ED) ≅
      (QuillenCategory.map hs).obj ((QuillenCategory.map hi).obj X) :=
  ofIso ((isZero_zero (Quotient P)).iso ((isZero_obj_iff P X.obj.obj).2 X.obj.property))

private def compareZero (hs : EA.IsExactFunctor ED (s P))
    (hi : EB.IsExactFunctor EA (SerreQuotient.inclusion P)) :
    QuillenCategory EB ⥤ Marked (QuillenCategory.map hs) (0 : Quotient P) where
  obj X := ⟨StructuredArrow.mk (zeroMark (hs := hs) (hi := hi) X).hom, (zeroMark X).isIso_hom⟩
  map {X Y} f := ObjectProperty.homMk (StructuredArrow.homMk ((QuillenCategory.map hi).map f)
    (zero_hom_ext ((isZero_obj_iff P Y.obj.obj).2 Y.obj.property) _ _))
  map_id X := by
    apply ObjectProperty.hom_ext
    apply StructuredArrow.ext
    exact (QuillenCategory.map hi).map_id X
  map_comp f g := by
    apply ObjectProperty.hom_ext
    apply StructuredArrow.ext
    exact (QuillenCategory.map hi).map_comp f g

private theorem qInclusion_faithful (hi : EB.IsExactFunctor EA (SerreQuotient.inclusion P)) :
    (QuillenCategory.map hi).Faithful where
  map_injective {X Y} {f g} hfg := by
    obtain ⟨S, rfl⟩ := exists_span f
    obtain ⟨T, rfl⟩ := exists_span g
    have hf : ofSpan (mapSpan hi S) = ofSpan (mapSpan hi T) := hfg
    obtain ⟨e, hl, hr⟩ := ofSpan_eq_iff.mp hf
    let e' := P.fullyFaithfulι.preimageIso e
    refine ofSpan_eq_iff.mpr ⟨e', ?_, ?_⟩
    · apply P.ι.map_injective
      have he : P.ι.map e'.hom = e.hom := P.fullyFaithfulι.map_preimage e.hom
      rw [Functor.map_comp, he]
      exact hl
    · apply P.ι.map_injective
      have he : P.ι.map e'.hom = e.hom := P.fullyFaithfulι.map_preimage e.hom
      rw [Functor.map_comp, he]
      exact hr

private theorem qInclusion_full (hi : EB.IsExactFunctor EA (SerreQuotient.inclusion P))
    (hB : Usual EB) : (QuillenCategory.map hi).Full where
  map_surjective {X Y} f := by
    obtain ⟨S, rfl⟩ := exists_span f
    letI := leg_mono S.wr
    letI := leg_epi S.wl
    let W : Subcategory P := ⟨S.apex, P.prop_of_mono S.r Y.obj.property⟩
    let l : W ⟶ X.obj := ObjectProperty.homMk S.l
    let r : W ⟶ Y.obj := ObjectProperty.homMk S.r
    letI : Epi l := P.ι.epi_of_epi_map (f := l) (leg_epi S.wl)
    letI : Mono r := P.ι.mono_of_mono_map (f := r) (leg_mono S.wr)
    let T := abelianSpan hB l r
    refine ⟨ofSpan T, ?_⟩
    change ofSpan (mapSpan hi T) = ofSpan S
    exact ofSpan_eq_iff.mpr ⟨Iso.refl _, Category.id_comp _, Category.id_comp _⟩

private theorem compareZero_faithful (hs : EA.IsExactFunctor ED (s P))
    (hi : EB.IsExactFunctor EA (SerreQuotient.inclusion P)) : (compareZero hs hi).Faithful where
  map_injective hfg := by
    letI := qInclusion_faithful hi
    exact (QuillenCategory.map hi).map_injective (congrArg (fun t => t.hom.right) hfg)

private theorem compareZero_full (hs : EA.IsExactFunctor ED (s P))
    (hi : EB.IsExactFunctor EA (SerreQuotient.inclusion P)) (hB : Usual EB) :
    (compareZero hs hi).Full where
  map_surjective f := by
    letI := qInclusion_full hi hB
    obtain ⟨g, hg⟩ := (QuillenCategory.map hi).map_surjective f.hom.right
    refine ⟨g, ?_⟩
    apply ObjectProperty.hom_ext
    apply StructuredArrow.ext
    exact hg

private theorem compareZero_essSurj (hs : EA.IsExactFunctor ED (s P))
    (hi : EB.IsExactFunctor EA (SerreQuotient.inclusion P)) : (compareZero hs hi).EssSurj where
  mem_essImage y := by
    letI : IsIso y.obj.hom := y.property
    obtain ⟨e, _, _⟩ := (isIso_iff_existsUnique y.obj.hom).mp y.property
    have hz : IsZero ((s P).obj y.obj.right.obj) :=
      (isZero_zero _).of_iso e.symm
    let X : QuillenCategory EB := ⟨⟨y.obj.right.obj, (isZero_obj_iff P _).mp hz⟩⟩
    have hX : ((QuillenCategory.map hi).obj X) = y.obj.right := by
      change (⟨y.obj.right.obj⟩ : QuillenCategory EA) = y.obj.right
      rfl
    refine ⟨X, ⟨?_⟩⟩
    apply ObjectProperty.isoMk
    exact StructuredArrow.isoMk (eqToIso hX) (zero_hom_ext hz _ _)

/-- At zero the marked objects give the Serre subcategory, over the ambient Q-category. -/
theorem zeroComparison : ZeroComparison.{u,v} := by
  intro A _ _ P _ _ EA EB ED hA hB hD hs hi Qs hQs Qi hQi
  have hse := induced_eq_map hQs
  have hie := induced_eq_map hQi
  subst Qs
  subst Qi
  letI : (compareZero hs hi).IsEquivalence :=
    ⟨compareZero_faithful hs hi, compareZero_full hs hi hB, compareZero_essSurj hs hi⟩
  exact ⟨(compareZero hs hi).asEquivalence, rfl⟩

end Zero


section Canonical

open SerreQuotient
open ExactStructure (abelianExactStructure)

variable {A : Type u} [Category.{v} A] [Abelian A] (P : ObjectProperty A) [P.IsSerreClass]

/-- The usual abelian exact structures make the Serre quotient functor exact. -/
theorem quotientExactFunctor :
    (abelianExactStructure A).IsExactFunctor (abelianExactStructure (Quotient P)) (s P) :=
  exact_of_preserves (fun _ => Iff.rfl) (fun _ => Iff.rfl) (s P)

/-- The Serre inclusion is exact for the usual abelian exact structures. -/
theorem subcategoryExactFunctor :
    (abelianExactStructure (Subcategory P)).IsExactFunctor (abelianExactStructure A)
      (SerreQuotient.inclusion P) := by
  letI := (inclusion_exact P).1
  letI := (inclusion_exact P).2
  exact exact_of_preserves (fun _ => Iff.rfl) (fun _ => Iff.rfl) _

/-- Quillen's functor induced by the Serre quotient. -/
abbrev quotientQ := QuillenCategory.map (quotientExactFunctor P)

/-- Quillen's functor induced by the Serre inclusion. -/
abbrev subcategoryQ := QuillenCategory.map (subcategoryExactFunctor P)

/-- The marking comparison for the usual exact structures. -/
theorem quotientMarkingWeakEquivalence (V : Quotient P) :
    TopologyModelSpec.IsWeakEquivalence
      (TopologyModelSpec.classifyingSpace.map (inclusion (quotientQ P) V).toCatHom).hom :=
  inclusionWeakEquivalence P (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    (induced_map (quotientExactFunctor P)) V

/-- The zero marking comparison for the usual exact structures. -/
theorem zeroMarkingEquivalence :
    ∃ e : QuillenCategory (abelianExactStructure (Subcategory P)) ≌
      Marked (quotientQ P) (0 : Quotient P),
      e.functor ⋙ inclusion (quotientQ P) _ ⋙ StructuredArrow.proj _ (quotientQ P) = subcategoryQ P :=
  zeroComparison P (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    (induced_map (quotientExactFunctor P)) (induced_map (subcategoryExactFunctor P))

end Canonical

end

end KTheoryFoundations.MarkedQuotientObjects
