import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Devissage.LayerContraction
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.QuillenCategory
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization
import Batteries.Tactic.OpenPrivate

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject Topology

universe u v

set_option backward.isDefEq.respectTransparency false

namespace KTheoryFoundations.Devissage

noncomputable section

attribute [local instance] Abelian.hasFiniteBiproducts

variable {A B : Type u} [Category.{v} A] [Category.{v} B] [Abelian A] [Abelian B]
variable {F : A ⥤ B}

omit [Abelian A] [Abelian B] in
private theorem inImage_of_iso {X Y : B} (e : X ≅ Y) (h : InImage F X) : InImage F Y := by
  obtain ⟨T, ⟨i⟩⟩ := h
  exact ⟨T, ⟨i ≪≫ e⟩⟩

private theorem inImage_biprod [F.Additive] {X Y : B}
    (hX : InImage F X) (hY : InImage F Y) : InImage F (X ⊞ Y) := by
  obtain ⟨P, ⟨e⟩⟩ := hX
  obtain ⟨Q, ⟨d⟩⟩ := hY
  let := preservesBinaryBiproducts_of_preservesBinaryProducts F
  exact ⟨P ⊞ Q, ⟨F.mapBiprod P Q ≪≫ biprod.mapIso e d⟩⟩

private abbrev layerπ {M : B} {L U : Subobject M} (h : L ≤ U) :
    (U : B) ⟶ cokernel (Subobject.ofLE L U h) := cokernel.π (Subobject.ofLE L U h)

private theorem factors_iff_quotient_zero {M X : B} {L U : Subobject M}
    (h : L ≤ U) (f : X ⟶ (U : B)) :
    L.Factors (f ≫ U.arrow) ↔ f ≫ layerπ h = 0 := by
  constructor
  · intro hf
    let g := L.factorThru _ hf
    have hg : g ≫ L.arrow = f ≫ U.arrow := L.factorThru_arrow _ hf
    have he : g ≫ Subobject.ofLE L U h = f := by
      apply (cancel_mono U.arrow).mp
      rw [Category.assoc, Subobject.ofLE_arrow]
      exact hg
    change f ≫ cokernel.π (Subobject.ofLE L U h) = 0
    rw [← he, Category.assoc, cokernel.condition, comp_zero]
  · intro hf
    refine (Subobject.factors_iff _ _).mpr
      ⟨Abelian.monoLift (Subobject.ofLE L U h) f hf, ?_⟩
    change Abelian.monoLift (Subobject.ofLE L U h) f hf ≫ L.arrow = _
    conv_lhs => rw [← Subobject.ofLE_arrow h]
    rw [← Category.assoc, Abelian.monoLift_comp]

private theorem mono_of_epi_comp_kernel_zero {X Y Z : B} {q : X ⟶ Y} [Epi q]
    {d : Y ⟶ Z} {f : X ⟶ Z} (h : q ≫ d = f) (hk : kernel.ι f ≫ q = 0) : Mono d := by
  apply Abelian.mono_of_kernel_ι_eq_zero
  let a := pullback.fst q (kernel.ι d)
  let b := pullback.snd q (kernel.ι d)
  have hw : a ≫ q = b ≫ kernel.ι d := pullback.condition
  have hzero : a ≫ f = 0 := by rw [← h, ← Category.assoc, hw]; simp
  have hq : a ≫ q = 0 := by
    rw [← kernel.lift_ι f a hzero, Category.assoc, hk, comp_zero]
  exact (cancel_epi b).mp (hw.symm.trans (hq.trans comp_zero.symm))

omit [Abelian A] in
private theorem quotient_mem_of_embedding (hc : ClosedUnderSubquotients F)
    {M X : B} {L U : Subobject M} (h : L ≤ U) (f : (U : B) ⟶ X)
    (hf : ∀ {Z : B} (g : Z ⟶ (U : B)), g ≫ f = 0 ↔ L.Factors (g ≫ U.arrow))
    (hx : InImage F X) : InImage F (layerQuotient h) := by
  have w : Subobject.ofLE L U h ≫ f = 0 :=
    (hf _).2 (by simpa using L.factors_self)
  let d : cokernel (Subobject.ofLE L U h) ⟶ X := cokernel.desc _ f w
  have hd : layerπ h ≫ d = f := cokernel.π_desc _ _ _
  have hm : Mono d := mono_of_epi_comp_kernel_zero hd
    ((factors_iff_quotient_zero h _).1 ((hf _).1 (kernel.condition f)))
  exact hc.1 d hx

omit [Abelian A] in
private theorem intersectionQuotient_mem (hc : ClosedUnderSubquotients F)
    {M : B} {W L U : Subobject M} (hLU : L ≤ U) (hQ : InImage F (layerQuotient hLU)) :
    InImage F (layerQuotient
      (inf_le_inf hLU (le_refl W) : L ⊓ W ≤ U ⊓ W)) := by
  let f := Subobject.ofLE (U ⊓ W) U inf_le_left ≫ layerπ hLU
  refine quotient_mem_of_embedding hc _ f (fun g => ?_) hQ
  rw [← Category.assoc, ← factors_iff_quotient_zero, Category.assoc, Subobject.ofLE_arrow,
    Subobject.inf_factors]
  exact ⟨fun hg => ⟨hg, Subobject.factors_of_le _ inf_le_right
    (Subobject.factors_comp_arrow g)⟩, And.left⟩

private theorem comparisonQuotient_mem [F.Additive] (hc : ClosedUnderSubquotients F)
    {M : B} {W V L U : Subobject M} (h : W ≤ V) (hLU : L ≤ U)
    (hUV : U ≤ V) (hQ : InImage F (layerQuotient hLU))
    (hW : InImage F (layerQuotient h)) :
    InImage F (layerQuotient (inf_le_left.trans hLU : L ⊓ W ≤ U)) := by
  let f := biprod.lift (layerπ hLU) (Subobject.ofLE U V hUV ≫ layerπ h)
  refine quotient_mem_of_embedding hc _ f (fun g => ?_) (inImage_biprod hQ hW)
  have hright :
      g ≫ (Subobject.ofLE U V hUV ≫ layerπ h) = 0 ↔ W.Factors (g ≫ U.arrow) := by
    rw [← Category.assoc, ← factors_iff_quotient_zero, Category.assoc, Subobject.ofLE_arrow]
  rw [Subobject.inf_factors]
  constructor
  · intro hg
    refine ⟨(factors_iff_quotient_zero hLU _).2 ?_, hright.1 ?_⟩
    · simpa only [f, biprod.lift_fst, Category.assoc, zero_comp] using
        congrArg (fun x => x ≫ biprod.fst) hg
    · simpa only [f, biprod.lift_snd, Category.assoc, zero_comp] using
        congrArg (fun x => x ≫ biprod.snd) hg
  · rintro ⟨hL, hW'⟩
    apply biprod.hom_ext
    · simpa only [f, Category.assoc, biprod.lift_fst, zero_comp] using
        (factors_iff_quotient_zero hLU _).1 hL
    · simpa only [f, Category.assoc, biprod.lift_snd, zero_comp] using hright.2 hW'

namespace BoundedLayer

variable {M : B} {W V : Subobject M}

private def intersect (hc : ClosedUnderSubquotients F) :
    BoundedLayer F V →o BoundedLayer F W where
  toFun x := mk (x.lower ⊓ W) (x.upper ⊓ W) (inf_le_inf x.lower_le_upper le_rfl)
    inf_le_right (intersectionQuotient_mem hc x.lower_le_upper x.quotient_mem)
  monotone' := by
    intro x y hab
    change (y.lower ⊓ W ≤ x.lower ⊓ W) ∧ (x.upper ⊓ W ≤ y.upper ⊓ W)
    exact ⟨inf_le_inf (show y.lower ≤ x.lower from hab.1) le_rfl, inf_le_inf hab.2 le_rfl⟩

private def comparison [F.Additive] (hc : ClosedUnderSubquotients F) (h : W ≤ V)
    (hq : InImage F (layerQuotient h)) : BoundedLayer F V →o BoundedLayer F V where
  toFun x := mk (x.lower ⊓ W) x.upper (inf_le_left.trans x.lower_le_upper)
    x.upper_le_bound (comparisonQuotient_mem hc h x.lower_le_upper x.upper_le_bound
      x.quotient_mem hq)
  monotone' := by
    intro x y hab
    change (y.lower ⊓ W ≤ x.lower ⊓ W) ∧ (x.upper ≤ y.upper)
    exact ⟨inf_le_inf (show y.lower ≤ x.lower from hab.1) le_rfl, hab.2⟩

omit [Abelian A] in
private theorem ext_bounds {x y : BoundedLayer F V}
    (hl : x.lower = y.lower) (hu : x.upper = y.upper) : x = y :=
  Subtype.ext (Prod.ext hl hu)


private def ambientQuotientIso {L U : Subobject (V : B)} (h : L ≤ U) :
    layerQuotient (show (Subobject.subobjectOrderIso V L).val ≤
      (Subobject.subobjectOrderIso V U).val from (Subobject.subobjectOrderIso V).monotone h) ≅
      layerQuotient h := by
  let eL := Subobject.underlyingIso (L.arrow ≫ V.arrow)
  let eU := Subobject.underlyingIso (U.arrow ≫ V.arrow)
  let i := Subobject.ofLE (Subobject.subobjectOrderIso V L).val
    (Subobject.subobjectOrderIso V U).val ((Subobject.subobjectOrderIso V).monotone h)
  have w : i ≫ eU.hom = eL.hom ≫ Subobject.ofLE L U h := by
    apply (cancel_mono (U.arrow ≫ V.arrow)).mp
    rw [Category.assoc, Category.assoc]
    change i ≫ (eU.hom ≫ U.arrow ≫ V.arrow) =
      eL.hom ≫ Subobject.ofLE L U h ≫ U.arrow ≫ V.arrow
    rw [Subobject.ofLE_arrow_assoc]
    exact ((congrArg (i ≫ ·) (Subobject.underlyingIso_hom_comp_eq_mk
      (U.arrow ≫ V.arrow))).trans (Subobject.ofLE_arrow _)).trans
        (Subobject.underlyingIso_hom_comp_eq_mk (L.arrow ≫ V.arrow)).symm
  exact cokernel.mapIso i _ eL eU w

private theorem quotient_congr {L U L' U' : Subobject M} (h : L ≤ U) (h' : L' ≤ U')
    (hl : L = L') (hu : U = U') : layerQuotient h = layerQuotient h' := by
  subst L'
  subst U'
  rfl

/-- Layers of the object underlying a subobject are the layers bounded by it.
The order isomorphism regards both legs as subobjects of the ambient object. -/
def ambientOrderIso (F : A ⥤ B) {M : B} (V : Subobject M) :
    Layer F (V : B) ≃o BoundedLayer F V := by
  let e := Subobject.subobjectOrderIso V
  let f (x : Layer F (V : B)) : BoundedLayer F V :=
    mk (e x.lower).val (e x.upper).val (e.monotone x.lower_le_upper) (e x.upper).property
      (inImage_of_iso (ambientQuotientIso x.lower_le_upper).symm x.quotient_mem)
  have hle (x y : Layer F (V : B)) : f x ≤ f y ↔ x ≤ y := by
    change ((e y.lower).val ≤ (e x.lower).val ∧ (e x.upper).val ≤ (e y.upper).val) ↔
      (y.lower ≤ x.lower ∧ x.upper ≤ y.upper)
    exact and_congr e.le_iff_le e.le_iff_le
  have hsurj : Function.Surjective f := by
    intro x
    let L : Set.Iic V := ⟨x.lower, x.lower_le_upper.trans x.upper_le_bound⟩
    let U : Set.Iic V := ⟨x.upper, x.upper_le_bound⟩
    have h : e.symm L ≤ e.symm U := e.symm.monotone x.lower_le_upper
    have hl : (e (e.symm L)).val = x.lower := congrArg Subtype.val (e.apply_symm_apply L)
    have hu : (e (e.symm U)).val = x.upper := congrArg Subtype.val (e.apply_symm_apply U)
    have hq : InImage F (layerQuotient h) :=
      inImage_of_iso (ambientQuotientIso h)
        ((quotient_congr (e.monotone h) x.lower_le_upper hl hu).symm ▸ x.quotient_mem)
    let y : Layer F (V : B) := mk (e.symm L) (e.symm U) h le_top hq
    exact ⟨y, ext_bounds hl hu⟩
  exact
    { toEquiv := Equiv.ofBijective f
        ⟨fun _ _ h => le_antisymm ((hle _ _).mp h.le) ((hle _ _).mp h.ge), hsurj⟩
      map_rel_iff' := hle _ _ }

end BoundedLayer

open TopologyModelSpec
open private classifyingMap classifyingMap_comp classifyingMap_id
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

theorem intersectionHomotopyInverse : LayerSpec.IntersectionHomotopyInverse := by
  intro A B _ _ _ _ F _ _ _ hc M W V h hq
  let r := BoundedLayer.intersect (W := W) (V := V) hc
  let j := BoundedLayer.inclusion (F := F) h
  let s := BoundedLayer.comparison hc h hq
  refine ⟨r, fun _ => ⟨rfl, rfl⟩, ?_, ?_⟩
  · change (classifyingMap r.monotone.functor).comp (classifyingMap j.monotone.functor) = _
    rw [← classifyingMap_comp, ← classifyingMap_id]
    congr 1
    refine CategoryTheory.Functor.ext (fun x => ?_) (fun _ _ _ => Subsingleton.elim _ _)
    apply BoundedLayer.ext_bounds
    · change x.lower ⊓ W = x.lower
      exact inf_eq_left.mpr (x.lower_le_upper.trans x.upper_le_bound)
    · change x.upper ⊓ W = x.upper
      exact inf_eq_left.mpr x.upper_le_bound
  · let α : r.monotone.functor ⋙ j.monotone.functor ⟶ s.monotone.functor :=
      { app := fun _ => homOfLE ⟨le_rfl, inf_le_left⟩
        naturality := fun _ _ _ => Subsingleton.elim _ _ }
    let β : 𝟭 (BoundedLayer F V) ⟶ s.monotone.functor :=
      { app := fun x => homOfLE (show (x.lower ⊓ W ≤ x.lower) ∧ (x.upper ≤ x.upper) from
          ⟨inf_le_left, le_rfl⟩)
        naturality := fun _ _ _ => Subsingleton.elim _ _ }
    change ((classifyingMap j.monotone.functor).comp (classifyingMap r.monotone.functor)).Homotopic _
    rw [← classifyingMap_comp, ← classifyingMap_id]
    exact (Topology.classifyingNatTrans α).trans (Topology.classifyingNatTrans β).symm


private theorem pullback_of_epi_of_kernel_factor {U V I Y : B}
    {q : U ⟶ I} [Epi q] {a : U ⟶ V} [Mono a] {i : I ⟶ Y} [Mono i]
    {p : V ⟶ Y} [Epi p] (w : q ≫ i = a ≫ p)
    (k : kernel p ⟶ U) (hk : k ≫ a = kernel.ι p) :
    IsPullback q a i p := by
  let P := pullback i p
  let r : P ⟶ I := pullback.fst i p
  let s : P ⟶ V := pullback.snd i p
  let e : U ⟶ P := pullback.lift q a w
  have hr : e ≫ r = q := pullback.lift_fst _ _ _
  have hs : e ≫ s = a := pullback.lift_snd _ _ _
  have hm : Mono e := mono_of_mono_fac hs
  have hK : kernel.ι r ≫ s ≫ p = 0 := by
    rw [← pullback.condition, kernel.condition_assoc, zero_comp]
  let d := kernel.lift p (kernel.ι r ≫ s) (by simpa [Category.assoc] using hK)
  have hd : (d ≫ k) ≫ e = kernel.ι r := by
    apply (cancel_mono s).mp
    rw [Category.assoc, Category.assoc, hs, hk]
    exact kernel.lift_ι _ _ _
  have he : Epi e := by
    apply Preadditive.epi_of_cancel_zero
    intro Z g hg
    have hkg : kernel.ι r ≫ g = 0 := by
      rw [← hd, Category.assoc, hg, comp_zero]
    let g' := Abelian.epiDesc r g hkg
    have hrg : r ≫ g' = g := Abelian.comp_epiDesc _ _ _
    have hz : q ≫ g' = 0 := by rw [← hr, Category.assoc, hrg, hg]
    rw [← hrg, zero_of_epi_comp q hz, comp_zero]
  let : IsIso e := isIso_of_mono_of_epi e
  exact (IsPullback.of_hasPullback i p).of_iso' (asIso e) (Iso.refl _) (Iso.refl _)
    (Iso.refl _) (by simpa using hr) (by simpa using hs) (by simp) (by simp)

open QuillenCategory

variable {S : ExactStructure A} {T : ExactStructure B}

private theorem mono_admissible (hT : IsAbelianExactStructure T)
    {X Y : B} (i : X ⟶ Y) [Mono i] : T.AdmissibleMono i :=
  ⟨cokernel i, cokernel.π i, cokernel.condition i,
    (hT _).mpr (ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact i)
      inferInstance inferInstance)⟩

private theorem epi_admissible (hT : IsAbelianExactStructure T)
    {X Y : B} (p : X ⟶ Y) [Epi p] : T.AdmissibleEpi p :=
  ⟨kernel p, kernel.ι p, kernel.condition p,
    (hT _).mpr (ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact p)
      inferInstance inferInstance)⟩

private instance spanMono {X Y : B} (s : Span T X Y) : Mono s.r :=
  T.mono_of_admissibleMono s.wr

private instance spanEpi {X Y : B} (s : Span T X Y) : Epi s.l :=
  T.epi_of_admissibleEpi s.wl

private abbrev spanLower {X M : B} (s : Span T X M) : Subobject M :=
  Subobject.mk (kernel.ι s.l ≫ s.r)

private abbrev spanUpper {X M : B} (s : Span T X M) : Subobject M :=
  Subobject.mk s.r

private theorem spanLower_le_upper {X M : B} (s : Span T X M) :
    spanLower s ≤ spanUpper s :=
  Subobject.mk_le_mk_of_comm (kernel.ι s.l) rfl

private theorem spanLower_factors_iff {X M Z : B} (s : Span T X M) (f : Z ⟶ s.apex) :
    (spanLower s).Factors (f ≫ s.r) ↔ f ≫ s.l = 0 := by
  rw [spanLower, Subobject.mk_factors_iff]
  change (∃ g : Z ⟶ kernel s.l, g ≫ kernel.ι s.l ≫ s.r = f ≫ s.r) ↔ _
  constructor
  · rintro ⟨g, hg⟩
    have he : g ≫ kernel.ι s.l = f := (cancel_mono s.r).mp (by
      simpa only [Category.assoc] using hg)
    rw [← he, Category.assoc, kernel.condition, comp_zero]
  · intro hf
    exact ⟨kernel.lift s.l f hf, by simp⟩

private theorem spanBounds_invariant {X Y M : B} {s : Span T X M} {t : Span T Y M}
    (e : s.apex ≅ t.apex) (hr : e.hom ≫ t.r = s.r)
    (hl : ∀ {Z : B} (f : Z ⟶ s.apex), f ≫ e.hom ≫ t.l = 0 ↔ f ≫ s.l = 0) :
    spanLower s = spanLower t ∧ spanUpper s = spanUpper t := by
  have hlr : spanLower s ≤ spanLower t := by
    have w : (kernel.ι s.l ≫ e.hom) ≫ t.l = 0 := by
      rw [Category.assoc]
      exact (hl _).mpr (by simp)
    exact Subobject.mk_le_mk_of_comm (kernel.lift t.l _ w) (by simp [hr])
  have hrl : spanLower t ≤ spanLower s := by
    have hr' : e.inv ≫ s.r = t.r := by rw [← hr, Iso.inv_hom_id_assoc]
    have w : (kernel.ι t.l ≫ e.inv) ≫ s.l = 0 := (hl _).mp (by simp)
    exact Subobject.mk_le_mk_of_comm (kernel.lift s.l _ w) (by simp [hr'])
  exact ⟨le_antisymm hlr hrl, Subobject.mk_eq_mk_of_comm _ _ e hr⟩

private theorem quotient_of_span {X M : B} (s : Span T X M) :
    Nonempty (layerQuotient (spanLower_le_upper s) ≅ X) := by
  let el := Subobject.underlyingIso (kernel.ι s.l ≫ s.r)
  let eu := Subobject.underlyingIso s.r
  let i := Subobject.ofLE (spanLower s) (spanUpper s) (spanLower_le_upper s)
  have hcomm : i ≫ eu.hom = el.hom ≫ kernel.ι s.l := by
    apply (cancel_mono s.r).mp
    rw [Category.assoc, Category.assoc]
    change i ≫ (eu.hom ≫ s.r) = el.hom ≫ kernel.ι s.l ≫ s.r
    rw [show eu.hom ≫ s.r = (spanUpper s).arrow from
      Subobject.underlyingIso_hom_comp_eq_mk s.r]
    exact (Subobject.ofLE_arrow _).trans
      (Subobject.underlyingIso_hom_comp_eq_mk (kernel.ι s.l ≫ s.r)).symm
  let e₁ := cokernel.mapIso i (kernel.ι s.l) el eu hcomm
  let hp := Abelian.epiIsCokernelOfKernel (KernelFork.ofι (kernel.ι s.l) (kernel.condition _))
    (kernelIsKernel s.l)
  exact ⟨e₁ ≪≫ (cokernelIsCokernel (kernel.ι s.l)).coconePointUniqueUpToIso hp⟩

private theorem induced_eq_map (hF : S.IsExactFunctor T F)
    (QF : QuillenCategory S ⥤ QuillenCategory T) (hQF : Specs.C03.IsInduced hF QF) :
    QF = QuillenCategory.map hF := by
  refine CategoryTheory.Functor.hext hQF.1 ?_
  intro X Y f
  obtain ⟨s, rfl⟩ := exists_span f
  exact hQF.2 s

private theorem map_full (hS : IsAbelianExactStructure S) [F.Full] [F.Faithful]
    (hc : ClosedUnderSubquotients F) (hF : S.IsExactFunctor T F) :
    (QuillenCategory.map hF).Full where
  map_surjective {X Y} f := by
    obtain ⟨s, rfl⟩ := exists_span f
    obtain ⟨D, ⟨e⟩⟩ := hc.1 s.r (show InImage F (F.obj Y.obj) from ⟨_, ⟨Iso.refl _⟩⟩)
    have : Epi s.l := T.epi_of_admissibleEpi s.wl
    have : Mono s.r := T.mono_of_admissibleMono s.wr
    let l := F.preimage (e.hom ≫ s.l)
    let r := F.preimage (e.hom ≫ s.r)
    have hl : F.map l = e.hom ≫ s.l := F.map_preimage _
    have hr : F.map r = e.hom ≫ s.r := F.map_preimage _
    have hml : Epi (F.map l) := by rw [hl]; infer_instance
    have hmr : Mono (F.map r) := by rw [hr]; infer_instance
    have hepi : Epi l := F.epi_of_epi_map hml
    have hmono : Mono r := F.mono_of_mono_map hmr
    let s' : Span S X.obj Y.obj := ⟨D, l, r, epi_admissible hS l, mono_admissible hS r⟩
    refine ⟨ofSpan s', ofSpan_eq_iff.mpr ⟨e, ?_, ?_⟩⟩
    · exact hl.symm
    · exact hr.symm

private theorem map_faithful [F.Full] [F.Faithful] (hF : S.IsExactFunctor T F) :
    (QuillenCategory.map hF).Faithful where
  map_injective {X Y f g} h := by
    obtain ⟨s, rfl⟩ := exists_span f
    obtain ⟨t, rfl⟩ := exists_span g
    obtain ⟨e, hl, hr⟩ := ofSpan_eq_iff.mp h
    let e' : F.obj s.apex ≅ F.obj t.apex := e
    have hl' : e'.hom ≫ F.map t.l = F.map s.l := hl
    have hr' : e'.hom ≫ F.map t.r = F.map s.r := hr
    refine ofSpan_eq_iff.mpr ⟨F.preimageIso e', F.map_injective ?_, F.map_injective ?_⟩
    · change F.map (F.preimage e'.hom ≫ t.l) = F.map s.l
      rw [F.map_comp, F.map_preimage]
      exact hl'
    · change F.map (F.preimage e'.hom ≫ t.r) = F.map s.r
      rw [F.map_comp, F.map_preimage]
      exact hr'


/-- A factorization in the ambient slice determines the inclusion of the upper
subobjects, an epi onto the intermediate span, and the inclusion of the lower
subobjects in the reverse direction. -/
private theorem composite_span_data {X Y M : QuillenCategory T}
    (s : Span T X.obj M.obj) (t : Span T Y.obj M.obj) (d : Span T X.obj Y.obj)
    (h : ofSpan d ≫ ofSpan t = ofSpan s) :
    ∃ (a : s.apex ⟶ t.apex) (b : s.apex ⟶ d.apex),
      a ≫ t.r = s.r ∧ Epi b ∧ b ≫ d.l = s.l ∧ b ≫ d.r = a ≫ t.l ∧
        ∃ k : kernel t.l ⟶ s.apex, k ≫ a = kernel.ι t.l := by
  have sq := IsPullback.of_hasPullback d.r t.l
  rw [comp_of_pullback d t sq] at h
  obtain ⟨e, hl, hr⟩ := ofSpan_eq_iff.mp h.symm
  let a := e.hom ≫ pullback.snd d.r t.l
  let b := e.hom ≫ pullback.fst d.r t.l
  have hleft : b ≫ d.l = s.l := by simpa only [b, Category.assoc] using (show e.hom ≫ (pullback.fst d.r t.l ≫ d.l) = s.l from hl)
  have hright : a ≫ t.r = s.r := by simpa only [a, Category.assoc] using (show e.hom ≫ (pullback.snd d.r t.l ≫ t.r) = s.r from hr)
  have hb : Epi b := by
    have : Epi (pullback.fst d.r t.l) :=
      T.epi_of_admissibleEpi (admissible_projections d.wr t.wl sq).1
    exact epi_comp _ _
  have hcomm : b ≫ d.r = a ≫ t.l := by simp only [a, b, Category.assoc, pullback.condition]
  have w : (0 : kernel t.l ⟶ d.apex) ≫ d.r = kernel.ι t.l ≫ t.l := by simp
  let k₀ := pullback.lift _ _ w
  refine ⟨a, b, hright, hb, hleft, hcomm, k₀ ≫ e.inv, ?_⟩
  simp [a, k₀]

private theorem span_order_of_comp {X Y M : QuillenCategory T}
    {s : Span T X.obj M.obj} {t : Span T Y.obj M.obj}
    {f : X ⟶ Y} (h : f ≫ ofSpan t = ofSpan s) :
    spanLower t ≤ spanLower s ∧ spanUpper s ≤ spanUpper t := by
  obtain ⟨d, rfl⟩ := exists_span f
  obtain ⟨a, b, ha, _, hb, hab, k, hk⟩ := composite_span_data s t d h
  refine ⟨?_, Subobject.mk_le_mk_of_comm a ha⟩
  have hzero : k ≫ b ≫ d.r = 0 := by rw [hab, ← Category.assoc, hk, kernel.condition]
  have hkb : k ≫ b = 0 := (cancel_mono d.r).mp ((Category.assoc _ _ _).trans (hzero.trans zero_comp.symm))
  have hks : k ≫ s.l = 0 := by rw [← hb, ← Category.assoc, hkb, zero_comp]
  refine Subobject.mk_le_mk_of_comm (kernel.lift s.l k hks) ?_
  rw [kernel.lift_ι_assoc, ← ha, ← Category.assoc, hk]

private theorem span_comp_exists (hT : IsAbelianExactStructure T) {X Y M : QuillenCategory T}
    {s : Span T X.obj M.obj} {t : Span T Y.obj M.obj}
    (hl : spanLower t ≤ spanLower s) (hr : spanUpper s ≤ spanUpper t) :
    ∃ f : X ⟶ Y, f ≫ ofSpan t = ofSpan s := by
  let a := Subobject.ofMkLEMk s.r t.r hr
  have ha : a ≫ t.r = s.r := Subobject.ofMkLEMk_comp hr
  let c := Subobject.ofMkLEMk (kernel.ι t.l ≫ t.r) (kernel.ι s.l ≫ s.r) hl
  have hc : c ≫ (kernel.ι s.l ≫ s.r) = kernel.ι t.l ≫ t.r := Subobject.ofMkLEMk_comp hl
  let k := c ≫ kernel.ι s.l
  have hk : k ≫ a = kernel.ι t.l := (cancel_mono t.r).mp (by
    simp only [k, Category.assoc, ha, hc])
  let f := a ≫ t.l
  let b := factorThruImage f
  let i := Limits.image.ι f
  have hb : b ≫ i = f := image.fac f
  have hker : kernel.ι b ≫ s.l = 0 := by
    apply (spanLower_factors_iff s _).mp
    apply Subobject.factors_of_le _ hl
    rw [← ha, ← Category.assoc]
    apply (spanLower_factors_iff t _).mpr
    calc
      (kernel.ι b ≫ a) ≫ t.l = kernel.ι b ≫ (b ≫ i) :=
        (Category.assoc _ _ _).trans (congrArg (kernel.ι b ≫ ·) hb.symm)
      _ = 0 := by rw [kernel.condition_assoc, zero_comp]
  let p := Abelian.epiDesc b s.l hker
  have hp : b ≫ p = s.l := Abelian.comp_epiDesc _ _ _
  have hpe : Epi p := epi_of_epi_fac hp
  let d : Span T X.obj Y.obj := ⟨Limits.image f, p, i, epi_admissible hT p, mono_admissible hT i⟩
  have sq := pullback_of_epi_of_kernel_factor hb k hk
  refine ⟨ofSpan d, (comp_of_pullback d t sq).trans (ofSpan_eq_iff.mpr ⟨Iso.refl _, ?_, ?_⟩)⟩
  · exact (Category.id_comp _).trans hp.symm
  · exact (Category.id_comp _).trans ha.symm

private theorem span_comp_unique {X Y M : QuillenCategory T}
    {s : Span T X.obj M.obj} {t : Span T Y.obj M.obj}
    {f g : X ⟶ Y} (hf : f ≫ ofSpan t = ofSpan s) (hg : g ≫ ofSpan t = ofSpan s) :
    f = g := by
  obtain ⟨d, rfl⟩ := exists_span f
  obtain ⟨e, rfl⟩ := exists_span g
  obtain ⟨a, b, ha, hb, hbl, hbr, _⟩ := composite_span_data s t d hf
  obtain ⟨a', b', ha', hb', hbl', hbr', _⟩ := composite_span_data s t e hg
  have hAA : a = a' := (cancel_mono t.r).mp (ha.trans ha'.symm)
  have hbe : b' ≫ e.r = a ≫ t.l := hbr'.trans (by rw [hAA])
  have : StrongEpi b := strongEpi_of_epi b
  have : StrongEpi b' := strongEpi_of_epi b'
  have hsub : Subobject.mk d.r = Subobject.mk e.r :=
    (Subobject.mk_eq_imageSubobject_of_mono b d.r hbr).trans
      (Subobject.mk_eq_imageSubobject_of_mono b' e.r hbe).symm
  let iso := Subobject.isoOfMkEqMk d.r e.r hsub
  have hi : iso.hom ≫ e.r = d.r := Subobject.ofMkLEMk_comp _
  have hbb : b ≫ iso.hom = b' := (cancel_mono e.r).mp (by
    rw [Category.assoc, hi, hbr, hbe])
  refine ofSpan_eq_iff.mpr ⟨iso, (cancel_epi b).mp ?_, hi⟩
  rw [← Category.assoc, hbb, hbl', hbl]


private abbrev LiftedLayer (F : A ⥤ B) {M : B} (V : Subobject M) :=
  ULiftHom.{max u v} (BoundedLayer F V)

private instance liftedLayerHomSubsingleton {M : B} {V : Subobject M}
    (x y : LiftedLayer F V) : Subsingleton (x ⟶ y) := by
  change Subsingleton (ULift (x.objDown ⟶ y.objDown))
  infer_instance

private abbrev InclusionComma (hF : S.IsExactFunctor T F) (M : B) :=
  CostructuredArrow (QuillenCategory.map hF) (QuillenCategory.of T M)

private def commaSpan (hF : S.IsExactFunctor T F) {M : B} (X : InclusionComma hF M) :
    Span T (F.obj X.left.obj) M :=
  (exists_span X.hom).choose

private theorem commaSpan_eq (hF : S.IsExactFunctor T F) {M : B}
    (X : InclusionComma hF M) : ofSpan (commaSpan hF X) = X.hom :=
  (exists_span X.hom).choose_spec

private def layerOfSpan {X M : B} (s : Span T X M) (hX : InImage F X) : Layer F M :=
  BoundedLayer.mk (spanLower s) (spanUpper s) (spanLower_le_upper s) le_top
    (inImage_of_iso (quotient_of_span s).some.symm hX)

private def commaToLayers (hF : S.IsExactFunctor T F) (M : B) :
    InclusionComma hF M ⥤ LiftedLayer F (⊤ : Subobject M) where
  obj X := ULiftHom.objUp (layerOfSpan (commaSpan hF X) ⟨X.left.obj, ⟨Iso.refl _⟩⟩)
  map {X Y} f := by
    have hf := CostructuredArrow.w f
    rw [← commaSpan_eq hF X, ← commaSpan_eq hF Y] at hf
    exact ⟨homOfLE (span_order_of_comp hf)⟩

private theorem commaToLayers_bounds (hF : S.IsExactFunctor T F) {M : B}
    (X : InclusionComma hF M) (s : Span T (F.obj X.left.obj) M)
    (hs : X.hom = ofSpan s) :
    ((commaToLayers hF M).obj X).objDown.lower = spanLower s ∧
      ((commaToLayers hF M).obj X).objDown.upper = spanUpper s := by
  obtain ⟨e, hl, hr⟩ := ofSpan_eq_iff.mp ((commaSpan_eq hF X).trans hs)
  exact spanBounds_invariant e hr (by intro Z f; rw [hl])

private theorem commaToLayers_full (hT : IsAbelianExactStructure T)
    (hF : S.IsExactFunctor T F) [(QuillenCategory.map hF).Full] (M : B) :
    (commaToLayers hF M).Full where
  map_surjective {X Y} f := by
    have hd := leOfHom f.down
    obtain ⟨g, hg⟩ := span_comp_exists hT hd.1 hd.2
    obtain ⟨g', hg'⟩ := Functor.map_surjective (F := QuillenCategory.map hF) g
    have w : (QuillenCategory.map hF).map g' ≫ Y.hom = X.hom := by
      rw [hg', ← commaSpan_eq hF X, ← commaSpan_eq hF Y]
      exact hg
    exact ⟨CostructuredArrow.homMk g' w, Subsingleton.elim _ _⟩

private theorem commaToLayers_faithful (hF : S.IsExactFunctor T F)
    [(QuillenCategory.map hF).Faithful] (M : B) : (commaToLayers hF M).Faithful where
  map_injective {X Y f g} _ := by
    apply CostructuredArrow.hom_ext
    apply (QuillenCategory.map hF).map_injective
    apply span_comp_unique (s := commaSpan hF X) (t := commaSpan hF Y) <;>
      rw [commaSpan_eq, commaSpan_eq]
    · exact CostructuredArrow.w f
    · exact CostructuredArrow.w g

private theorem commaToLayers_essSurj (hT : IsAbelianExactStructure T)
    (hF : S.IsExactFunctor T F) (M : B) : (commaToLayers hF M).EssSurj where
  mem_essImage x := by
    let L := x.objDown.lower
    let U := x.objDown.upper
    let h := x.objDown.lower_le_upper
    obtain ⟨D, ⟨e⟩⟩ := x.objDown.quotient_mem
    let p : (U : B) ⟶ F.obj D := layerπ h ≫ e.inv
    have : Epi p := epi_comp _ _
    let s : Span T (F.obj D) M :=
      ⟨(U : B), p, U.arrow, epi_admissible hT p, mono_admissible hT U.arrow⟩
    let X : InclusionComma hF M := CostructuredArrow.mk (Y := QuillenCategory.of S D) (ofSpan s)
    have he := commaToLayers_bounds hF X s rfl
    have hf {Z : B} (g : Z ⟶ (U : B)) :
        (spanLower s).Factors (g ≫ U.arrow) ↔ L.Factors (g ≫ U.arrow) := by
      have hh : g ≫ p = 0 ↔ g ≫ layerπ h = 0 := by
        change g ≫ (layerπ h ≫ e.inv) = 0 ↔ g ≫ layerπ h = 0
        rw [← Category.assoc, ← cancel_mono e.inv, zero_comp]
      exact (spanLower_factors_iff s g).trans (hh.trans (factors_iff_quotient_zero h g).symm)
    have hl : spanLower s = L := by
      apply le_antisymm
      · have hh := (hf (kernel.ι s.l)).mp
          (Subobject.mk_factors_self (kernel.ι s.l ≫ s.r))
        exact Subobject.mk_le_of_comm (L.factorThru _ hh) (L.factorThru_arrow _ hh)
      · have w : Subobject.ofLE L U h ≫ U.arrow = L.arrow := Subobject.ofLE_arrow h
        apply Subobject.le_of_factors
        rw [← w]
        exact (hf _).mpr (by rw [w]; exact L.factors_self)
    have hu : spanUpper s = U := Subobject.mk_arrow U
    have heq : ((commaToLayers hF M).obj X).objDown = x.objDown :=
      BoundedLayer.ext_bounds (he.1.trans hl) (he.2.trans hu)
    exact ⟨X, ⟨eqToIso (ULiftHom.objEquiv.symm.injective heq)⟩⟩

theorem commaEquivalence : LayerSpec.CommaEquivalence := by
  intro A B _ _ _ _ S T hS hT F _ _ hc hF QF hQF M
  have heq := induced_eq_map hF QF hQF
  subst QF
  let := map_full hS hc hF
  let := map_faithful hF
  let f := commaToLayers hF M
  let : f.IsEquivalence :=
    ⟨commaToLayers_faithful hF M, commaToLayers_full hT hF M, commaToLayers_essSurj hT hF M⟩
  exact ⟨f.asEquivalence, fun X s _ hs => commaToLayers_bounds hF X s hs⟩


private theorem contract_of_homotopy_retraction {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (j : C(X, Y)) (r : C(Y, X))
    (h : (ContinuousMap.id Y).Homotopic (j.comp r))
    (hx : ∃ x : X, (ContinuousMap.id X).Homotopic (ContinuousMap.const X x)) :
    ∃ y : Y, (ContinuousMap.id Y).Homotopic (ContinuousMap.const Y y) := by
  obtain ⟨x, hx⟩ := hx
  refine ⟨j x, h.trans ?_⟩
  simpa only [ContinuousMap.id_comp, ContinuousMap.const_comp, ContinuousMap.comp_const] using
    (ContinuousMap.Homotopic.refl j).comp (hx.comp (ContinuousMap.Homotopic.refl r))

private def liftedOrderFunctor {M : B} {W V : Subobject M}
    (r : BoundedLayer F V →o BoundedLayer F W) :
    LiftedLayer F V ⥤ LiftedLayer F W where
  obj x := ULiftHom.objUp (r x.objDown)
  map f := ⟨homOfLE (r.monotone (leOfHom f.down))⟩

private theorem zeroLayer_quotient_mem [F.Additive] (M : B) :
    InImage F (layerQuotient (le_rfl : (⊥ : Subobject M) ≤ ⊥)) := by
  let i := Subobject.ofLE (⊥ : Subobject M) ⊥ le_rfl
  have : Epi i := by rw [show i = 𝟙 _ from Subobject.ofLE_refl _]; infer_instance
  have h := isZero_cokernel_of_epi i
  exact ⟨0, ⟨(F.map_isZero (isZero_zero A)).isoZero ≪≫ h.isoZero.symm⟩⟩

private theorem filteredLayerContraction [F.Additive] (hc : ClosedUnderSubquotients F)
    {M : B} {V : Subobject M} (hV : FilteredBy F M V) :
    ∃ x : classifyingSpace.obj (Cat.of (LiftedLayer F V)),
      (ContinuousMap.id _).Homotopic (ContinuousMap.const _ x) := by
  induction hV with
  | zero =>
    let b : BoundedLayer F (⊥ : Subobject M) :=
      BoundedLayer.mk ⊥ ⊥ le_rfl le_rfl (zeroLayer_quotient_mem M)
    let y : LiftedLayer F (⊥ : Subobject M) := ULiftHom.objUp b
    have hterminal : IsTerminal y := IsTerminal.ofUniqueHom
      (fun x => ⟨homOfLE
        (show (⊥ ≤ x.objDown.lower) ∧ (x.objDown.upper ≤ ⊥) from
          ⟨bot_le, x.objDown.upper_le_bound⟩)⟩)
      (fun _ _ => Subsingleton.elim _ _)
    exact ⟨classifyingVertex y, Topology.classifyingTerminalContraction hterminal⟩
  | @step W V h _ hq ih =>
    let j := liftedOrderFunctor (BoundedLayer.inclusion (F := F) h)
    let r := liftedOrderFunctor (BoundedLayer.intersect (W := W) (V := V) hc)
    let s := liftedOrderFunctor (BoundedLayer.comparison hc h hq)
    let α : 𝟭 (LiftedLayer F V) ⟶ s :=
      { app := fun x => ⟨homOfLE
          (show (x.objDown.lower ⊓ W ≤ x.objDown.lower) ∧ (x.objDown.upper ≤ x.objDown.upper) from
            ⟨inf_le_left, le_rfl⟩)⟩
        naturality := fun _ _ _ => Subsingleton.elim _ _ }
    let β : r ⋙ j ⟶ s :=
      { app := fun _ => ⟨homOfLE ⟨le_rfl, inf_le_left⟩⟩
        naturality := fun _ _ _ => Subsingleton.elim _ _ }
    have H : (classifyingMap (𝟭 _)).Homotopic (classifyingMap (r ⋙ j)) :=
      (Topology.classifyingNatTrans α).trans (Topology.classifyingNatTrans β).symm
    rw [classifyingMap_id, classifyingMap_comp] at H
    exact contract_of_homotopy_retraction (classifyingMap j) (classifyingMap r) H ih

theorem commaContraction : LayerSpec.CommaContraction := by
  intro A B _ _ _ _ S T hS hT F _ _ hc hF QF hQF M hM
  obtain ⟨e, _⟩ := commaEquivalence hS hT hc hF QF hQF M
  have : F.Additive := hF.1
  obtain ⟨g, hg, _⟩ := Topology.classifyingEquivalence e
  exact contract_of_homotopy_retraction g (classifyingMap e.functor) hg.symm
    (filteredLayerContraction hc hM)

end
end KTheoryFoundations.Devissage
