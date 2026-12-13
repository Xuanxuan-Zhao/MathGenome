import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BundleTranspose
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BundleDescent
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BundleLinearSections
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BundleQuotients
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.LineMaps
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ProjBundle

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Specs.GeoVolumeTwo.ProjBundle
open SchemeFoundations.LineBundles (pullbackSection)
open private restrictPullbackSection_hom pullbackSection_map pullbackSection_comp
  isIso_of_locally_app from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

universe u
noncomputable section
namespace GeoVolumeTwo.ProjBundle
set_option backward.isDefEq.respectTransparency false
variable {S T X : Scheme.{u}} {E : S.Modules}

open Scheme.Modules

variable {Y Z : Scheme.{u}}
local notation "pb" => Scheme.Modules.pullback

def square (E : S.Modules) {p : Z ⟶ S} {f : T ⟶ S} {a : X ⟶ T}
    {g : X ⟶ Z} (w : g ≫ p = a ≫ f) :
    (pb a).obj ((pb f).obj E) ≅ (pb g).obj ((pb p).obj E) :=
  (pullbackComp a f).app E ≪≫ (pullbackCongr w.symm).app E ≪≫
    ((pullbackComp g p).app E).symm

lemma sqComp (E : S.Modules) {p : Z ⟶ S} {f : T ⟶ S} {a : X ⟶ T}
    {g : X ⟶ Z} (w : g ≫ p = a ≫ f) (i : Y ⟶ X) {b : Y ⟶ T} (v : i ≫ a = b) :
    (pullbackCongr v.symm).hom.app ((pb f).obj E) ≫
      (pullbackComp i a).inv.app ((pb f).obj E) ≫
      (pb i).map (square E w).hom ≫ (pullbackComp i g).hom.app ((pb p).obj E) =
    (square E (show (i ≫ g) ≫ p = b ≫ f by rw [Category.assoc, w, ← v, Category.assoc])).hom := by
  subst b
  simp only [square, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv,
    Functor.map_comp, Category.assoc]
  have nat (k l : X ⟶ S) (e : k = l) :
      (pullbackComp i k).inv.app E ≫ (pb i).map ((pullbackCongr e).hom.app E) =
      (pullbackCongr (congrArg (i ≫ ·) e)).hom.app E ≫ (pullbackComp i l).inv.app E := by
    subst l
    simp [pullbackCongr]
  apply (cancel_epi ((pullbackCongr (Category.assoc i a f).symm).hom.app E ≫
    (pullbackComp (i ≫ a) f).inv.app E)).mp
  conv => lhs; lhs; rw [← BundleDescent.assocInv]
  simp only [show (pullbackCongr (Eq.refl (i ≫ a)).symm).hom.app ((pb f).obj E) = 𝟙 _ from rfl,
    Category.id_comp, Category.assoc, Iso.hom_inv_id_app_assoc, Iso.inv_hom_id_app_assoc,
    ← Functor.map_comp_assoc]
  rw [Functor.map_comp, Category.assoc, ← Category.assoc ((pullbackComp i (a ≫ f)).inv.app E), nat, Category.assoc, BundleDescent.assocInv]
  simp only [pullbackCongr, eqToIso.hom, eqToHom_app, eqToHom_trans_assoc]

attribute [local instance] QuotLine.epi

variable {f : T ⟶ S} {R : Over T}
def pulled (M : Model E) (g : (Over.map f).obj R ⟶ M.space) :
    QuotLine ((pb R.hom).obj ((pb f).obj E)) where
  L := SchemeFoundations.LineBundles.pullbackLineBundle g.left M.quotient.L
  q := (square E (show g.left ≫ M.space.hom = R.hom ≫ f from Over.w g)).hom ≫
    (pb g.left).map M.quotient.q
  epi := by infer_instance

def Matches {D : X.Modules} (A B : QuotLine D) : Prop :=
  ∃ e : A.L.val ≅ B.L.val, A.q ≫ e.hom = B.q

lemma classifyOver (M : Model E) (A : QuotLine ((pb R.hom).obj ((pb f).obj E))) :
    ∃! g : (Over.map f).obj R ⟶ M.space, Matches (pulled M g) A := by
  let B : QuotLine ((modulePullback ((Over.map f).obj R).hom).obj E) :=
    ⟨A.L, (pullbackComp R.hom f).inv.app E ≫ A.q, by infer_instance⟩
  convert M.universal _ B using 1
  funext g
  apply propext
  symm
  unfold Matches
  apply exists_congr
  intro e
  rw [← cancel_epi ((pullbackComp R.hom f).hom.app E)]
  simp only [B, pulled, triangle, square, Iso.trans_hom, Iso.app_hom, Iso.symm_hom,
    Iso.app_inv, Category.assoc, Iso.hom_inv_id_app_assoc]

lemma compMap (M : Model E) (N : Model ((pb f).obj E))
    (g : (Over.map f).obj N.space ⟶ M.space) (hg : Matches (pulled M g) N.quotient)
    (i : R ⟶ N.space) :
    ∃ e : (pb i.left).obj N.quotient.L.val ≅
        (pulled M ((Over.map f).map i ≫ g)).L.val,
      (triangle ((pb f).obj E) i).hom ≫ (pb i.left).map N.quotient.q ≫ e.hom =
        (pulled M ((Over.map f).map i ≫ g)).q := by
  obtain ⟨a, ha⟩ := hg
  refine ⟨(pb i.left).mapIso a.symm ≪≫ (pullbackComp i.left g.left).app M.quotient.L.val, ?_⟩
  rw [← ha]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom,
    Functor.map_comp, Category.assoc, ← Functor.map_comp_assoc,
    Iso.hom_inv_id, Category.comp_id]
  have w : g.left ≫ M.space.hom = N.space.hom ≫ f := Over.w g
  change (triangle ((pb f).obj E) i).hom ≫
    (pb i.left).map ((square E w).hom ≫ (pb g.left).map M.quotient.q) ≫
      (pullbackComp i.left g.left).hom.app _ = _
  rw [Functor.map_comp, Category.assoc]
  erw [(pullbackComp i.left g.left).hom.naturality M.quotient.q]
  simp only [triangle, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Category.assoc]
  exact (reassoc_of% (sqComp E w i.left (Over.w i))) ((pb (i.left ≫ g.left)).map M.quotient.q)

lemma universalLift (M : Model E) (N : Model ((pb f).obj E))
    (g : (Over.map f).obj N.space ⟶ M.space) (hg : Matches (pulled M g) N.quotient)
    (k : (Over.map f).obj R ⟶ M.space) :
    ∃! i : R ⟶ N.space, (Over.map f).map i ≫ g = k := by
  have h (i : R ⟶ N.space) :
      (∃ e : (pb i.left).obj N.quotient.L.val ≅ (pulled M k).L.val,
        (triangle ((pb f).obj E) i).hom ≫ (pb i.left).map N.quotient.q ≫ e.hom =
          (pulled M k).q) ↔ (Over.map f).map i ≫ g = k := by
    obtain ⟨a, ha⟩ := compMap M N g hg i
    constructor
    · rintro ⟨b, hb⟩
      apply (classifyOver M (pulled M k)).unique
      · refine ⟨a.symm ≪≫ b, ?_⟩
        rw [← ha]
        simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc, hb]
      · exact ⟨Iso.refl _, Category.comp_id _⟩
    · intro e
      subst k
      exact ⟨a, ha⟩
  obtain ⟨i, hi, hu⟩ := N.universal R (pulled M k)
  exact ⟨i, (h i).mp hi, fun j hj => hu j ((h j).mpr hj)⟩

theorem changeBase : Specs.GeoVolumeTwo.ProjBundle.changeBase.{u} := by
  intro S T E h M f
  refine ⟨BundleTranspose.pull_finite f h, fun N => ?_⟩
  obtain ⟨g, hg, _⟩ := classifyOver (R := N.space) (f := f) M N.quotient
  have w : g.left ≫ M.space.hom = N.space.hom ≫ f := Over.w g
  have H : IsPullback g.left N.space.hom M.space.hom f := by
    apply IsPullback.of_isLimit' ⟨w⟩
    apply PullbackCone.isLimitAux'
    intro s
    let k : (Over.map f).obj (Over.mk s.snd) ⟶ M.space := Over.homMk s.fst s.condition
    let i := (universalLift M N g hg k).choose
    have hi := (universalLift M N g hg k).choose_spec
    refine ⟨i.left, congrArg Over.Hom.left hi.1, Over.w i, ?_⟩
    intro m hm hn
    exact congrArg Over.Hom.left (hi.2 (Over.homMk m hn) (Over.OverMorphism.ext hm))
  obtain ⟨a, ha⟩ := hg
  refine ⟨g.left, H, a, ?_⟩
  simpa only [pulled, square, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv,
    Category.assoc] using ha

lemma pullBijective (j : T ⟶ S) [IsOpenImmersion j] (M : S.Modules)
    (U : S.Opens) (h : U ≤ j.opensRange) :
    Function.Bijective (fun s : Γ(M, U) => pullbackSection j s) := by
  have he : j ''ᵁ (j ⁻¹ᵁ U) = U := by
    rw [j.image_preimage_eq_opensRange_inf, inf_eq_right.mpr h]
  let q := M.presheaf.map (eqToHom he).op
  let a := ((restrictFunctorIsoPullback j).hom.app M).app (j ⁻¹ᵁ U)
  have eq : (fun v => a (q v)) = (fun s : Γ(M, U) => pullbackSection j s) :=
    funext (restrictPullbackSection_hom j M U)
  rw [← eq]
  exact (ConcreteCategory.bijective_of_isIso a).comp (ConcreteCategory.bijective_of_isIso q)

/-- Bijectivity of the map on sections adjoint to q, on the indicated open. -/
def BijOn (p : X ⟶ S) {L : X.Modules} (q : (pb p).obj E ⟶ L) (U : S.Opens) :=
  Function.Bijective (fun s : Γ(E, U) => q.app (p ⁻¹ᵁ U) (pullbackSection p s))

lemma bijOnCongr {p r : X ⟶ S} (w : p = r) {L : X.Modules}
    (q : (pb r).obj E ⟶ L) (U : S.Opens) :
    BijOn p ((pullbackCongr w).hom.app E ≫ q) U ↔ BijOn r q U := by
  subst r
  simp [pullbackCongr]

lemma bijOnComp (b : Y ⟶ T) (f : T ⟶ S) [IsOpenImmersion f] {K : Y.Modules}
    (q : (pb b).obj ((pb f).obj E) ⟶ K) (U : S.Opens) (hu : U ≤ f.opensRange)
    (hq : BijOn b q (f ⁻¹ᵁ U)) :
    BijOn (b ≫ f) ((pullbackComp b f).inv.app E ≫ q) U := by
  unfold BijOn
  simp only [Hom.comp_app, ConcreteCategory.comp_apply, pullbackSection_comp]
  exact hq.comp (pullBijective f E U hu)

lemma bijOnPull (g : Y ⟶ X) [IsOpenImmersion g] (p : X ⟶ S) {L : X.Modules}
    {K : Y.Modules} (q : (pb p).obj E ⟶ L) (a : (pb g).obj L ≅ K)
    (U : S.Opens) (hu : p ⁻¹ᵁ U ≤ g.opensRange)
    (hq : BijOn (g ≫ p) ((pullbackComp g p).inv.app E ≫ (pb g).map q ≫ a.hom) U) :
    BijOn p q U := by
  have hi := (ConcreteCategory.bijective_of_isIso (a.hom.app (g ⁻¹ᵁ p ⁻¹ᵁ U))).comp
    (pullBijective g L _ hu)
  unfold BijOn at hq ⊢
  apply (hi.of_comp_iff' _).mp
  simp only [Hom.comp_app, ConcreteCategory.comp_apply, pullbackSection_comp] at hq
  change Function.Bijective (fun s : Γ(E, U) => a.hom.app (g ⁻¹ᵁ p ⁻¹ᵁ U)
    (((pb g).map q).app (g ⁻¹ᵁ p ⁻¹ᵁ U) (pullbackSection g (pullbackSection p s)))) at hq
  simp only [pullbackSection_map] at hq
  exact hq

/-- Transport bijectivity of the adjoint across an open pullback square. -/
lemma bijOnSquare (g : Y ⟶ X) (b : Y ⟶ T) (p : X ⟶ S) (f : T ⟶ S)
    [IsOpenImmersion f] (h : IsPullback g b p f)
    {L : X.Modules} {K : Y.Modules} (q : (pb p).obj E ⟶ L)
    (r : (pb b).obj ((pb f).obj E) ⟶ K) (a : (pb g).obj L ≅ K)
    (w : (pullbackComp b f).hom.app E ≫ (pullbackCongr h.w.symm).hom.app E ≫
      (pullbackComp g p).inv.app E ≫ (pb g).map q ≫ a.hom = r)
    (U : S.Opens) (hu : U ≤ f.opensRange) (hr : BijOn b r (f ⁻¹ᵁ U)) :
    BijOn p q U := by
  have : IsOpenImmersion g := MorphismProperty.of_isPullback h.flip inferInstance
  have hg : p ⁻¹ᵁ U ≤ g.opensRange := by
    have e := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback h.flip ⊤
    simpa using (p.preimage_mono hu).trans (by simpa using e.ge : p ⁻¹ᵁ f.opensRange ≤ g.opensRange)
  apply bijOnPull g p q a U hg
  apply (bijOnCongr h.w.symm _ U).mp
  have key := bijOnComp b f r U hu hr
  rw [← w, Iso.inv_hom_id_app_assoc] at key
  exact key

theorem existence : Specs.GeoVolumeTwo.ProjBundle.existence.{u} := by
  intro S E h
  obtain ⟨P, L, q, he, hu⟩ := BundleDescent.existence E h
  exact ⟨P, ⟨L, q, he⟩, fun R A => hu R A.L A.q A.epi⟩

lemma universal (M : Model E) :
    BundleQuotients.Universal E M.space M.quotient.L M.quotient.q :=
  ⟨M.quotient.epi, fun R K r hr => M.universal R ⟨K, r, hr⟩⟩

theorem localComparison : Specs.GeoVolumeTwo.ProjBundle.localComparison.{u} := by
  intro S E _ M
  constructor
  · rintro ⟨b⟩
    exact BundleQuotients.empty_of_zero b M.space M.quotient.L M.quotient.q M.quotient.epi
  · exact BundleQuotients.comparison _ _ _ _ (universal M)

lemma positivePush {S : Scheme.{u}} {E : S.Modules} (M : Model E) (h : Charts M.quotient)
    (n : ℕ) (b : Specs.GeoVolumeTwo.ProjBundle.Free S (n+1) ≅ E) : IsIso (adjoint M.quotient) := by
  obtain ⟨C⟩ := SchemeFoundations.RelativeProjectiveSpace.standardCharts S n
  obtain ⟨e, t, v, a, hv, he, ht, ha⟩ := h.2 n b C
  let F := Scheme.Modules.pushforward M.space.hom
  rw [← isIso_comp_left_iff b.hom, ← isIso_comp_right_iff _ (F.map a.inv)]
  apply BundleLinearSections.linearSections S n M.space C e v t hv he ht
  intro i
  change a.inv.app ⊤ ((adjoint M.quotient).app ⊤ (basis b i)) = _
  rw [← ha]
  exact congrArg (fun k : t.line.val ⟶ t.line.val => k.app ⊤ (t.sectionAt i)) a.hom_inv_id

lemma freePush (M : Model E) (h : Charts M.quotient) (n : ℕ)
    (b : Specs.GeoVolumeTwo.ProjBundle.Free S n ≅ E) : IsIso (adjoint M.quotient) := by
  cases n with
  | succ n => exact positivePush M h n b
  | zero =>
    have hz : IsZero E := by
      rw [IsZero.iff_id_eq_zero]
      apply (cancel_epi b.hom).mp
      apply (SheafOfModules.freeHomEquiv _).injective
      exact funext fun i => Fin.elim0 i.down
    have := h.1 ⟨b⟩
    apply hz.isIso
    rw [IsZero.iff_id_eq_zero]
    apply ((pullbackPushforwardAdjunction M.space.hom).homEquiv _ _).symm.injective
    exact (BundleQuotients.empty_zero M.quotient.L.val).eq_of_tgt _ _

/-- On a trivializing open, the base changed quotient has the canonical
linear sections as a basis. The same conclusion on all smaller opens
identifies the original adjunction map as an isomorphism of sheaves. -/
theorem pushforward : Specs.GeoVolumeTwo.ProjBundle.pushforward.{u} := by
  intro S E h M
  apply isIso_of_locally_app
  intro x
  obtain ⟨U, hx, n, ⟨b⟩⟩ := h x
  obtain ⟨hf, hcomp⟩ := changeBase E h M U.ι
  obtain ⟨N⟩ := existence _ hf
  obtain ⟨g, hg, a, w⟩ := hcomp N
  have hi := freePush N (localComparison _ hf N) n
    (b.symm ≪≫ (restrictFunctorIsoPullback U.ι).app E)
  refine ⟨U, hx, fun V hv => ?_⟩
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  apply bijOnSquare g N.space.hom M.space.hom U.ι hg M.quotient.q N.quotient.q a w V
  · rwa [Scheme.Opens.opensRange_ι]
  · exact ConcreteCategory.bijective_of_isIso ((adjoint N.quotient).app (U.ι ⁻¹ᵁ V))

theorem sublines : Specs.GeoVolumeTwo.ProjBundle.sublines.{u} := by
  intro S E he
  refine ⟨BundleTranspose.finiteDual E he, fun M => ?_⟩
  obtain ⟨K, i, hi, ht⟩ := (BundleTranspose.correspondence E he M.space.hom).1
    M.quotient.L M.quotient.q M.quotient.epi
  refine ⟨⟨K, i, hi⟩, ht, ?_⟩
  intro R B
  obtain ⟨L, q, hq, hu⟩ := (BundleTranspose.correspondence E he R.hom).2.1 B.L B.i B.split
  have equiv (g : R ⟶ M.space) :
      (∃ e : (modulePullback g.left).obj M.quotient.L.val ≅ L.val,
        (triangle (dual E) g).hom ≫ (modulePullback g.left).map M.quotient.q ≫ e.hom = q) ↔
      (∃ e : (modulePullback g.left).obj K.val ≅ B.L.val,
        (modulePullback g.left).map i = e.hom ≫ B.i ≫ (triangle E g).hom) := by
    let r := (triangle (dual E) g).hom ≫ (modulePullback g.left).map M.quotient.q
    have htr : Specs.GeoVolumeTwo.BundleTranspose.Transpose E R.hom r
        ((modulePullback g.left).map i ≫ (triangle E g).inv) :=
      BundleTranspose.transpose_pull K.property ht g.left R.hom (Over.w g)
    have hk := SchemeFoundations.LineBundles.pullbackIsLineBundle g.left _ K.property
    have h := (BundleTranspose.quot_unique hu r).symm.trans
      (BundleTranspose.sub_unique he hk htr B.L.property B.i)
    constructor
    · rintro ⟨e, heq⟩
      have hq' : r ≫ e.hom = q := (Category.assoc _ _ _).trans heq
      obtain ⟨a, ha⟩ := h.mp ⟨e.symm, by rw [← hq', Iso.symm_hom, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]⟩
      exact ⟨a, by rw [← Category.assoc, ha, Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩
    · rintro ⟨a, ha⟩
      obtain ⟨e, heq⟩ := h.mpr ⟨a, by rw [ha, Category.assoc, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]⟩
      refine ⟨e.symm, ?_⟩
      rw [← Category.assoc]
      change r ≫ e.inv = q
      rw [← heq, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  obtain ⟨g, hg, hg'⟩ := M.universal R ⟨L, q, hq⟩
  exact ⟨g, (equiv g).mp hg, fun f hf => hg' f ((equiv f).mpr hf)⟩

open Specs.SchemeFoundations.RepresentableProjectivePoints
open Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts)

/-- The polynomial Proj descriptions on a common base change, in homogeneous
coordinates relative to a fixed frame b. In a second frame c the coordinate
map is obtained by precomposing with the transition c followed by b⁻¹.
HasChartCoordinates gives the corresponding ratios on each standard open. -/
theorem frameTransition (M : Model E) (h : IsFiniteLocallyFree E) (f : T ⟶ S) :
    ∃ N : Model ((pb f).obj E), Compatible M f N ∧
      (Nonempty (Specs.GeoVolumeTwo.ProjBundle.Free T 0 ≅ (pb f).obj E) → IsEmpty N.space.left) ∧
      ∀ (n : ℕ) (b : Specs.GeoVolumeTwo.ProjBundle.Free T (n+1) ≅ (pb f).obj E),
        let d := b.hom ≫ adjoint N.quotient
        ∀ (c : Specs.GeoVolumeTwo.ProjBundle.Free T (n+1) ≅ (pb f).obj E) (C : StandardCharts T n),
          ∃ (e : N.space ≅ projectiveSpace T n) (t : Tuple N.space.left n)
            (v : Tuple (projectiveSpace T n).left n) (a : t.line.val ≅ N.quotient.L.val),
            IsUniversal C v ∧ IsPulledBack e.hom.left v t ∧ HasChartCoordinates C t e.hom ∧
              ∀ i, a.hom.app ⊤ (t.sectionAt i) =
                (((Scheme.Modules.pushforward N.space.hom).obj N.quotient.L.val).freeHomEquiv
                  ((c ≪≫ b.symm).hom ≫ d) (ULift.up i)).val (op ⊤) := by
  obtain ⟨hf, hc⟩ := changeBase E h M f
  obtain ⟨N⟩ := existence _ hf
  have H := localComparison _ hf N
  refine ⟨N, hc N, H.1, ?_⟩
  intro n b d c C
  obtain ⟨e, t, v, a, hv, he, ht, ha⟩ := H.2 n c C
  refine ⟨e, t, v, a, hv, he, ht, fun i => ?_⟩
  simp only [d, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
  exact ha i

end GeoVolumeTwo.ProjBundle
