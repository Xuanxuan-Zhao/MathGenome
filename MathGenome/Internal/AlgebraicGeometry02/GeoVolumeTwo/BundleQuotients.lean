import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.LineMaps
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BundleQuotients
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Specs.SchemeFoundations.RepresentableProjectivePoints
open Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts)
open Specs.GeoVolumeTwo.BundleQuotients
open SchemeFoundations.LineBundleSpecs (Generates sectionEvaluation unit)
open private globalSectionEquiv from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private pullSection_map pullSection_comp from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints

universe u
noncomputable section
namespace GeoVolumeTwo.BundleQuotients
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

abbrev Universal {S : Scheme.{u}} := Specs.GeoVolumeTwo.BundleQuotients.Universal (S := S)

variable {S X Y : Scheme.{u}} {E : S.Modules} {P R : Over S} {n : ℕ}
local notation "pb" => Scheme.Modules.pullback
local notation "adj" => Scheme.Modules.pullbackPushforwardAdjunction

/-- Adjunction followed by evaluation on the given frame. -/
def coords (b : Specs.GeoVolumeTwo.BundleQuotients.Free S n ≅ E) (p : X ⟶ S) (L : X.Modules) :
    ((pb p).obj E ⟶ L) ≃ (ULift.{u} (Fin n) → Γ(L, ⊤)) :=
  let N := (Scheme.Modules.pushforward p).obj L
  ((adj p).homEquiv E L).trans <|
    (Iso.homCongr b.symm (Iso.refl N)).trans <|
      (SheafOfModules.freeHomEquiv N).trans <|
        Equiv.arrowCongr (Equiv.refl _) (globalSectionEquiv N)

lemma coords_apply (b : Specs.GeoVolumeTwo.BundleQuotients.Free S n ≅ E) (p : X ⟶ S) {L : X.Modules}
    (q : (pb p).obj E ⟶ L) (i : ULift.{u} (Fin n)) :
    coords b p L q i =
    ((adj p).homEquiv _ _ q).app ⊤ ((E.freeHomEquiv b.hom i).val (op ⊤)) := by
  change ((adj p).homEquiv _ _ q ≫ 𝟙 _).app ⊤ _ = _
  rw [Category.comp_id]
  rfl

lemma post (b : Specs.GeoVolumeTwo.BundleQuotients.Free S n ≅ E) (p : X ⟶ S) {L K : X.Modules}
    (q : (pb p).obj E ⟶ L) (a : L ⟶ K) (i : ULift.{u} (Fin n)) :
    coords b p K (q ≫ a) i = a.app ⊤ (coords b p L q i) := by
  rw [coords_apply, coords_apply]
  rfl

lemma evaluation_apply {L : X.Modules} (s : ULift.{u} (Fin n) → Γ(L, ⊤))
    {K : X.Modules} (a : L ⟶ K) (i : ULift.{u} (Fin n)) :
    globalSectionEquiv K (K.freeHomEquiv (sectionEvaluation L s ≫ a) i) =
      a.app ⊤ (s i) := by
  rw [SheafOfModules.freeHomEquiv_comp_apply]
  unfold sectionEvaluation
  rw [Equiv.apply_symm_apply]
  exact congrArg (a.app ⊤) ((globalSectionEquiv L).apply_symm_apply (s i))

/-- Both maps are epic exactly when postcomposition is detected on the named sections. -/
lemma generates_iff (b : Specs.GeoVolumeTwo.BundleQuotients.Free S n ≅ E) (p : X ⟶ S) {L : X.Modules}
    (q : (pb p).obj E ⟶ L) :
    Generates L (coords b p L q) ↔ Epi q := by
  let s := coords b p L q
  have eq {K : X.Modules} (a c : L ⟶ K) :
      sectionEvaluation L s ≫ a = sectionEvaluation L s ≫ c ↔ q ≫ a = q ≫ c := by
    rw [← (SheafOfModules.freeHomEquiv K).injective.eq_iff, ← (coords b p K).injective.eq_iff]
    rw [funext_iff, funext_iff]
    apply forall_congr'
    intro i
    rw [← (globalSectionEquiv K).injective.eq_iff, evaluation_apply, evaluation_apply, post, post]
  constructor
  · intro h
    let : Epi (sectionEvaluation L s) := h
    exact ⟨fun a c e => (cancel_epi (sectionEvaluation L s)).mp ((eq a c).mpr e)⟩
  · intro h
    exact ⟨fun a c e => (cancel_epi q).mp ((eq a c).mp e)⟩

lemma triangle_section (g : R ⟶ P) (s : Γ(E, ⊤)) :
    (triangle E g).hom.app ⊤ (pullSection R.hom s) =
      pullSection g.left (pullSection P.hom s) := by
  have aux (p p' : R.left ⟶ S) (h : p = p') :
      ((Scheme.Modules.pullbackCongr h).hom.app E).app ⊤ (pullSection p s) =
      pullSection p' s := by subst p'; rfl
  exact (congrArg (((Scheme.Modules.pullbackComp g.left P.hom).inv.app E).app ⊤)
    (aux _ _ (Over.w g).symm)).trans (pullSection_comp g.left P.hom s)

variable (b : Specs.GeoVolumeTwo.BundleQuotients.Free S (n+1) ≅ E)

def asTuple {L : LineBundle P.left} (q : (pb P.hom).obj E ⟶ L.val) (hq : Epi q) :
    Tuple P.left n where
  line := L
  sectionAt i := coords b P.hom L.val q (ULift.up i)
  generates := (generates_iff b P.hom q).mpr hq

lemma realize (P : Over S) (t : Tuple P.left n) :
    ∃ (q : (pb P.hom).obj E ⟶ t.line.val) (h : Epi q),
      asTuple b (P := P) (L := t.line) q h = t := by
  let s := fun i : ULift.{u} (Fin (n+1)) => t.sectionAt i.down
  obtain ⟨q, hq⟩ := (coords b P.hom t.line.val).surjective s
  have h : Epi q := (generates_iff b P.hom q).mp (hq.symm ▸ t.generates)
  refine ⟨q, h, ?_⟩
  have he : (fun i => coords b P.hom t.line.val q (ULift.up i)) = t.sectionAt :=
    funext fun i => congrFun hq (ULift.up i)
  unfold asTuple
  congr

/-- The triangle for a quotient becomes pullback of its ordered tuple. -/
lemma match_iff (g : R ⟶ P) {L : LineBundle P.left} {K : LineBundle R.left}
    (q : (pb P.hom).obj E ⟶ L.val) (hq : Epi q)
    (r : (pb R.hom).obj E ⟶ K.val) (hr : Epi r) :
    (∃ e : (pb g.left).obj L.val ≅ K.val,
      (triangle E g).hom ≫ (pb g.left).map q ≫ e.hom = r) ↔
    IsPulledBack g.left (asTuple b (P := P) (L := L) q hq)
      (asTuple b (P := R) (L := K) r hr) := by
  apply exists_congr
  intro e
  rw [← (coords b R.hom K.val).injective.eq_iff, funext_iff]
  simp only [ULift.forall]
  apply forall_congr'
  intro i
  simp only [asTuple, coords_apply]
  let s := (E.freeHomEquiv b.hom (ULift.up i)).val (op ⊤)
  exact iff_of_eq (congrArg (· = r.app ⊤ (pullSection R.hom s))
    (congrArg (e.hom.app ⊤) ((congrArg (((pb g.left).map q).app ⊤)
      (triangle_section g s)).trans (pullSection_map g.left q (pullSection P.hom s)))))

lemma pull_iff {t : Tuple X n} (f : Y ⟶ X) (A : TupleClass Y n)
    (h : ∀ s : Tuple Y n, IsPulledBack f t s → A = s.toClass) (s : Tuple Y n) :
    IsPulledBack f t s ↔ A = s.toClass := by
  refine ⟨h s, fun e => ?_⟩
  obtain ⟨w, hw⟩ := LineMaps.projective.2.2.1 f t
  obtain ⟨a, ha⟩ : w.Isomorphic s := Quotient.exact ((h w hw).symm.trans e)
  obtain ⟨d, hd⟩ := hw
  exact ⟨d ≪≫ a, fun i => (congrArg (a.hom.app ⊤) (hd i)).trans (ha i)⟩

include b in
lemma positive : ∃ (P : Over S) (L : LineBundle P.left) (q : (pb P.hom).obj E ⟶ L.val),
    Universal E P L q := by
  obtain ⟨C⟩ := LineMaps.projective.1 S n
  obtain ⟨v, e, _, he, _, _⟩ := LineMaps.projective.2.2.2.2 S n C
  obtain ⟨q, hq, hv⟩ := realize b _ v
  refine ⟨_, v.line, q, hq, ?_⟩
  intro R K r hr
  let t := asTuple b (P := R) (L := K) r hr
  have iff (g : R ⟶ projectiveSpace S n) :=
    (match_iff b g (L := v.line) (K := K) q hq r hr)
  simp only [hv] at iff
  refine ⟨(e R).symm t.toClass, (iff _).mpr ?_, fun g hg => ?_⟩
  · exact (pull_iff _ _ (he R _) t).mpr ((e R).apply_symm_apply _)
  · exact (e R).injective ((he R g t ((iff g).mp hg)).trans ((e R).apply_symm_apply _).symm)

theorem comparison : Specs.GeoVolumeTwo.BundleQuotients.comparison.{u} := by
  intro S E P L q h n b C
  obtain ⟨v, e, hv, he, hc, hn⟩ := LineMaps.projective.2.2.2.2 S n C
  let t := asTuple b (P := P) (L := L) q h.1
  let f := (e P).symm t.toClass
  have hf : e P f = t.toClass := (e P).apply_symm_apply _
  -- Naturality identifies factorization through f with classification of a quotient.
  have factor (R : Over S) (k : R ⟶ projectiveSpace S n) :
      ∃! g : R ⟶ P, g ≫ f = k := by
    obtain ⟨s, hs⟩ := LineMaps.projective.2.2.1 k.left v
    obtain ⟨r, hr, ht⟩ := realize b R s
    have equiv (g : R ⟶ P) :=
      (match_iff b g (L := L) (K := s.line) q h.1 r hr)
    simp only [ht] at equiv
    have key (g : R ⟶ P) : IsPulledBack g.left t s ↔ g ≫ f = k := by
      rw [pull_iff g.left (e R (g ≫ f)) (fun w hw => hn g f t w hf hw) s,
        ← he R k s hs, (e R).injective.eq_iff]
    obtain ⟨g, hg, ug⟩ := h.2 R s.line r hr
    exact ⟨g, (key g).mp ((equiv g).mp hg), fun i hi =>
      ug i ((equiv i).mpr ((key i).mpr hi))⟩
  obtain ⟨g, hg, _⟩ := factor _ (𝟙 _)
  have fg : f ≫ g = 𝟙 P :=
    (factor P f).unique (by rw [Category.assoc, hg, Category.comp_id]) (Category.id_comp _)
  refine ⟨⟨f, g, fg, hg⟩, t, v, Iso.refl _, hv,
    (pull_iff f.left _ (he P f) t).mpr hf, hc P t, ?_⟩
  intro i
  exact coords_apply b P.hom q (ULift.up i)

lemma empty_zero [IsEmpty X] (N : X.Modules) : IsZero N := by
  let F := SheafOfModules.toSheaf.{u} X.ringCatSheaf
  have h : IsZero (F.obj N) :=
    (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).2 fun x => isEmptyElim x
  rw [IsZero.iff_id_eq_zero]
  apply F.map_injective
  exact h.eq_of_src _ _

lemma empty_of_zero (b : Specs.GeoVolumeTwo.BundleQuotients.Free S 0 ≅ E)
    (R : Over S) (L : LineBundle R.left) (r : (pb R.hom).obj E ⟶ L.val)
    (hr : Epi r) : IsEmpty R.left := by
  have hz : IsZero L.val := by
    rw [IsZero.iff_id_eq_zero]
    apply (cancel_epi r).mp
    apply (coords b R.hom L.val).injective
    funext i
    exact Fin.elim0 i.down
  refine ⟨fun x => ?_⟩
  obtain ⟨U, hx, ⟨e⟩⟩ := L.property x
  have h : IsZero (unit U.toScheme) := by
    apply IsZero.of_iso _ e.symm
    rw [IsZero.iff_id_eq_zero]
    apply ((Scheme.Modules.restrictAdjunction U.ι).homEquiv _ _).injective
    exact hz.eq_of_src _ _
  have he := congrArg (fun k : unit U.toScheme ⟶ unit U.toScheme =>
    k.app ⊤ (1 : Γ(U.toScheme, ⊤))) (h.eq_of_src (𝟙 _) 0)
  let y : U.toScheme := ⟨x, hx⟩
  let r := U.toScheme.presheaf.germ ⊤ y trivial
  have heq : (1 : Γ(U.toScheme, ⊤)) = 0 := he
  exact one_ne_zero ((map_one r.hom).symm.trans ((congrArg r.hom heq).trans (map_zero r.hom)))

theorem existence : Specs.GeoVolumeTwo.BundleQuotients.existence.{u} := by
  intro S E n b
  cases n with
  | succ n => exact positive b
  | zero =>
    let P : Over S := Over.mk (emptyIsInitial.to S)
    have : IsEmpty P.left := isInitial_iff_isEmpty.mp ⟨emptyIsInitial⟩
    let L : LineBundle P.left := ⟨unit _, LineMaps.operations.1 _⟩
    refine ⟨P, L, 0, ⟨fun _ _ _ => (empty_zero L.val).eq_of_src _ _⟩, ?_⟩
    intro R K r hr
    have := empty_of_zero b R K r hr
    let I : IsInitial R.left := isInitialOfIsEmpty
    let g : R ⟶ P := Over.homMk (I.to _) (I.hom_ext _ _)
    exact ⟨g, ⟨(empty_zero _).iso (empty_zero _), (empty_zero K.val).eq_of_tgt _ _⟩,
      fun _ _ => Over.OverMorphism.ext (I.hom_ext _ _)⟩

end GeoVolumeTwo.BundleQuotients
