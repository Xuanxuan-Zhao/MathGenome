import Mathlib.AlgebraicTopology.SimplicialSet.Finite
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotPointed
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotPointedCoherence
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingPointwise
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingCore
import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal

import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotLocal
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotPointedCoherence
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotPointedGeneration
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotPointedProducts
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotPointedSmash
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotPointedTests
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.MotPointed
open Mot Mot.Motivic Mot.Pointed Mot.Relations
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type u} [Field k]

variable {A C D E : SSet.{v}}
open SSet.HomotopyCategory

lemma invertsPost {S : Set (Arrow A)} {F : A ⟶ C} (h : Inverts S F) (G : C ⟶ D) :
    Inverts S (F ≫ G) := by
  intro a ha
  exact MotMappingCore.Pointwise.good_map G (h a ha)

open MotMappingCore.Pointwise

lemma goodFamily (p : A ⊗ C ⟶ D) {x y : Vertex A} (e : mk x ≅ mk y)
    (a : Arrow C) : Good (p.app _ (A.σ 0 x, a)) ↔ Good (p.app _ (A.σ 0 y, a)) := by
  let K := SSet.Truncated.HomotopyCategory.BinaryProduct.curriedInverse
    ((SSet.truncation 2).obj A) ((SSet.truncation 2).obj C)
  let H := Functor.isoWhiskerRight (K.mapIso e) (show ((SSet.truncation 2).obj A ⊗ (SSet.truncation 2).obj C).HomotopyCategory ⥤ D.HomotopyCategory from SSet.mapHomotopyCategory p)
  let b := SSet.Edge.mk' a
  let l := SSet.Edge.ofTruncated ((SSet.Edge.id x).toTruncated.tensor b.toTruncated) (X := A ⊗ C)
  let r := SSet.Edge.ofTruncated ((SSet.Edge.id y).toTruncated.tensor b.toTruncated) (X := A ⊗ C)
  change Good (l.map p).edge ↔ Good (r.map p).edge
  rw [good_iff,good_iff]
  exact NatIso.isIso_map_iff H (homMk b)

lemma namedValue (F : A ⟶ C) (a : Arrow A) :
    (uncurry (𝟙 (Mapping A C))).app _ (a, (Mapping A C).σ 0 (Named F)) = F.app _ a := by
  have e : (A ◁ name F) ≫ uncurry (𝟙 (Mapping A C)) = (ρ_ A).hom ≫ F := by
    rw [← uncurry_natural_left, Category.comp_id]
    exact uncurry_curry _
  have h := NatTrans.naturality_apply (name F) (SimplexCategory.σ (0 : Fin 1)).op PUnit.unit
  change (name F).app _ PUnit.unit = (Mapping A C).σ 0 (Named F) at h
  rw [← h]
  exact congrArg (fun f : A ⊗ 𝟙_ SSet ⟶ C => f.app (Opposite.op ⦋1⦌) (a, PUnit.unit)) e

lemma invertsCongr {F G : A ⟶ C} (h : NaturallyEquivalent F G) (S : Set (Arrow A)) :
    Inverts S F ↔ Inverts S G := by
  have eq (a : Arrow A) : Good (F.app _ a) ↔ Good (G.app _ a) := by
    rw [← namedValue F a, ← namedValue G a]
    exact goodFamily ((β_ _ _).hom ≫ uncurry (𝟙 (Mapping A C))) h.some a
  exact ⟨fun w a ha => (eq a).mp (w a ha), fun w a ha => (eq a).mpr (w a ha)⟩

lemma preservesComp {F : A ⟶ C} {G : C ⟶ D} (hf : Preserves.{v,u} F)
    (hg : Preserves.{v,u} G) : Preserves.{v,u} (F ≫ G) := by
  intro J s f c hc
  obtain ⟨d, ⟨hd, hd'⟩, h⟩ := hf J s f c hc
  obtain ⟨e, ⟨he, he'⟩, h'⟩ := hg J s (f ≫ F) d h
  refine ⟨e, ⟨?_, ?_⟩, h'⟩
  · rw [he, hd]; rfl
  · rw [he', hd', Functor.map_comp, Functor.map_comp]; rfl

def generators (M : Model k) : Set (Arrow (P k)) :=
  (maps M.empty ∪ maps M.squares) ∪ projections M.j

theorem invertsLocalized (M : Model k) {Y : SSet.{u+1}} [Y.Quasicategory]
    (F : P k ⟶ Y) (hF : Preserves.{u+1,u} F) (h : Inverts (generators M) F)
    (T : Set (Arrow (P k))) (ht : Inverts T (localization M)) : Inverts T F := by
  obtain ⟨G, hG, e⟩ := (M.nis.universal Y).2.1 F hF (fun a ha => h a (.inl ha))
  have hl : Inverts (projections (M.j ≫ M.nis.L)) G := by
    rintro _ ⟨a, ha, rfl⟩
    exact (invertsCongr e (projections M.j)).mpr (fun b hb => h b (.inr hb))
      _ ⟨a, ha, rfl⟩
  obtain ⟨K, _, e'⟩ := (M.line.universal Y).2.1 G hG hl
  apply (invertsCongr e T).mp
  intro a ha
  exact (invertsCongr e' (M.nis.L.app _ '' T)).mp
    (by
      rintro _ ⟨b, hb, rfl⟩
      exact invertsPost ht K b hb) _ ⟨a, ha, rfl⟩

theorem stableOfGenerators (M : Model k) (p : P k ⊗ P k ⟶ P k) (sep : Separate p)
    (tests : ∀ x : Vertex (P k),
      Inverts (generators M) (lift (SSet.const x) (𝟙 _) ≫ p ≫ localization M) ∧
      Inverts (generators M) (lift (𝟙 _) (SSet.const x) ≫ p ≫ localization M)) :
    Stable (localization M) p := by
  obtain ⟨_, q, _⟩ := M.line.generated.1.1
  have : (H M).Quasicategory := q
  have h := preservesComp M.nis.preserves M.line.preserves
  intro x a ha
  exact ⟨invertsLocalized M _ (preservesComp (sep x).1 h) (tests x).1 _ ha,
    invertsLocalized M _ (preservesComp (sep x).2 h) (tests x).2 _ ha⟩

open MotKan MotMappingCore Comparison

lemma trivialUnit (h : Contractible A) : Kan.Trivial (toUnit A) := by
  apply (boundary _).mp
  intro n
  constructor
  intro a b sq
  obtain ⟨d, e⟩ := h n a
  exact ⟨⟨d, e, SemiCartesianMonoidalCategory.toUnit_unique _ _⟩⟩

lemma weakOfContractible [A.KanComplex] [C.KanComplex] (p : A ⟶ C)
    (ha : Contractible A) (hc : Contractible C) : WeakEquivalence p := by
  apply (weakIso _).mpr
  have l := trivialIso _ (trivialUnit ha)
  have r := trivialIso _ (trivialUnit hc)
  rw [show toUnit A = p ≫ toUnit C from SemiCartesianMonoidalCategory.toUnit_unique _ _] at l
  constructor
  · have h := l.1
    rwa [compZero, Function.Bijective.of_comp_iff' r.1] at h
  · intro n x
    have h := l.2 n x
    rwa [groupComp, Function.Bijective.of_comp_iff' (r.2 _ _)] at h

lemma arrowEnd (T : SSet.{v}) (a : Arrow C) (i : Fin 2) :
    SSet.const (X := T) (Named (SSet.yonedaEquiv.symm a)) ≫ evalAt C 1 i =
      SSet.const (C.δ i.rev a) := by
  rw [← end_uncurry, constName, uncurry_natural_left, name, uncurry_curry]
  have h : MappingCore.atEnd i T ≫ (Δ[1] ◁ toUnit T) ≫ (ρ_ _).hom =
      SSet.const (X := T) (Y := Δ[0]) (SSet.stdSimplex.obj₀Equiv.symm 0) ≫
        SSet.stdSimplex.δ i.rev := by
    fin_cases i <;> ext n t <;> apply SSet.stdSimplex.ext <;> intro j <;> rfl
  rw [← Category.assoc, ← Category.assoc, Category.assoc (MappingCore.atEnd i T) _ (ρ_ _).hom, h, Category.assoc, SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
    SSet.const_comp]
  rw [show SSet.yonedaEquiv.symm (C.δ i.rev a) = SSet.const (C.δ i.rev a) from
    SSet.yonedaEquiv.injective (by rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const])]
  rw [← SSet.const_comp, SSet.comp_const]

lemma terminalLocal [C.Quasicategory] {t : Vertex C} (ht : ∀ x, Contractible (mappingSpace x t))
    (S : Set (Arrow C)) : Local S t := by
  intro a _
  let X := mappingSpace (C.δ 0 a) t
  have h := condition (𝟙 X)
  rw [end_uncurry, end_uncurry, Category.id_comp, SSet.comp_const, SSet.comp_const] at h
  obtain ⟨d, hd, he⟩ := compose (SSet.const (Named (SSet.yonedaEquiv.symm a)))
    (forgetEndpoints (C.δ 0 a) t) ((arrowEnd X a 1).trans h.1.symm)
  have e := faceEnds d
  rw [hd, he] at e
  let p : X ⟶ mappingSpace (C.δ 1 a) t :=
    pairOver (toUnit _) (d ≫ edgeRestriction C 1) (end_condition.mpr (by
      rw [end_uncurry, end_uncurry, SSet.comp_const, SSet.comp_const]
      exact ⟨e.1.trans (arrowEnd X a 0), e.2.1.trans h.2⟩))
  have : X.KanComplex := mappingKan _ _
  have := mappingKan (C.δ 1 a) t
  exact ⟨p, ⟨d, hd, he, rfl⟩, weakOfContractible p (ht _) (ht _)⟩

open MappingCore

lemma localMono {S : Set (Arrow C)} {R : D ⟶ C} (h : LocalImage S R) : Mono R := by
  constructor
  intro T a b eq
  exact (h.2 T (a ≫ R) (fun t => h.1 (a.app _ t))).unique rfl eq.symm

lemma pathEnds {x y : Vertex C} (a : A ⟶ mappingSpace x y) :
    atEnd 0 A ≫ uncurry (a ≫ forgetEndpoints _ _) = SSet.const x ∧
    atEnd 1 A ≫ uncurry (a ≫ forgetEndpoints _ _) = SSet.const y := by
  simpa only [SSet.comp_const, forgetEndpoints] using condition a

lemma constVertex (x : Vertex C) (y : Vertex A) : (SSet.const (X := A) x).app _ y = x := by
  have h : SSet.const (X := Δ[0]) ((SSet.const (X := A) x).app _ y) = SSet.const x := by
    rw [← SSet.const_comp, SSet.comp_const]
  simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h

lemma localTerminal {S : Set (Arrow C)} {R : D ⟶ C} (h : LocalImage S R)
    (y : Vertex D) (ht : ∀ x, Contractible (mappingSpace x (R.app _ y))) :
    ∀ x, Contractible (mappingSpace x y) := by
  have := localMono h
  intro x n a
  let f := uncurry (a ≫ forgetEndpoints x y)
  let b : (∂Δ[n] : SSet) ⟶ mappingSpace (R.app _ x) (R.app _ y) :=
    makePath (toUnit _) (f ≫ R) (by
      rw [SSet.comp_const, SSet.comp_const, ← Category.assoc, ← Category.assoc,
        show atEnd 0 _ ≫ f = _ from (pathEnds a).1, show atEnd 1 _ ≫ f = _ from (pathEnds a).2,
        SSet.const_comp, SSet.const_comp]; exact ⟨rfl, rfl⟩)
  obtain ⟨d, hd⟩ := ht _ n b
  let g := uncurry (d ≫ forgetEndpoints _ _)
  have hg : ∀ z : Vertex (Δ[1] ⊗ (Δ[n] : SSet.{v})), Local S (g.app _ z) := by
    rintro ⟨i,t⟩
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective i
    fin_cases i
    · change Local S ((atEnd 0 _ ≫ g).app _ t)
      rw [show atEnd 0 _ ≫ g = _ from (pathEnds d).1]
      rw [constVertex]
      exact h.1 _
    · change Local S ((atEnd 1 _ ≫ g).app _ t)
      rw [show atEnd 1 _ ≫ g = _ from (pathEnds d).2]
      rw [constVertex]
      exact h.1 _
  obtain ⟨l, hl, _⟩ := h.2 _ g hg
  have w : atEnd 0 _ ≫ l = SSet.const x ∧ atEnd 1 _ ≫ l = SSet.const y := by
    constructor <;> apply (cancel_mono R).mp <;> rw [Category.assoc, hl, SSet.const_comp]
    · exact (pathEnds d).1
    · exact (pathEnds d).2
  refine ⟨makePath (toUnit _) l (by rw [SSet.comp_const, SSet.comp_const]; exact w),
    over_ext (SemiCartesianMonoidalCategory.toUnit_unique _ _) ?_⟩
  change ∂Δ[n].ι ≫ curry l = a ≫ forgetEndpoints _ _
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry]
  apply (cancel_mono R).mp
  rw [Category.assoc, hl]
  unfold g
  rw [← uncurry_natural_left, ← Category.assoc, hd]
  exact uncurry_curry (f ≫ R)

lemma liftTerminal [C.Quasicategory] {S : Set (Arrow C)} {R : D ⟶ C} (h : LocalImage S R)
    {y : Vertex C} (ht : ∀ x, Contractible (mappingSpace x y)) :
    ∃ z : Vertex D, R.app _ z = y ∧ ∀ x, Contractible (mappingSpace x z) := by
  obtain ⟨g, hg, _⟩ := h.2 (𝟙_ SSet) (SSet.const y) (fun x => by
    rw [constVertex]
    exact terminalLocal ht S)
  have w : R.app _ (g.app _ PUnit.unit) = y := by
    change (g ≫ R).app _ PUnit.unit = _
    rw [hg, constVertex]
  exact ⟨_, w, localTerminal h _ (by rw [w]; exact ht)⟩

theorem terminalInImage (M : Model k) {t : Vertex (P k)} (ht : Terminal t) :
    ∃ y : Vertex (H M), (inclusion M).app _ y = t ∧ Terminal y := by
  obtain ⟨_, hP, _⟩ := M.ambient.1.1
  obtain ⟨_, hD, _⟩ := M.nis.generated.1.1
  obtain ⟨a, ha, ta⟩ := liftTerminal M.nis.full ht
  obtain ⟨b, hb, tb⟩ := liftTerminal M.line.full ta
  exact ⟨b, (congrArg (M.nis.R.app _ ·) hb).trans ha, tb⟩

section UnderFunctor
variable {C D : SSet.{u+1}} (F : C ⟶ D) (t : Vertex C)

def mapUnder : Under t ⟶ Under (F.app _ t) :=
  pairOver (forget t ≫ F) (sectionMap t ≫ (ihom Δ[1]).map F) (end_condition.mpr (by
    have h := condition (𝟙 (Under t))
    rw [Category.id_comp, Category.id_comp, SSet.comp_const, Category.comp_id] at h
    rw [uncurry_natural_right, ← Category.assoc, ← Category.assoc, SSet.comp_const,
      Category.comp_id]
    exact ⟨(congrArg (· ≫ F) h.1).trans (SSet.const_comp t F), congrArg (· ≫ F) h.2⟩))

theorem mapUnderSections :
    mapUnder F t ≫ sectionMap _ = sectionMap t ≫ (ihom Δ[1]).map F := rfl

theorem mapUnderObjects : mapUnder F t ≫ forget _ = forget t ≫ F := rfl

theorem underQuasicategory [C.Quasicategory] : (Under t).Quasicategory :=
  pathsQuasi _ _

end UnderFunctor

theorem localizationInverts (M : Model k) : Inverts (generators M) (localization M) := by
  rintro a (h | ⟨b, hb, rfl⟩)
  · exact invertsPost M.nis.inverts M.line.L a h
  · exact M.line.inverts _ ⟨b, hb, rfl⟩

/-- Use the finite presentations followed by the filtered presentations.
This avoids needing a separate density hypothesis on the chosen Yoneda map. -/
theorem inductionOnPresheaf (M : Model k) (Q : Vertex (P k) → Prop)
    (rep : ∀ b : Vertex (B k), Q (M.j.app _ b))
    (colim : ∀ (J : SSet.{u+1}), Small.{u} J.N → ∀ f : J ⟶ P k,
      (∀ j : Vertex J, Q (f.app _ j)) → ∀ c, IsColimit f c → Q (apex f c))
    (x : Vertex (P k)) : Q x := by
  obtain ⟨G, _, _, g, present⟩ := M.ambient.2.1
  obtain ⟨J, sj, _, f, hf, c, hc, rfl⟩ := present x
  refine colim J sj f (fun j => ?_) c hc
  obtain ⟨K, hk, a, ha, d, hd, e⟩ := g _ (hf j)
  have : Finite K.N := by
    simpa [Filtered.Below, Cardinal.mk_lt_aleph0_iff] using hk
  rw [← e]
  refine colim K (by infer_instance) a (fun i => ?_) d hd
  obtain ⟨b, hb⟩ := ha i
  rw [hb]
  exact rep b

def ProductTests (M : Model k) (p : P k ⊗ P k ⟶ P k) (x : Vertex (P k)) : Prop :=
  Inverts (generators M) (lift (SSet.const x) (𝟙 _) ≫ p ≫ localization M) ∧
  Inverts (generators M) (lift (𝟙 _) (SSet.const x) ≫ p ≫ localization M)

theorem stableOfRepresentables (M : Model k) (p : P k ⊗ P k ⟶ P k) (sep : Separate p)
    (checks : ∀ b : Vertex (B k), ProductTests M p (M.j.app _ b))
    (closed : ∀ (J : SSet.{u+1}), Small.{u} J.N → ∀ f : J ⟶ P k,
      (∀ j : Vertex J, ProductTests M p (f.app _ j)) →
        ∀ c, IsColimit f c → ProductTests M p (apex f c)) :
    Stable (localization M) p :=
  stableOfGenerators M p sep (inductionOnPresheaf M _ checks closed)

open Mot.MappingUniversal
namespace Reflection

def onMaps (R : D ⟶ C) (x y : Vertex D) :
    mappingSpace x y ⟶ mappingSpace (R.app _ x) (R.app _ y) :=
  restrictTo (forgetEndpoints x y ≫ act R)
    (by rw [src, ev, show forgetEndpoints x y ≫ evalAt D 1 0 = SSet.const x from
          by simpa only [Category.id_comp] using (mem (𝟙 (mappingSpace x y))).1,
        SSet.const_comp])
    (by rw [tgt, ev, show forgetEndpoints x y ≫ evalAt D 1 1 = SSet.const y from
          by simpa only [Category.id_comp] using (mem (𝟙 (mappingSpace x y))).2,
        SSet.const_comp])

lemma onMapsLeg (R : D ⟶ C) (x y : Vertex D) :
    onMaps R x y ≫ forgetEndpoints _ _ = forgetEndpoints _ _ ≫ act R := rfl

lemma onMapsMono (R : D ⟶ C) [Mono R] (x y : Vertex D) : Mono (onMaps R x y) := by
  constructor
  intro T a b e
  apply mapExt
  apply uncurry_injective
  apply (cancel_mono R).mp
  have h := congrArg (· ≫ forgetEndpoints _ _) e
  rw [Category.assoc, Category.assoc, onMapsLeg, ← Category.assoc, ← Category.assoc b] at h
  rw [← uncurry_natural_right, ← uncurry_natural_right]
  exact congrArg uncurry h

lemma fullMaps {S : Set (Arrow C)} {R : D ⟶ C} (h : LocalImage S R)
    (x y : Vertex D) : IsIso (onMaps R x y) := by
  have := localMono h
  have := onMapsMono R x y
  let T := mappingSpace (R.app _ x) (R.app _ y)
  let g := uncurry (forgetEndpoints (R.app _ x) (R.app _ y))
  have ends := pathEnds (𝟙 T)
  rw [Category.id_comp] at ends
  have hg : ∀ z : Vertex (Δ[1] ⊗ T), Local S (g.app _ z) := by
    rintro ⟨i,t⟩
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective i
    fin_cases i
    · change Local S ((atEnd 0 T ≫ g).app _ t)
      rw [show atEnd 0 _ ≫ g = _ from ends.1, constVertex]
      exact h.1 _
    · change Local S ((atEnd 1 T ≫ g).app _ t)
      rw [show atEnd 1 _ ≫ g = _ from ends.2, constVertex]
      exact h.1 _
  obtain ⟨l, hl, _⟩ := h.2 _ g hg
  have w : atEnd 0 _ ≫ l = SSet.const x ∧ atEnd 1 _ ≫ l = SSet.const y := by
    constructor <;> apply (cancel_mono R).mp <;> rw [Category.assoc, hl, SSet.const_comp]
    · exact ends.1
    · exact ends.2
  let p : T ⟶ mappingSpace x y :=
    makePath (toUnit _) l (by rw [SSet.comp_const, SSet.comp_const]; exact w)
  have hp : p ≫ onMaps R x y = 𝟙 T := by
    apply mapExt
    rw [Category.assoc, onMapsLeg, ← Category.assoc, Category.id_comp]
    apply uncurry_injective
    change uncurry (curry l ≫ (ihom Δ[1]).map R) = g
    rw [uncurry_natural_right, uncurry_curry, hl]
  exact ⟨p, by rw [← cancel_mono (onMaps R x y), Category.assoc, hp, Category.comp_id,
    Category.id_comp], hp⟩

lemma weakIsoMap [A.KanComplex] [C.KanComplex] (e : A ⟶ C) [IsIso e] :
    WeakEquivalence e :=
  (weakIso _).mpr (anodyneIso _ (SSet.anodyneExtensions.of_isIso _))

lemma fullFaithful [D.Quasicategory] [C.Quasicategory] {S : Set (Arrow C)} {R : D ⟶ C}
    (h : LocalImage S R) : Mot.Yoneda.fullyFaithful R := by
  intro x y
  have := fullMaps h x y
  have := mappingKan x y
  have := mappingKan (R.app _ x) (R.app _ y)
  exact ⟨onMaps R x y, rfl, weakIsoMap _⟩

lemma weakComp [A.KanComplex] [C.KanComplex] [D.KanComplex] {f : A ⟶ C} {g : C ⟶ D}
    (hf : WeakEquivalence f) (hg : WeakEquivalence g) : WeakEquivalence (f ≫ g) :=
  (weakIso _).mpr (((weakIso _).mp hf).comp ((weakIso _).mp hg))

open MotMappingPointwise

lemma nameComponent (η : A ⟶ Arr C) (x : Vertex A) :
    Named (SSet.yonedaEquiv.symm (component η x)) = η.app _ x := by
  let a := SSet.const (X := pt) (η.app _ x)
  change Named (SSet.yonedaEquiv.symm (readSimplex a)) = _
  rw [readSimplex, Equiv.symm_apply_apply, Named, name, ← Category.assoc,
    Iso.hom_inv_id, Category.id_comp, curry_uncurry]
  exact constVertex _ _

lemma comparison [C.Quasicategory] [D.Quasicategory] {R : D ⟶ C}
    (full : Mot.Yoneda.fullyFaithful R) {x : Vertex C} {y z : Vertex D}
    {a : Arrow C} (s : C.δ 1 a = x) (t : C.δ 0 a = R.app _ y)
    (h : Orthogonal a (R.app _ z)) :
    ∃ (e : mappingSpace y z ⟶ mappingSpace x (R.app _ z))
      (b : mappingSpace y z ⟶ Tri C),
      WeakEquivalence e ∧ b ≫ edgeRestriction C 2 = SSet.const (Named (SSet.yonedaEquiv.symm a)) ∧
      b ≫ edgeRestriction C 0 = forgetEndpoints _ _ ≫ act R ∧
      b ≫ edgeRestriction C 1 = e ≫ forgetEndpoints _ _ := by
  unfold Orthogonal CellTests.Orthogonal at h
  rw [s,t] at h
  obtain ⟨p, ⟨u, l, m, r⟩, hp⟩ := h
  obtain ⟨q, hq, hw⟩ := full y z
  have := mappingKan y z
  have := mappingKan (R.app _ y) (R.app _ z)
  have := mappingKan x (R.app _ z)
  exact ⟨q ≫ p, q ≫ u, weakComp hw hp, by rw [Category.assoc,l,SSet.comp_const],
    by rw [Category.assoc,m]; exact hq, by rw [Category.assoc,r,Category.assoc]⟩

lemma arrowInitial [C.Quasicategory] [D.Quasicategory] (R : D ⟶ C) (x : Vertex C)
    (c : Vertex (paths (SSet.const x) R))
    (w : ∀ z : Vertex D, ∃ (e : mappingSpace (foot c) z ⟶ mappingSpace x (R.app _ z))
      (t : mappingSpace (foot c) z ⟶ Tri C),
      WeakEquivalence e ∧ t ≫ edgeRestriction C 2 = SSet.const (bar c) ∧
      t ≫ edgeRestriction C 0 = forgetEndpoints _ _ ≫ act R ∧
      t ≫ edgeRestriction C 1 = e ≫ forgetEndpoints _ _) :
    ∀ d, Contractible (mappingSpace c d) := by
  apply MotMappingExistence.initialOfComparison x R c
  intro z
  unfold MappingUniversal.inc fiberAt
  rw [constVertex]
  exact w z

lemma componentEnds (η : A ⟶ Arr C) (x : Vertex A) :
    C.δ 1 (component η x) = (src C).app _ (η.app _ x) ∧
    C.δ 0 (component η x) = (tgt C).app _ (η.app _ x) :=
  ⟨readEnd (SSet.const (η.app _ x)) _ 0 (SSet.const_comp _ _),
   readEnd (SSet.const (η.app _ x)) _ 1 (SSet.const_comp _ _)⟩

set_option maxHeartbeats 200000 in
lemma unitInitial [C.Quasicategory] [D.Quasicategory] {R : D ⟶ C}
    (full : Mot.Yoneda.fullyFaithful R) (x : Vertex C) (c : Vertex (paths (SSet.const x) R))
    (a : Arrow C) (l : C.δ 1 a = x) (r : C.δ 0 a = R.app _ (foot c))
    (e : Named (SSet.yonedaEquiv.symm a) = bar c)
    (ho : ∀ z : Vertex D, Orthogonal a (R.app _ z)) :
    ∀ d, Contractible (mappingSpace c d) := by
  apply arrowInitial R x c
  intro z
  have w := comparison (R := R) (x := x) (y := foot c) (z := z) (a := a) full l r (ho z)
  rw [e] at w
  exact w

set_option maxHeartbeats 200000 in
lemma unitVertex {C D : SSet.{u+1}} [C.Quasicategory] [D.Quasicategory] {S : Set (Arrow C)}
    {R : D ⟶ C} (h : LocalImage S R) (η : C ⟶ Arr C) (x : Vertex C) (y : Vertex D)
    (s : (src C).app _ (η.app _ x) = x) (t : (tgt C).app _ (η.app _ x) = R.app _ y)
    (hu : ∀ z, Local S z → Orthogonal (component η x) z) :
    ∃ c : Vertex (paths (SSet.const x) R), c.val.1 = y ∧ c.val.2 = η.app _ x ∧ Initial c := by
  let c : Vertex (paths (SSet.const x) R) :=
    ⟨(y, η.app _ x), Prod.ext ((constVertex x y).trans s.symm) t.symm⟩
  exact ⟨c, rfl, rfl, unitInitial (fullFaithful h) x c (component η x)
    ((componentEnds η x).1.trans s) ((componentEnds η x).2.trans t)
    (nameComponent η x) (fun z => hu _ (h.1 z))⟩

lemma compAt (f : A ⟶ C) (g : C ⟶ D) (x : Vertex A) :
    (f ≫ g).app _ x = g.app _ (f.app _ x) := rfl

lemma unitEnds {L : C ⟶ D} {R : D ⟶ C} (η : C ⟶ Arr C)
    (hs : η ≫ evalAt C 1 0 = 𝟙 C) (ht : η ≫ evalAt C 1 1 = L ≫ R) (x : Vertex C) :
    (src C).app _ (η.app _ x) = x ∧ (tgt C).app _ (η.app _ x) = R.app _ (L.app _ x) := by
  unfold src tgt
  rw [← compAt,hs,← compAt η,ht,compAt L]
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 200000 in
lemma adjunction {C D : SSet.{u+1}} [C.Quasicategory] [D.Quasicategory] {S : Set (Arrow C)} {L : C ⟶ D}
    {R : D ⟶ C} (h : LocalImage S R) (u : UnitProperty S L R) : Adj L R := by
  obtain ⟨η, hs, ht, hu⟩ := u
  refine ⟨η, hs, ht, fun x => ?_⟩
  have w := unitEnds (L := L) (R := R) η hs ht x
  exact unitVertex h η x (L.app _ x) w.1 w.2 (hu x)

section TerminalStage
variable {C D : SSet.{u+1}} [C.Quasicategory] [D.Quasicategory]

lemma identityInitial {R : D ⟶ C} (full : Mot.Yoneda.fullyFaithful R) (y : Vertex D) :
    ∃ c : Vertex (paths (SSet.const (R.app _ y)) R), foot c = y ∧
      bar c = (ident (R.app _ y)).app _ PUnit.unit ∧ Initial c := by
  let x := R.app _ y
  let a := ident x
  have ends (i : Fin 2) : (evalAt C 1 i).app _ (a.app _ PUnit.unit) = x :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (identEnd x i) _) PUnit.unit).trans
      (constVertex (A := pt) x PUnit.unit)
  let c : Vertex (paths (SSet.const x) R) :=
    ⟨(y, a.app _ PUnit.unit), Prod.ext ((constVertex x _).trans (ends 0).symm) (ends 1).symm⟩
  refine ⟨c, rfl, rfl, arrowInitial R x c ?_⟩
  intro z
  obtain ⟨p,hp,hw⟩ := full y z
  let b := forgetEndpoints y z ≫ act R
  have bs : b ≫ src C = SSet.const x := by
    rw [show b = p ≫ forgetEndpoints _ _ from hp.symm]
    exact (mem p).1
  refine ⟨p, deg 0 b, hw, ?_, degId 0 b 0 (.inl rfl), ?_⟩
  · rw [MotMappingExistence.degOther 0 b 2 (.inl ⟨rfl,rfl⟩), show b ≫ atI 0 C = _ from bs,
      SSet.comp_const]
    have eq : SSet.const (X := mappingSpace y z) (bar c) = toUnit _ ≫ a := by
      rw [show toUnit (mappingSpace y z) = SSet.const PUnit.unit from
        SemiCartesianMonoidalCategory.toUnit_unique _ _, SSet.const_comp]
    rw [eq]
    apply uncurry_injective
    rw [uncurry_curry, uncurry_natural_left]
    unfold a ident
    rw [uncurry_curry, SSet.comp_const]
  · rw [degId 0 b 1 (.inr rfl)]
    exact hp.symm

lemma terminalOfAdj {R : D ⟶ C} {L : C ⟶ D} (full : Mot.Yoneda.fullyFaithful R)
    (adj : Adj L R) (y : Vertex D) (ht : Terminal y) : Terminal (L.app _ (R.app _ y)) := by
  obtain ⟨_,_,_,u⟩ := adj
  obtain ⟨c, hc, _, ic⟩ := u (R.app _ y)
  obtain ⟨d, hd, _, id'⟩ := identityInitial full y
  have : (paths (SSet.const (R.app _ y)) R).Quasicategory := pathsQuasi _ _
  obtain ⟨p, _⟩ := obtainArrow (ic d)
  let e := p ≫ forgetEndpoints _ _
  have he := goodBetween 0 (x := c) (y := d) ic id' e (mem p).1 (mem p).2
  let f := base (SSet.const (R.app _ y)) R
  apply moveTerminal (e ≫ act f) _ _ _ ht
  · rw [src, ev, show e ≫ evalAt _ 1 0 = _ from (mem p).1, SSet.const_comp]
    exact congrArg (SSet.const (X := pt)) hc
  · rw [tgt, ev, show e ≫ evalAt _ 1 1 = _ from (mem p).2, SSet.const_comp]
    exact congrArg (SSet.const (X := pt)) hd
  · rw [readAct]
    exact good_map f he

lemma reflectsTerminal {S : Set (Arrow C)} {L : C ⟶ D} {R : D ⟶ C}
    (h : LocalImage S R) (u : UnitProperty S L R) (t : Vertex C) (ht : Terminal t) :
    Terminal (L.app _ t) := by
  obtain ⟨y, hy, ty⟩ := liftTerminal h ht
  rw [← hy]
  exact terminalOfAdj (fullFaithful h) (adjunction h u) y ty
end TerminalStage

theorem terminalLocalization (M : Model k) {t : Vertex (P k)} (ht : Terminal t) :
    Terminal ((localization M).app _ t) := by
  obtain ⟨_, hP, _⟩ := M.ambient.1.1
  obtain ⟨_, hD, _⟩ := M.nis.generated.1.1
  obtain ⟨_, hH, _⟩ := M.line.generated.1.1
  exact reflectsTerminal M.line.full M.line.unit _
    (reflectsTerminal M.nis.full M.nis.unit t ht)

lemma emptyUnique {C T : SSet.{u+1}} (a b : T ⟶ Mapping Motivic.Void C) : a = b := by
  apply uncurry_injective
  ext n z
  have hz : z.1.val ∈ (SSet.boundary.{u+1} 0).obj n := z.1.property
  generalize z.1.val = j at hz
  rw [SSet.boundary_zero] at hz
  exact False.elim hz

lemma emptyTerminal {C : SSet.{u+1}} (f : Motivic.Void ⟶ C) (c : Vertex (cones f))
    (hc : IsLimit f c) : Terminal c.val.1 := by
  let p : cones f ⟶ C := first _ _
  let s : C ⟶ cones f := pack (𝟙 C) (SSet.const c.val.2) (emptyUnique _ _) (emptyUnique _ _)
  have hs : s.app _ c.val.1 = c := Subtype.ext (Prod.ext rfl (constVertex c.val.2 c.val.1))
  intro x n a
  have h : Contractible (mappingSpace (s.app _ x) (s.app _ c.val.1)) := by
    rw [hs]
    exact hc _
  obtain ⟨b, hb⟩ := h n (a ≫ onMaps s _ _)
  refine ⟨b ≫ onMaps p _ _, ?_⟩
  rw [← Category.assoc,hb,Category.assoc]
  apply mapExt
  erw [Category.assoc,Category.assoc,onMapsLeg,← Category.assoc (onMaps s _ _), onMapsLeg,
    Category.assoc, act,act,← Functor.map_comp,show s ≫ p = 𝟙 _ from rfl]

theorem terminalDiagram (K : SSet.{u+1}) :
    ∃ t : Vertex (Mapping K Spaces.{u}), Terminal t := by
  have : Spaces.{u}.Quasicategory := MotMappingCore.spaces.1
  have i : Limits.IsInitial (Motivic.Void.{u}) := by
    unfold Motivic.Void
    rw [SSet.boundary_zero]
    exact SSet.Subcomplex.isInitialBot
  have sm : Small.{u} (Motivic.Void.{u}).N := by
    unfold Motivic.Void
    rw [SSet.boundary_zero]
    have : IsEmpty ((⊥ : (Δ[0] : SSet.{u+1}).Subcomplex) : SSet).N :=
      ⟨fun z => z.simplex.property⟩
    infer_instance
  obtain ⟨l,r⟩ := MotMappingExistence.completeSpaces.{u}
  let f := i.to (Mapping K Spaces.{u})
  obtain ⟨c,hc,_⟩ := (MotMappingPointwise.Family.joint f (l _ sm) (r _ sm)).1
  exact ⟨_,emptyTerminal f c hc⟩

theorem pointedBase (M : Model k) :
    ∃ t : Vertex (P k), Terminal t ∧ (∃ y : Vertex (H M), (inclusion M).app _ y = t) ∧
      Terminal ((localization M).app _ t) := by
  obtain ⟨t,ht⟩ := terminalDiagram (B k).op
  obtain ⟨y,hy,_⟩ := terminalInImage M ht
  exact ⟨t,ht,⟨y,hy⟩,terminalLocalization M ht⟩

section ChooseLeft
variable {C D : SSet.{u+1}} [C.Quasicategory] [D.Quasicategory]

lemma leftAdjoint (R : D ⟶ C)
    (h : ∀ x : Vertex C, ∃ a : Vertex (paths (SSet.const x) R), Initial a) :
    ∃ L : C ⟶ D, Adj L R := by
  choose v hv hu using fun x => Frame.chooseVertex 0 R x (h x)
  have := Frame.inner 0 R
  obtain ⟨s, hs, e⟩ := Border.sectionOfLocal Frame.proj (𝟙 C) v hv
    (fun x y => Frame.localOfUniversal _ _ (hu x))
  obtain ⟨l,r⟩ := Frame.sides s
  refine ⟨s ≫ Frame.tip, s ≫ Frame.line, l.trans hs, r, fun x => ?_⟩
  have w (a : Vertex (Frame 0 R)) (y : Vertex C) (ha : Frame.proj.app _ a = y)
      (u : MotMappingPointwise.Universal 0 (Frame.pin a)) :
      ∃ c : Vertex (paths (SSet.const y) R), c.val.1 = Frame.tip.app _ a ∧
        c.val.2 = Frame.line.app _ a ∧ Initial c := by
    subst y
    exact ⟨Frame.pin a,rfl,rfl,u⟩
  exact w (s.app _ x) x (by rw [e,hv]) (by rw [e]; exact hu x)

end ChooseLeft

namespace Free
open MotMappingPointwise.Border
variable {C T : SSet.{u+1}}

def proj (C : SSet.{u+1}) (i : Fin 2) : Mapping bd C ⟶ C :=
  MotKan.ins _ i ≫ (β_ _ _).hom ≫ uncurry (𝟙 (Mapping bd C))

lemma projEq (i : Fin 2) (a : T ⟶ Mapping bd C) :
    a ≫ proj C i = MotKan.ins T i ≫ (β_ _ _).hom ≫ uncurry a := by
  rw [← Category.comp_id a, uncurry_natural_left, Category.comp_id]
  rfl

lemma projZero (a b : T ⟶ C) : pairEnds a b ≫ proj C 0 = a := by
  rw [projEq,pairEnds,uncurry_curry]; rfl

lemma projOne (a b : T ⟶ C) : pairEnds a b ≫ proj C 1 = b := by
  rw [projEq,pairEnds,uncurry_curry]; rfl

lemma projExt {a b : T ⟶ Mapping bd C}
    (l : a ≫ proj C 0 = b ≫ proj C 0) (r : a ≫ proj C 1 = b ≫ proj C 1) : a = b := by
  apply uncurry_injective
  apply (cancel_epi (β_ T bd).hom).mp
  rw [projEq,projEq] at l r
  exact MotKan.both_ext l r

lemma diagProj (i : Fin 2) : diagonal bd C ≫ proj C i = 𝟙 C := by
  rw [projEq,diagonal,uncurry_curry]; rfl

def two (x y : Vertex C) : bd ⟶ C :=
  (ρ_ _).inv ≫ uncurry (pairEnds (SSet.const (X := pt) x) (SSet.const y))

lemma fixedTwo (x y : Vertex C) :
    fixedDiagram (two x y) = pairEnds (SSet.const x) (SSet.const y) := by
  rw [fixedDiagram,name,two,← Category.assoc (ρ_ _).hom, Iso.hom_inv_id, Category.id_comp,
    curry_uncurry,pairPre,SSet.comp_const,SSet.comp_const]

abbrev Pair (t x : Vertex C) := paths (SSet.const x) (forget t)
abbrev tip (t x : Vertex C) : Pair t x ⟶ C := base _ _ ≫ forget t
abbrev left (t x : Vertex C) : Pair t x ⟶ Arr C := base _ _ ≫ sectionMap t
abbrev right (t x : Vertex C) : Pair t x ⟶ Arr C := leg _ _

lemma extract (t x : Vertex C) :
    ∃ p : cocones (two t x) ⟶ Pair t x,
      p ≫ tip t x = base _ _ ∧
      p ≫ left t x = leg _ _ ≫ act (proj C 0) ∧
      p ≫ right t x = leg _ _ ≫ act (proj C 1) := by
  let b : cocones (two t x) ⟶ C := base _ _
  let l : cocones (two t x) ⟶ Arr (Mapping bd C) := leg _ _
  have h := endsOf (𝟙 (cocones (two t x)))
  simp only [Category.id_comp] at h
  have hs : l ≫ src _ = b ≫ fixedDiagram (two t x) := h.1
  have ht : l ≫ tgt _ = b ≫ diagonal bd C := h.2
  have r (i : Fin 2) : (l ≫ act (proj C i)) ≫ tgt _ = b := by
    rw [tgt,ev,show l ≫ evalAt _ 1 1 = _ from ht,Category.assoc,diagProj,Category.comp_id]
  let q : cocones (two t x) ⟶ Under t := pack b (l ≫ act (proj C 0))
    (by rw [src,ev,show l ≫ evalAt _ 1 0 = _ from hs,Category.assoc,fixedTwo,projZero])
    (by rw [r,Category.comp_id])
  let p : cocones (two t x) ⟶ Pair t x := pack q (l ≫ act (proj C 1))
    (by rw [src,ev,show l ≫ evalAt _ 1 0 = _ from hs,Category.assoc,fixedTwo,projOne,
      SSet.comp_const,SSet.comp_const]) (r 1)
  exact ⟨p,rfl,rfl,rfl⟩

lemma combine (t x : Vertex C) :
    ∃ q : Pair t x ⟶ cocones (two t x),
      q ≫ base _ _ = tip t x ∧
      (q ≫ leg _ _) ≫ act (proj C 0) = left t x ∧
      (q ≫ leg _ _) ≫ act (proj C 1) = right t x := by
  let e := curry (pairEnds (uncurry (left t x)) (uncurry (right t x)))
  have el : e ≫ act (proj C 0) = left t x := by
    apply uncurry_injective
    rw [act,uncurry_natural_right]
    unfold e
    rw [uncurry_curry,projZero]
  have er : e ≫ act (proj C 1) = right t x := by
    apply uncurry_injective
    rw [act,uncurry_natural_right]
    unfold e
    rw [uncurry_curry,projOne]
  have l := endsOf (base (SSet.const x) (forget t))
  have r := endsOf (𝟙 (Pair t x))
  simp only [Category.id_comp,Category.comp_id,SSet.comp_const] at l r
  refine ⟨pack (tip t x) e ?_ ?_, rfl, el, er⟩
  · apply projExt
    · rw [src,← ev,el,Category.assoc (tip t x),fixedTwo,projZero,SSet.comp_const]
      exact l.1
    · rw [src,← ev,er,Category.assoc (tip t x),fixedTwo,projOne,SSet.comp_const]
      exact r.1
  · apply projExt
    · rw [tgt,← ev,el,Category.assoc (tip t x),diagProj,Category.comp_id]
      exact l.2
    · rw [tgt,← ev,er,Category.assoc (tip t x),diagProj,Category.comp_id]
      exact r.2

lemma pairIso (t x : Vertex C) : Nonempty (cocones (two t x) ≅ Pair t x) := by
  obtain ⟨p,ptip,pl,pr⟩ := extract t x
  obtain ⟨q,qtip,ql,qr⟩ := combine t x
  refine ⟨⟨p,q,?_,?_⟩⟩
  · apply over_ext
    · change (p ≫ q) ≫ base _ _ = 𝟙 _ ≫ base _ _
      rw [Category.assoc,qtip,ptip,Category.id_comp]
    · change (p ≫ q) ≫ leg _ _ = 𝟙 _ ≫ leg _ _
      rw [Category.assoc,Category.id_comp]
      apply uncurry_injective
      apply projExt
      · rw [← uncurry_natural_right, ← uncurry_natural_right]
        exact congrArg uncurry (show (p ≫ q ≫ leg _ _) ≫ act (proj C 0) = _ by
          rw [Category.assoc,ql,pl])
      · rw [← uncurry_natural_right, ← uncurry_natural_right]
        exact congrArg uncurry (show (p ≫ q ≫ leg _ _) ≫ act (proj C 1) = _ by
          rw [Category.assoc,qr,pr])
  · apply over_ext
    · apply over_ext
      · change ((q ≫ p) ≫ base _ _) ≫ forget t = _
        rw [Category.assoc,Category.assoc]
        change q ≫ p ≫ tip t x = _
        rw [ptip,qtip]
        rfl
      · change ((q ≫ p) ≫ base _ _) ≫ sectionMap t = _
        rw [Category.assoc,Category.assoc]
        change q ≫ p ≫ left t x = _
        rw [pl,← Category.assoc,ql]
        rfl
    · change (q ≫ p) ≫ right t x = _
      rw [Category.assoc,pr,← Category.assoc,qr]
      rfl

lemma transferInitial {D : SSet.{u+1}} (i : C ≅ D) (x : Vertex C) (hx : Initial x) :
    Initial (i.hom.app _ x) := by
  have h (z : Vertex C) : i.inv.app _ (i.hom.app _ z) = z := by
    rw [← compAt, i.hom_inv_id]
    rfl
  intro y n a
  have u := pathEnds a
  let g := uncurry (a ≫ forgetEndpoints _ _)
  have r : atEnd 0 _ ≫ (g ≫ i.inv) = SSet.const x := by
    rw [← Category.assoc,show atEnd 0 _ ≫ g = _ from u.1,SSet.const_comp,h]
  have l : atEnd 1 _ ≫ (g ≫ i.inv) = SSet.const (i.inv.app _ y) := by
    rw [← Category.assoc,show atEnd 1 _ ≫ g = _ from u.2,SSet.const_comp]
  let d : (∂Δ[n] : SSet) ⟶ mappingSpace x (i.inv.app _ y) :=
    makePath (toUnit _) (g ≫ i.inv) (by rw [SSet.comp_const,SSet.comp_const]; exact ⟨r,l⟩)
  obtain ⟨b,hb⟩ := hx _ n d
  have e := pathEnds b
  let k := uncurry (b ≫ forgetEndpoints _ _) ≫ i.hom
  have ends : atEnd 0 _ ≫ k = SSet.const (i.hom.app _ x) ∧ atEnd 1 _ ≫ k = SSet.const y := by
    unfold k
    rw [← Category.assoc,← Category.assoc,e.1,e.2,SSet.const_comp,SSet.const_comp,← compAt i.inv,
      i.inv_hom_id]
    exact ⟨rfl,rfl⟩
  refine ⟨makePath (toUnit _) k (by rw [SSet.comp_const,SSet.comp_const]; exact ends),mapExt ?_⟩
  change ∂Δ[n].ι ≫ curry k = a ≫ forgetEndpoints _ _
  apply uncurry_injective
  rw [uncurry_natural_left,uncurry_curry]
  unfold k
  rw [← Category.assoc,← uncurry_natural_left,← Category.assoc,hb]
  change uncurry (curry (g ≫ i.inv)) ≫ i.hom = g
  rw [uncurry_curry,Category.assoc,i.inv_hom_id,Category.comp_id]

theorem freePointing [C.Quasicategory] (h : HasSmallColimits.{u+1,u} C) (t : Vertex C) :
    ∃ F : C ⟶ Under t, Adj F (forget t) := by
  have := underQuasicategory t
  apply leftAdjoint
  intro x
  have sm : Small.{u} (bd.{u+1}).N := by infer_instance
  obtain ⟨c,hc⟩ := h _ sm (two t x)
  exact ⟨_, transferInitial (pairIso t x).some c hc⟩

end Free

theorem pointing (M : Model k) :
    ∃ t : Vertex (P k), Terminal t ∧
      (∃ y : Vertex (H M), (inclusion M).app _ y = t) ∧
      Terminal ((localization M).app _ t) ∧
      (Under ((localization M).app _ t)).Quasicategory ∧
      (∃ L : Under t ⟶ Under ((localization M).app _ t),
        L ≫ sectionMap _ = sectionMap t ≫ (ihom Δ[1]).map (localization M) ∧
        L ≫ forget _ = forget t ≫ localization M) ∧
      ∃ F : H M ⟶ Under ((localization M).app _ t), Adj F (forget _) := by
  obtain ⟨t,ht,hl,hr⟩ := pointedBase M
  obtain ⟨_,hH,_⟩ := M.line.generated.1.1
  exact ⟨t,ht,hl,hr,underQuasicategory _,⟨mapUnder _ t,rfl,rfl⟩,
    Free.freePointing M.line.generated.1.2 _⟩

end Reflection
end GeoVolumeTwo.MotPointed

namespace GeoVolumeTwo.MotPointed
open Mot Mot.Motivic Mot.Pointed Mot.Relations Mot.MappingUniversal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Colimit
open Mot.MappingCore MotMappingCore MotMappingCore.Pointwise MotMappingPointwise SSet SSet.HomotopyCategory
variable {A C D J K : SSet.{u}}

/-- On vertices with the relative lifting property, the projection reflects equivalences. -/
lemma reflectGood [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) [InnerFibration p]
    (Q : Vertex C → Prop) (hl : ∀ x y, Q x → Q y → Border.Local p x y)
    {e : C _⦋1⦌} (hs : Q (C.δ 1 e)) (ht : Q (C.δ 0 e))
    (h : Good (p.app _ e)) : Good e := by
  have split {x y : Vertex C} (f : Edge x y) (hx : Q x) (hy : Q y)
      (hf : Good (p.app _ f.edge)) : ∃ d : Edge y x, homMk f ≫ homMk d = 𝟙 _ := by
    let g := C.σ 0 x
    have l : C.δ 1 g = C.δ 1 f.edge := (δ_comp_σ_succ_apply 0 x).trans f.src_eq.symm
    obtain ⟨t,h₂,h₁⟩ := outerTwo (g := p.app _ g) hf
      (by rw [← δ_naturality_apply,← δ_naturality_apply,l])
    obtain ⟨a,r,s⟩ := horn₂₀.isPushout.exists_desc (SSet.yonedaEquiv.symm f.edge)
      (SSet.yonedaEquiv.symm g) (by rw [stdSimplex.δ_comp_yonedaEquiv_symm,
        stdSimplex.δ_comp_yonedaEquiv_symm,l])
    have ha : a ≫ p = Λ[2,0].ι ≫ SSet.yonedaEquiv.symm t := by
      apply horn₂₀.isPushout.hom_ext
      · rw [← Category.assoc,r,← Category.assoc,horn.ι_ι,stdSimplex.δ_comp_yonedaEquiv_symm,h₂,
          SSet.yonedaEquiv_symm_comp]
      · rw [← Category.assoc,s,← Category.assoc,horn.ι_ι,stdSimplex.δ_comp_yonedaEquiv_symm,h₁,
          SSet.yonedaEquiv_symm_comp]
    let inc (z : Vertex (Δ[2] : SSet.{u})) : Vertex (Λ[2,0] : SSet.{u}) :=
      ⟨z,by simp [horn_obj_eq_univ (0 : Fin 3) 0]⟩
    let v := fun z => a.app _ (inc z)
    have q (z) : Q (v z) := by
      obtain ⟨i,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective z
      have first (j : Fin 2) : Q (C.δ j f.edge) := by
        fin_cases j
        · change Q (C.δ 0 f.edge); rw [f.tgt_eq]; exact hy
        · change Q (C.δ 1 f.edge); rw [f.src_eq]; exact hx
      have ev (j : Fin 2) : Q (C.δ j (SSet.yonedaEquiv (horn.ι 0 2 (by decide) ≫ a))) := by
        rw [r,Equiv.apply_symm_apply]; exact first j
      unfold v
      fin_cases i
      · have w := ev 1
        rw [SSet.yonedaEquiv_comp,← δ_naturality_apply] at w
        convert w using 3
        apply Subtype.ext
        apply stdSimplex.obj₀Equiv.injective
        rfl
      · have w := ev 0
        rw [SSet.yonedaEquiv_comp,← δ_naturality_apply] at w
        convert w using 3
        apply Subtype.ext
        apply stdSimplex.obj₀Equiv.injective
        rfl
      · have last : Q (C.δ 0 (SSet.yonedaEquiv (horn.ι 0 1 (by decide) ≫ a))) := by
          rw [s,Equiv.apply_symm_apply]; exact (show C.δ 0 g = x from δ_comp_σ_self_apply 0 x) ▸ hx
        rw [SSet.yonedaEquiv_comp,← δ_naturality_apply] at last
        convert last using 3
        apply Subtype.ext
        apply stdSimplex.obj₀Equiv.injective
        rfl
    obtain ⟨b,_,hb,_⟩ := Border.relativeLift p _ _ a ha v
      (fun z => ConcreteCategory.congr_hom (NatTrans.congr_app ha _) (inc z))
      (fun _ => rfl) (fun _ _ _ => hl _ _ (q _) (q _))
    obtain ⟨z,hz⟩ := SSet.yonedaEquiv.symm.surjective b
    apply splitTriangle f z
    · apply SSet.yonedaEquiv.symm.injective
      rw [← stdSimplex.δ_comp_yonedaEquiv_symm,hz,← horn.ι_ι 0 2 (by decide),Category.assoc,hb]
      exact r
    · apply SSet.yonedaEquiv.symm.injective
      rw [← stdSimplex.δ_comp_yonedaEquiv_symm,hz,← horn.ι_ι 0 1 (by decide),Category.assoc,hb]
      exact s
  obtain ⟨d,hd⟩ := split (Edge.mk' e) hs ht h
  let F := mapHomotopyCategory p
  have : IsIso (F.map (homMk (Edge.mk' e))) := by
    rw [show F = mapHomotopyCategory p from rfl,mapHomotopyCategory_map_homMk,← good_iff]
    exact h
  have eq : F.map (homMk d) = inv (F.map (homMk (Edge.mk' e))) := by
    rw [← cancel_epi (F.map (homMk (Edge.mk' e))),← F.map_comp,hd,F.map_id,IsIso.hom_inv_id]
  have hd' : Good (p.app _ d.edge) := by
    rw [show p.app _ d.edge = (d.map p).edge from rfl,good_iff,← mapHomotopyCategory_map_homMk]
    change IsIso (F.map (homMk d))
    rw [eq]; infer_instance
  obtain ⟨b,hb⟩ := split d ht hs hd'
  have eb : homMk (Edge.mk' e) = homMk b := by
    rw [← Category.comp_id (homMk (Edge.mk' e)),← hb,← Category.assoc,hd,Category.id_comp]
  exact ⟨homMk d,hd,by rw [eb,hb]⟩

open Family

lemma universalPin {f : J ⟶ Mapping K C} {c : Vertex (Cones 0 f)}
    {b : K ⟶ Total 0 J C} (hb : Represents c b) (k : Vertex K)
    (hc : ∃ d, Diagram.imageCocone (evaluate C k) f c d ∧ IsColimit _ d) :
    Universal 0 (Frame.pin (b.app _ k)) := by
  have eq : fixedDiagram (f ≫ evaluate C k) =
      SSet.const (X := C) (Frame.proj.app _ (b.app _ k)) := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hb.base _) k
    rw [fixedDiagram,← constName,← turnAt]
    exact congrArg (SSet.const (X := C)) h.symm
  change ∃ d : Vertex (MotMappingPointwise.Span 0 (fixedDiagram (f ≫ evaluate C k)) (diagonal J C)),
    (d.val.1 = (evaluate C k).app _ c.val.1 ∧
     d.val.2 = (act ((ihom J).map (evaluate C k))).app _ c.val.2) ∧ Universal 0 d at hc
  rw [eq] at hc
  obtain ⟨d,⟨l,r⟩,hd⟩ := hc
  have e : d = Frame.pin (b.app _ k) :=
    Subtype.ext (Prod.ext (l.trans (hb.point k).1.symm) (r.trans (hb.point k).2.symm))
  rwa [← e]

/-- Equivalences of diagrams induce equivalences of colimit objects in a coherent family. -/
lemma invertsApex [C.Quasicategory] (p : K ⊗ A ⟶ C) (S : Set (Mot.Relations.Arrow K))
    (hp : ∀ k : Vertex K, Preserves.{u,v} (insert k A ≫ p))
    (sj : Small.{v} J.N) (f : J ⟶ A)
    (hf : ∀ j : Vertex J, Inverts S (lift (𝟙 K) (SSet.const (f.app _ j)) ≫ p))
    (c : Vertex (Mot.cocones f)) (hc : IsColimit f c) :
    Inverts S (lift (𝟙 K) (SSet.const (apex f c)) ≫ p) := by
  let F := curry p
  let d := (mapCocone f F).app _ c
  obtain ⟨b,hb⟩ := Family.rep (i := 0) (f := f ≫ F) d
  have un (k : Vertex K) : Universal 0 (Frame.pin (b.app _ k)) := by
    apply universalPin hb
    have w : insert k A ≫ p = F ≫ evaluate C k := by
      rw [← atK]; unfold F; rw [uncurry_curry]
    have h := hp k
    rw [w] at h
    obtain ⟨z,⟨l,r⟩,hz⟩ := h J sj f c hc
    refine ⟨z,⟨l,?_⟩,hz⟩
    rw [r,Functor.map_comp,Functor.map_comp]; rfl
  have eq : b ≫ Frame.tip = lift (𝟙 K) (SSet.const (apex f c)) ≫ p := by
    have h := hb.witness.obj
    rw [Category.assoc,SSet.const_comp] at h
    apply (cancel_epi (ρ_ K).hom).mp
    change fst K pt ≫ b ≫ Frame.tip = _
    rw [h]
    change uncurry (SSet.const (F.app _ (apex f c))) = _
    rw [← SSet.const_comp,uncurry_natural_left]
    unfold F
    rw [uncurry_curry]
    rfl
  have : InnerFibration (Frame.proj (i := 0) (g := diagonal J C)) := Frame.inner _ _
  rw [← eq]
  intro a ha
  apply good_map Frame.tip (e := b.app _ a)
  apply reflectGood Frame.proj (fun x => Universal 0 (Frame.pin x))
    (fun x y hx _ => Frame.localOfUniversal x y hx)
  · rw [← δ_naturality_apply]; exact un _
  · rw [← δ_naturality_apply]; exact un _
  · change Good ((b ≫ Frame.proj).app _ a)
    rw [hb.base]
    apply detect
    intro j
    change Good ((turn (f ≫ F) ≫ evaluate C j).app _ a)
    rw [← atK,turn,uncurry_curry,uncurry_natural_left]
    unfold F
    rw [uncurry_curry]
    have hj := hf j
    rw [← SSet.const_comp] at hj
    exact hj a ha

lemma invertsBoth {A C J : SSet.{u+1}} [C.Quasicategory] (p : A ⊗ A ⟶ A)
    (L : A ⟶ C) (S : Set (Mot.Relations.Arrow A))
    (sep : Separate p) (h : Preserves.{u+1,u} L)
    (sj : Small.{u} J.N) (f : J ⟶ A)
    (hf : ∀ j : Vertex J, Inverts S (lift (SSet.const (f.app _ j)) (𝟙 A) ≫ p ≫ L) ∧
      Inverts S (lift (𝟙 A) (SSet.const (f.app _ j)) ≫ p ≫ L))
    (c : Vertex (Mot.cocones f)) (hc : IsColimit f c) :
    Inverts S (lift (SSet.const (apex f c)) (𝟙 A) ≫ p ≫ L) ∧
      Inverts S (lift (𝟙 A) (SSet.const (apex f c)) ≫ p ≫ L) := by
  constructor
  · exact invertsApex (K := A) (A := A) ((β_ A A).hom ≫ p ≫ L) S
      (fun x => (preservesComp (sep x).2 h : Preserves.{u+1,u} ((lift (𝟙 A) (SSet.const x) ≫ p) ≫ L))) sj f (fun j => (hf j).1) c hc
  · exact invertsApex (K := A) (A := A) (p ≫ L) S
      (fun x => (preservesComp (sep x).1 h : Preserves.{u+1,u} ((lift (SSet.const x) (𝟙 A) ≫ p) ≫ L))) sj f (fun j => (hf j).2) c hc

end Colimit

theorem productTestsClosed {k : Type u} [Field k] (M : Model k)
    (p : P k ⊗ P k ⟶ P k) (sep : Separate p)
    (J : SSet.{u+1}) (sj : Small.{u} J.N) (f : J ⟶ P k)
    (hf : ∀ j : Vertex J, ProductTests M p (f.app _ j))
    (c : Vertex (Mot.cocones f)) (hc : IsColimit f c) :
    ProductTests M p (apex f c) := by
  obtain ⟨_, q, _⟩ := M.line.generated.1.1
  have : (H M).Quasicategory := q
  have h := preservesComp M.nis.preserves M.line.preserves
  exact Colimit.invertsBoth p (localization M) (generators M) sep h sj f hf c hc

theorem stableFromChecks {k : Type u} [Field k] (M : Model k)
    (p : P k ⊗ P k ⟶ P k) (sep : Separate p)
    (checks : ∀ b : Vertex (B k), ProductTests M p (M.j.app _ b)) :
    Stable (localization M) p :=
  stableOfRepresentables M p sep checks (productTestsClosed M p sep)

end GeoVolumeTwo.MotPointed

namespace GeoVolumeTwo.MotPointed.Adjunction
open Mot Mot.Pointed Mot.MappingCore Mot.MappingUniversal MotMappingCore MotMappingCore.Pointwise
open Comparison MotMappingPointwise MotMappingPointwise.Border Reflection MotKan SSet
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {A C D T : SSet.{u+1}}

lemma localTrivial {p : A ⟶ C} {a b : Vertex A} (h : Border.Local p a b) :
    Mot.Kan.Trivial (onMaps p a b) := by
  apply (MotKan.boundary _).mp
  intro n
  constructor
  intro f g sq
  obtain ⟨d,s,t,l,r⟩ := h (∂Δ[n]) (f ≫ forgetEndpoints _ _) (g ≫ forgetEndpoints _ _)
    (mem f).1 (mem f).2 (mem g).1 (mem g).2
    (by rw [Category.assoc,← onMapsLeg,← Category.assoc,sq.w,Category.assoc])
  refine ⟨⟨restrictTo d s t,mapExt l,mapExt ?_⟩⟩
  rw [Category.assoc,onMapsLeg,← Category.assoc]
  exact r

open Mot.MappingUniversal.Square

/-- For a morphism out of an identity arrow, prescribing its source side
leaves a contractible space of choices of the other side and the square. -/
lemma localTip [C.Quasicategory] {L : A ⟶ C} (a b : Vertex (Frame 1 L))
    (ha : ∀ (T : SSet.{u+1}), Good ((Pointwise.flip T C 1).symm
      (SSet.const (Frame.line.app _ a)))) :
    Border.Local Frame.tip a b := by
  intro T U e d s t l r w
  let W := e ≫ act Frame.line
  have ws : W ≫ src (Arr C) = SSet.const (Frame.line.app _ a) := by
    unfold W; rw [src,ev,s,SSet.const_comp]
  have wt : W ≫ tgt (Arr C) = SSet.const (Frame.line.app _ b) := by
    unfold W; rw [tgt,ev,t,SSet.const_comp]
  have wl : W ≫ act (src C) = U.ι ≫ d ≫ act L := by
    rw [← Category.assoc,← w]; exact (Frame.arrowSides e).2
  let m := SSet.const (X := T) (Frame.line.app _ a)
  let n := SSet.const (X := T) (Frame.line.app _ b)
  have ends (z : Vertex (Frame 1 L)) :
      SSet.const (X := T) (Frame.line.app _ z) ≫ src C =
        SSet.const (Frame.tip.app _ z) ≫ L ∧
      SSet.const (X := T) (Frame.line.app _ z) ≫ tgt C = SSet.const (Frame.proj.app _ z) := by
    have h := Frame.sides (SSet.const (X := T) z)
    simp only [SSet.const_comp] at h
    simp only [SSet.const_comp]
    exact h.symm
  obtain ⟨v,v₂,v₀,iv⟩ := liftSpine U.ι (d ≫ act L) n (tri W 1)
    (by rw [tgt,ev,r]; exact (ends b).1.symm)
    ((left W).trans wl) (by rw [top,wt,SSet.comp_const])
  obtain ⟨u,u₂,u₁,iu⟩ := liftLeft U.ι m (v ≫ edgeRestriction C 1) (tri W 0)
    (by rw [(faceEnds v).1,v₂,src,ev,l]; exact (ends a).1) (ha T)
    (by rw [bottom,ws,SSet.comp_const]) (by rw [← Category.assoc,iv,seam])
  obtain ⟨z,j,k⟩ := Square.glue u v u₁
  have iz : U.ι ≫ z = W := by
    apply Square.ext <;> rw [triPre]
    · rw [j,iu]
    · rw [k,iv]
  obtain ⟨g,gp,gt,gl⟩ := Frame.arrowMake 1 L (z ≫ act (tgt C)) d z rfl
    (by change z ≫ act (src C) = _; rw [← left,k,v₂])
  have endG (i : Fin 2) (x : Vertex (Frame 1 L))
      (hd : d ≫ evalAt A 1 i = SSet.const (Frame.tip.app _ x))
      (hz : z ≫ evalAt (Arr C) 1 i = SSet.const (Frame.line.app _ x)) :
      g ≫ evalAt _ 1 i = SSet.const x := by
    apply Frame.ext
    · rw [← ev,gp,ev,hz,(ends x).2,SSet.const_comp]
    · rw [← ev,gt,hd,SSet.const_comp]
    · rw [← ev,gl,hz,SSet.const_comp]
  refine ⟨g,endG 0 a l (by rw [← bottom,j,u₂]),endG 1 b r (by rw [← top,k,v₀]),?_,gt⟩
  apply Frame.arrowExt
  · rw [Category.assoc,gp,← Category.assoc,iz]; exact (Frame.arrowSides e).1
  · rw [Category.assoc,gt,w]
  · rw [Category.assoc,gl,iz]

lemma overIdentity (p : A ⟶ C) [InnerFibration p] (a b : T ⟶ Arr A)
    (g : T ⟶ Arr C) (w : a ≫ tgt A = b ≫ src A)
    (l : a ≫ act p = still (g ≫ src C)) (r : b ≫ act p = g) :
    ∃ v : T ⟶ Tri A, v ≫ edgeRestriction A 2 = a ∧ v ≫ edgeRestriction A 0 = b ∧
      (v ≫ edgeRestriction A 1) ≫ act p = g := by
  have h₂ : deg 0 g ≫ edgeRestriction C 2 = still (g ≫ src C) := by
    rw [MotMappingExistence.degOther 0 g 2 (.inl ⟨rfl,rfl⟩)]
    rfl
  obtain ⟨t,u,v,s⟩ := lift21 ((ihom T).map p) ((Pointwise.flip T C 2).symm (deg 0 g))
    ((Pointwise.flip T A 1).symm b) ((Pointwise.flip T A 1).symm a)
    ((endpoint_iff a b 0 1).mpr w).symm
    (by rw [← flip_map,face_flip,r,degId 0 g 0 (.inl rfl)])
    (by rw [← flip_map,face_flip,l,h₂])
  refine ⟨Pointwise.flip T A 2 t,?_,?_,?_⟩
  · apply (Pointwise.flip _ _ 1).symm.injective
    rw [← face_flip,Equiv.symm_apply_apply,v]
  · apply (Pointwise.flip _ _ 1).symm.injective
    rw [← face_flip,Equiv.symm_apply_apply,u]
  · apply (Pointwise.flip _ _ 1).symm.injective
    rw [flip_map,← face_flip,Equiv.symm_apply_apply,δ_naturality_apply,s,face_flip,
      degId 0 g 1 (.inr rfl)]

lemma comparisonWeak [A.Quasicategory] [C.Quasicategory] [D.Quasicategory]
    {p : A ⟶ C} {q : A ⟶ D} {a b : Vertex A}
    (h : Border.Local p a b) (k : Border.Local q a b)
    (x y : Vertex C) (l : p.app _ a = x) (r : p.app _ b = y)
    (z t : Vertex D) (m : q.app _ a = z) (n : q.app _ b = t)
    (d : mappingSpace x y ⟶ Arr A) (s : d ≫ src A = SSet.const a)
    (e : d ≫ tgt A = SSet.const b) (w : d ≫ act p = forgetEndpoints x y) :
    ∃ f : mappingSpace x y ⟶ mappingSpace z t, Mot.WeakEquivalence f ∧
      d ≫ act q = f ≫ forgetEndpoints z t := by
  subst x y z t
  let g := restrictTo d s e
  have eq : g ≫ onMaps p a b = 𝟙 _ := by
    apply mapExt
    rw [Category.assoc,onMapsLeg,← Category.assoc,Category.id_comp]
    exact w
  have := mappingKan a b
  have := mappingKan (p.app _ a) (p.app _ b)
  have := mappingKan (q.app _ a) (q.app _ b)
  refine ⟨g ≫ onMaps q a b,(weakIso _).mpr
    ((sectionIso _ (localTrivial h) _ eq).comp (trivialIso _ (localTrivial k))),?_⟩
  rw [Category.assoc,onMapsLeg]; rfl

lemma facesPost (v : T ⟶ Tri A) (q : A ⟶ D) (i : Fin 3) :
    (v ≫ (ihom Δ[2]).map q) ≫ edgeRestriction D i = (v ≫ edgeRestriction A i) ≫ act q := by
  rw [Category.assoc,Category.assoc,edgeRestriction,edgeRestriction]
  exact congrArg (v ≫ ·) ((pre (stdSimplex.δ i)).naturality q)

variable [A.Quasicategory] [C.Quasicategory]

/-- Lift the composite from the identity arrow through the counit section.
Both projections on this mapping space are trivial fibrations. -/
lemma unitComparison (L : A ⟶ C) (s : C ⟶ Frame 1 L)
    (hs : s ≫ Frame.proj = 𝟙 C)
    (hu : ∀ y : Vertex C, MotMappingPointwise.Universal 1 (Frame.pin (s.app _ y)))
    (a : Vertex (Frame 1 L)) (x : Vertex A)
    (hx : Frame.tip.app _ a = x) (ha : Frame.proj.app _ a = L.app _ x)
    (hgood : ∀ T, Good ((Pointwise.flip T C 1).symm (SSet.const (Frame.line.app _ a))))
    (e : Vertex (Arr (Frame 1 L)))
    (es : (src _).app _ e = a) (et : (tgt _).app _ e = s.app _ (L.app _ x))
    (ep : (act Frame.proj).app _ e = frozen Δ[1] (L.app _ x))
    (y : Vertex C) :
    ∃ (f : mappingSpace (L.app _ x) y ⟶ mappingSpace x ((s ≫ Frame.tip).app _ y))
      (t : mappingSpace (L.app _ x) y ⟶ Tri A),
      Mot.WeakEquivalence f ∧
      t ≫ edgeRestriction A 2 = SSet.const ((act Frame.tip).app _ e) ∧
      t ≫ edgeRestriction A 0 = forgetEndpoints _ _ ≫ act (s ≫ Frame.tip) ∧
      t ≫ edgeRestriction A 1 = f ≫ forgetEndpoints _ _ := by
  let g := forgetEndpoints (L.app _ x) y
  have gs : g ≫ src C = SSet.const (L.app _ x) := by
    simpa only [Category.id_comp] using (mem (𝟙 (mappingSpace (L.app _ x) y))).1
  have gt : g ≫ tgt C = SSet.const y := by
    simpa only [Category.id_comp] using (mem (𝟙 (mappingSpace (L.app _ x) y))).2
  have := Frame.inner 1 L
  obtain ⟨v,l,r,w⟩ := overIdentity Frame.proj (SSet.const e) (g ≫ act s) g
    (by rw [SSet.const_comp,et,src,ev,show g ≫ evalAt C 1 0 = _ from gs,SSet.const_comp])
    (by rw [SSet.const_comp,ep,gs]; apply uncurry_injective
        rw [frozenEq,still,uncurry_curry,SSet.comp_const])
    (by rw [actComp,hs,act,CategoryTheory.Functor.map_id,Category.comp_id])
  obtain ⟨f,hf,h⟩ := comparisonWeak (Frame.localOfUniversal a (s.app _ y) (hu y))
    (localTip a _ hgood) _ _ ha (ConcreteCategory.congr_hom (NatTrans.congr_app hs _) y)
    _ _ hx rfl (v ≫ edgeRestriction _ 1)
    (by rw [(faceEnds v).1,l,SSet.const_comp,es])
    (by rw [(faceEnds v).2.1,r,tgt,ev,show g ≫ evalAt C 1 1 = _ from gt,SSet.const_comp]) w
  exact ⟨f,v ≫ (ihom Δ[2]).map Frame.tip,hf,by rw [facesPost,l,SSet.const_comp],
    by rw [facesPost,r,actComp],by rw [facesPost]; exact h⟩

lemma adjOfComparisons (L : A ⟶ C) (R : C ⟶ A) (η : A ⟶ Arr A)
    (l : η ≫ src A = 𝟙 A) (r : η ≫ tgt A = L ≫ R)
    (cmp : ∀ (x : Vertex A) (y : Vertex C),
      ∃ (f : mappingSpace (L.app _ x) y ⟶ mappingSpace x (R.app _ y))
        (t : mappingSpace (L.app _ x) y ⟶ Tri A),
      Mot.WeakEquivalence f ∧ t ≫ edgeRestriction A 2 = SSet.const (η.app _ x) ∧
      t ≫ edgeRestriction A 0 = forgetEndpoints _ _ ≫ act R ∧
      t ≫ edgeRestriction A 1 = f ≫ forgetEndpoints _ _) : Adj L R := by
  refine ⟨η,l,r,fun x => ?_⟩
  obtain ⟨s,t⟩ := unitEnds (L := L) (R := R) η l r x
  let c : Vertex (paths (SSet.const x) R) :=
    ⟨(L.app _ x,η.app _ x),Prod.ext ((MotPointed.constVertex x _).trans s.symm) t.symm⟩
  exact ⟨c,rfl,rfl,arrowInitial _ _ c (cmp x)⟩

lemma unitLift (L : A ⟶ C) (s : C ⟶ Frame 1 L)
    (hs : s ≫ Frame.proj = 𝟙 C)
    (hu : ∀ y : Vertex C, MotMappingPointwise.Universal 1 (Frame.pin (s.app _ y))) :
    ∃ (i : A ⟶ Frame 1 L) (d : A ⟶ Arr (Frame 1 L)),
      i ≫ Frame.proj = L ∧ i ≫ Frame.tip = 𝟙 A ∧ i ≫ Frame.line = still L ∧
      d ≫ src _ = i ∧ d ≫ tgt _ = L ≫ s ∧ d ≫ act Frame.proj = still L := by
  have := Frame.inner 1 L
  obtain ⟨i,ip,it,il⟩ := Frame.make 1 L L (𝟙 A) (still L) (stillEnd L 1)
    (by rw [Category.id_comp]; exact stillEnd L 0)
  obtain ⟨d,ds,dt,dp,_⟩ := relArrowSub Frame.proj i (L ≫ s)
    (by rw [ip,Category.assoc,hs,Category.comp_id])
    (fun x y => Frame.localOfUniversal _ _ (hu (L.app _ y)))
    ⊥ (Subcomplex.isInitialBot.to _) (Subcomplex.isInitialBot.hom_ext _ _)
    (Subcomplex.isInitialBot.hom_ext _ _) (Subcomplex.isInitialBot.hom_ext _ _)
  rw [ip] at dp
  exact ⟨i,d,ip,it,il,ds,dt,dp⟩

omit [A.Quasicategory] [C.Quasicategory] in
lemma values {f : A ⟶ C} {g : C ⟶ D} {h : A ⟶ D} (w : f ≫ g = h) (x : Vertex A) :
    g.app _ (f.app _ x) = h.app _ x := by rw [← compAt,w]

lemma sectionAdj (L : A ⟶ C) (s : C ⟶ Frame 1 L)
    (hs : s ≫ Frame.proj = 𝟙 C)
    (hu : ∀ y : Vertex C, MotMappingPointwise.Universal 1 (Frame.pin (s.app _ y))) :
    Adj L (s ≫ Frame.tip) := by
  obtain ⟨i,d,ip,it,il,ds,dt,dp⟩ := unitLift L s hs hu
  let η := d ≫ act Frame.tip
  have l : η ≫ src A = 𝟙 _ := by unfold η; rw [src,ev,ds,it]
  have r : η ≫ tgt A = L ≫ s ≫ Frame.tip := by unfold η; rw [tgt,ev,dt,Category.assoc]
  refine adjOfComparisons L (s ≫ Frame.tip) η l r (fun x => ?_)
  have good (T : SSet.{u+1}) : Good ((Pointwise.flip T C 1).symm
      (SSet.const (Frame.line.app _ (i.app _ x)))) := by
    have h : Frame.line.app _ (i.app _ x) = frozen Δ[1] (L.app _ x) :=
      (values il x).trans (stillVertex L x)
    rw [h]
    have eq : SSet.const (X := T) (frozen Δ[1] (L.app _ x)) =
        still (𝟙 T) ≫ act (SSet.const (L.app _ x)) := by
      apply uncurry_injective
      rw [frozenEq,act,uncurry_natural_right,SSet.comp_const]
    rw [eq]
    exact fixedGood _ _
  exact unitComparison L s hs hu (i.app _ x) x
    (values it x)
    (values ip x) good (d.app _ x)
    (values ds x)
    (values dt x)
    ((values dp x).trans (stillVertex L x))

/-- Terminal arrows into each object give a coherent right adjoint with
a natural unit and counit. The counit components retain terminality. -/
theorem rightAdjoint (L : A ⟶ C)
    (h : ∀ y : Vertex C, ∃ c : Vertex (paths L (SSet.const y)), Terminal c) :
    ∃ (R : C ⟶ A) (ε : C ⟶ Arr C), Adj L R ∧ ε ≫ src C = R ≫ L ∧ ε ≫ tgt C = 𝟙 C ∧
      ∀ y : Vertex C, ∃ c : Vertex (paths L (SSet.const y)),
        c.val.1 = R.app _ y ∧ c.val.2 = ε.app _ y ∧ Terminal c := by
  choose v hv hu using fun y => Frame.chooseVertex 1 L y (h y)
  have := Frame.inner 1 L
  obtain ⟨s,hs,e⟩ := sectionOfLocal Frame.proj (𝟙 C) v hv
    (fun x y => Frame.localOfUniversal _ _ (hu y))
  refine ⟨s ≫ Frame.tip,s ≫ Frame.line,sectionAdj L s hs (fun y => by rw [e]; exact hu y),
    (Frame.sides s).2,(Frame.sides s).1.trans hs,fun y => ?_⟩
  have atBase (a : Vertex (Frame 1 L)) (z : Vertex C) (hz : Frame.proj.app _ a = z)
      (u : MotMappingPointwise.Universal 1 (Frame.pin a)) :
      ∃ c : Vertex (paths L (SSet.const z)), c.val.1 = Frame.tip.app _ a ∧
        c.val.2 = Frame.line.app _ a ∧ Terminal c := by
    subst z
    exact ⟨Frame.pin a,rfl,rfl,u⟩
  exact atBase (s.app _ y) y (values hs y) (by rw [e]; exact hu y)
end GeoVolumeTwo.MotPointed.Adjunction

namespace GeoVolumeTwo.MotPointed.Binary
open Mot Mot.Pointed Mot.MappingCore Mot.MappingUniversal MotMappingCore MotMappingCore.Pointwise
open Comparison MotMappingPointwise MotMappingPointwise.Border Reflection Reflection.Free SSet
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {A C D : SSet.{u+1}}

lemma transferTerminal (e : C ≅ D) (x : Vertex C) (h : Terminal x) :
    Terminal (e.hom.app _ x) := by
  intro y n a
  have l : e.inv.app _ (e.hom.app _ x) = x := by rw [← compAt,e.hom_inv_id]; rfl
  have r : e.hom.app _ (e.inv.app _ y) = y := by rw [← compAt,e.inv_hom_id]; rfl
  let d := a ≫ forgetEndpoints _ _ ≫ act e.inv
  have ds : d ≫ src C = SSet.const (e.inv.app _ y) := by
    unfold d; rw [← Category.assoc,src,ev,show (a ≫ _) ≫ _ = _ from (mem a).1,SSet.const_comp]
  have dt : d ≫ tgt C = SSet.const x := by
    unfold d; rw [← Category.assoc,tgt,ev,show (a ≫ _) ≫ _ = _ from (mem a).2,SSet.const_comp,l]
  obtain ⟨b,hb⟩ := h _ n (restrictTo d ds dt)
  let f := (b ≫ forgetEndpoints _ _) ≫ act e.hom
  have fs : f ≫ src D = SSet.const y := by
    unfold f; rw [src,ev,show (b ≫ _) ≫ _ = _ from (mem b).1,SSet.const_comp,r]
  have ft : f ≫ tgt D = SSet.const (e.hom.app _ x) := by
    unfold f; rw [tgt,ev,show (b ≫ _) ≫ _ = _ from (mem b).2,SSet.const_comp]
  refine ⟨restrictTo f fs ft,mapExt ?_⟩
  change ∂Δ[n].ι ≫ f = _
  unfold f
  rw [← Category.assoc,← Category.assoc,hb]
  change d ≫ act e.hom = _
  unfold d
  rw [← Category.assoc,actComp,e.inv_hom_id,act,CategoryTheory.Functor.map_id,Category.comp_id]

def postIso (e : C ≅ D) (f g : A ⟶ C) (h k : A ⟶ D)
    (l : f ≫ e.hom = h) (r : g ≫ e.hom = k) : paths f g ≅ paths h k where
  hom := mapPaths (𝟙 A) e.hom (by rw [Category.id_comp,l]) (by rw [Category.id_comp,r])
  inv := mapPaths (𝟙 A) e.inv (by rw [← l,Category.assoc,e.hom_inv_id,Category.id_comp,Category.comp_id])
    (by rw [← r,Category.assoc,e.hom_inv_id,Category.id_comp,Category.comp_id])
  hom_inv_id := by
    apply over_ext
    · rfl
    · change (leg f g ≫ act e.hom) ≫ act e.inv = leg f g
      rw [actComp,e.hom_inv_id,act,CategoryTheory.Functor.map_id,Category.comp_id]
  inv_hom_id := by
    apply over_ext
    · rfl
    · change (leg h k ≫ act e.inv) ≫ act e.hom = leg h k
      rw [actComp,e.inv_hom_id,act,CategoryTheory.Functor.map_id,Category.comp_id]

def diagramIso (C : SSet.{u+1}) : Mapping bd C ≅ C ⊗ C where
  hom := CartesianMonoidalCategory.lift (Free.proj C 0) (Free.proj C 1)
  inv := pairEnds (fst C C) (snd C C)
  hom_inv_id := by
    rw [pairPre]
    apply projExt
    · rw [projZero]; rfl
    · rw [projOne]; rfl
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc,lift_fst,projZero,Category.id_comp]
    · rw [Category.assoc,lift_snd,projOne,Category.id_comp]

def binaryCones (x y : Vertex C) :
    cones (two x y) ≅ paths (CartesianMonoidalCategory.lift (𝟙 C) (𝟙 C))
      (SSet.const (x,y)) := by
  refine postIso (diagramIso C) (diagonal bd C) (fixedDiagram (two x y)) _ _ ?_ ?_
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc,show (diagramIso C).hom ≫ fst C C = Free.proj C 0 from rfl,
        diagProj,lift_fst]
    · rw [Category.assoc,show (diagramIso C).hom ≫ snd C C = Free.proj C 1 from rfl,
        diagProj,lift_snd]
  · rw [fixedTwo]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc,show (diagramIso C).hom ≫ fst C C = Free.proj C 0 from rfl,
        projZero,SSet.const_comp]; rfl
    · rw [Category.assoc,show (diagramIso C).hom ≫ snd C C = Free.proj C 1 from rfl,
        projOne,SSet.const_comp]; rfl

abbrev diag (C : SSet.{u+1}) := CartesianMonoidalCategory.lift (𝟙 C) (𝟙 C)

def PointwiseProduct {K : SSet.{u+1}} (p : Mapping K Spaces.{u} ⊗ Mapping K Spaces.{u} ⟶ Mapping K Spaces.{u}) : Prop :=
  ∃ ε : Mapping K Spaces.{u} ⊗ Mapping K Spaces.{u} ⟶ Arr (Mapping K Spaces.{u} ⊗ Mapping K Spaces.{u}),
    ε ≫ src _ = p ≫ diag _ ∧ ε ≫ tgt _ = 𝟙 _ ∧
    ∀ x y : Vertex (Mapping K Spaces.{u}), ∃ c : Vertex (cones (two x y)),
      c.val.1 = p.app _ (x,y) ∧ ((binaryCones x y).hom.app _ c).val.2 = ε.app _ (x,y) ∧
      IsLimit (two x y) c ∧ ∀ k : Vertex K,
        IsLimit _ ((mapCone (two x y) (evaluate Spaces k)).app _ c)

theorem productAdjoint (K : SSet.{u+1}) :
    ∃ p : Mapping K Spaces.{u} ⊗ Mapping K Spaces.{u} ⟶ Mapping K Spaces.{u},
      Adj (diag _) p ∧ PointwiseProduct p := by
  have : Spaces.{u}.Quasicategory := MotMappingCore.spaces.1
  have : (Mapping K Spaces.{u} ⊗ Mapping K Spaces.{u}).Quasicategory := productQuasi
  have sm : Small.{u} (bd.{u+1}).N := by infer_instance
  obtain ⟨l,r⟩ := MotMappingExistence.completeSpaces.{u}
  have h (x y : Vertex (Mapping K Spaces.{u})) := (Family.joint (two x y) (l _ sm) (r _ sm)).1
  obtain ⟨p,ε,adj,es,et,hp⟩ := Adjunction.rightAdjoint (diag (Mapping K Spaces.{u})) (by
    rintro ⟨x,y⟩
    obtain ⟨c,hc,_⟩ := h x y
    exact ⟨_,transferTerminal (binaryCones x y) c hc⟩)
  refine ⟨p,adj,ε,es,et,fun x y => ?_⟩
  obtain ⟨d,hd,he,ht⟩ := hp (x,y)
  let i := binaryCones x y
  let c := i.inv.app _ d
  have hc : IsLimit (two x y) c := transferTerminal i.symm d ht
  have e : i.hom.app _ c = d := by unfold c; rw [← compAt,i.inv_hom_id]; rfl
  refine ⟨c,hd,?_,hc,?_⟩
  · exact (congrArg (fun z => z.val.2) e).trans he
  · obtain ⟨b,hb,hk⟩ := h x y
    intro k
    exact (imageCone_iff _ _ _).mp ((limitDetection _ b hb hk c).mp hc k)

end GeoVolumeTwo.MotPointed.Binary

namespace GeoVolumeTwo.MotPointed
open Mot Mot.Motivic Mot.Pointed

theorem presheafProduct (k : Type u) [Field k] :
    ∃ p : P k ⊗ P k ⟶ P k, Adj (lift (𝟙 _) (𝟙 _)) p ∧ Binary.PointwiseProduct p :=
  Binary.productAdjoint (B k).op

end GeoVolumeTwo.MotPointed

namespace GeoVolumeTwo.MotPointed.Adjunction
open Mot Mot.Pointed Mot.MappingCore Mot.MappingUniversal MotMappingCore MotMappingCore.Pointwise
open Comparison MotMappingPointwise MotMappingPointwise.Border Reflection MotKan SSet
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {A C D : SSet.{u+1}} [A.Quasicategory] [C.Quasicategory] [D.Quasicategory]

/-- A section of one projection is fully faithful after the other projection
when both induce trivial fibrations on the relevant mapping spaces. -/
lemma fullSection (p : A ⟶ C) (q : A ⟶ D) (j : D ⟶ A) (jq : j ≫ q = 𝟙 D)
    (h : ∀ x y : Vertex D, Border.Local p (j.app _ x) (j.app _ y))
    (k : ∀ x y : Vertex D, Border.Local q (j.app _ x) (j.app _ y)) :
    Mot.Yoneda.fullyFaithful (j ≫ p) := by
  intro x y
  let g := forgetEndpoints x y
  have gs : g ≫ evalAt D 1 0 = SSet.const x := by
    simpa only [Category.id_comp] using (mem (𝟙 (mappingSpace x y))).1
  have gt : g ≫ evalAt D 1 1 = SSet.const y := by
    simpa only [Category.id_comp] using (mem (𝟙 (mappingSpace x y))).2
  obtain ⟨f,hf,w⟩ := comparisonWeak (k x y) (h x y) x y (values jq x) (values jq y)
    ((j ≫ p).app _ x) ((j ≫ p).app _ y) rfl rfl (g ≫ act j)
    (by rw [src,ev,gs,SSet.const_comp]) (by rw [tgt,ev,gt,SSet.const_comp])
    (by rw [actComp,jq,act,CategoryTheory.Functor.map_id,Category.comp_id])
  rw [actComp] at w
  exact ⟨f,w.symm,hf⟩

/-- The two sections induce an adjunction. Lift a unit upstairs over the
identity and project composition with it to compare mapping spaces. -/
lemma correspondence (p : A ⟶ C) (q : A ⟶ D) [InnerFibration q]
    (i : C ⟶ A) (j : D ⟶ A) (ip : i ≫ p = 𝟙 C) (jq : j ≫ q = 𝟙 D)
    (h : ∀ (x : Vertex C) (y : Vertex D), Border.Local p (i.app _ x) (j.app _ y))
    (k : ∀ (x : Vertex C) (y : Vertex D), Border.Local q (i.app _ x) (j.app _ y)) :
    Adj (i ≫ q) (j ≫ p) := by
  let L := i ≫ q
  obtain ⟨d,ds,dt,dq,_⟩ := relArrowSub q i (L ≫ j)
    (by rw [Category.assoc,jq,Category.comp_id])
    (fun x y => k x (L.app _ y))
    ⊥ (Subcomplex.isInitialBot.to _) (Subcomplex.isInitialBot.hom_ext _ _)
    (Subcomplex.isInitialBot.hom_ext _ _) (Subcomplex.isInitialBot.hom_ext _ _)
  let η := d ≫ act p
  have l : η ≫ src C = 𝟙 _ := by unfold η; rw [src,ev,ds,ip]
  have r : η ≫ tgt C = L ≫ j ≫ p := by unfold η; rw [tgt,ev,dt,Category.assoc]
  refine adjOfComparisons L (j ≫ p) η l r (fun x y => ?_)
  let e := d.app _ x
  have es : (src A).app _ e = i.app _ x := values ds x
  have et : (tgt A).app _ e = j.app _ (L.app _ x) := values dt x
  have eq : (act q).app _ e = frozen Δ[1] (L.app _ x) := (values dq x).trans (stillVertex L x)
  let g := forgetEndpoints (L.app _ x) y
  have gs : g ≫ src D = SSet.const (L.app _ x) := by
    simpa only [Category.id_comp] using (mem (𝟙 (mappingSpace (L.app _ x) y))).1
  have gt : g ≫ tgt D = SSet.const y := by
    simpa only [Category.id_comp] using (mem (𝟙 (mappingSpace (L.app _ x) y))).2
  obtain ⟨v,v₂,v₀,w⟩ := overIdentity q (SSet.const e) (g ≫ act j) g
    (by rw [SSet.const_comp,et,src,ev,show g ≫ evalAt D 1 0 = _ from gs,SSet.const_comp])
    (by rw [SSet.const_comp,eq,gs]; apply uncurry_injective
        rw [frozenEq,still,uncurry_curry,SSet.comp_const])
    (by rw [actComp,jq,act,CategoryTheory.Functor.map_id,Category.comp_id])
  obtain ⟨f,hf,z⟩ := comparisonWeak (k x y) (h x y) (L.app _ x) y rfl (values jq y)
    x ((j ≫ p).app _ y) (values ip x) rfl (v ≫ edgeRestriction _ 1)
    (by rw [(faceEnds v).1,v₂,SSet.const_comp,es])
    (by rw [(faceEnds v).2.1,v₀,tgt,ev,show g ≫ evalAt D 1 1 = _ from gt,SSet.const_comp]) w
  exact ⟨f,v ≫ (ihom Δ[2]).map p,hf,by rw [facesPost,v₂,SSet.const_comp]; rfl,
    by rw [facesPost,v₀,actComp],by rw [facesPost]; exact z⟩

end GeoVolumeTwo.MotPointed.Adjunction

namespace GeoVolumeTwo.MotPointed.Adjunction
open Mot Mot.Pointed Mot.MappingCore Mot.MappingUniversal MotMappingCore MotMappingCore.Pointwise
open Comparison MotMappingPointwise MotMappingPointwise.Border Reflection MotKan SSet
open Mot.MappingUniversal.Square
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {A C : SSet.{u+1}}

lemma tipInner [A.Quasicategory] [C.Quasicategory] (i : Fin 2) (R : A ⟶ C) :
    InnerFibration (Frame.tip (i := i) (g := R)) := by
  have : InnerFibration (snd C A) := by
    constructor
    rintro _ _ _ ⟨j,l,r⟩
    refine ⟨fun {a b} w => ?_⟩
    obtain ⟨z,k⟩ := Quasicategory.hornFilling l r (a ≫ fst C A)
    exact ⟨⟨CartesianMonoidalCategory.lift z b,
      CartesianMonoidalCategory.hom_ext _ _ k.symm w.w.symm,rfl⟩⟩
  have := endsInner C
  have : InnerFibration (MotMappingPointwise.Span.obj
      (i := i) (b := fst C A) (g := snd C A ≫ R)) := Dec.baseInner _ _
  rw [innerFibration_iff]
  exact innerFibrations.comp_mem _ _ (mem_innerFibrations _) (mem_innerFibrations _)

/-- Into an invertible arrow, fixing the target side of a square
permits lifting the other side relative to any parameter subcomplex. -/
lemma localTipZero [C.Quasicategory] {R : A ⟶ C} (a b : Vertex (Frame 0 R))
    (hb : ∀ (T : SSet.{u+1}), Good ((Pointwise.flip T C 1).symm
      (SSet.const (Frame.line.app _ b)))) :
    Border.Local Frame.tip a b := by
  intro T U e d s t l r w
  let W := e ≫ act Frame.line
  have ws : W ≫ src (Arr C) = SSet.const (Frame.line.app _ a) := by
    unfold W; rw [src,ev,s,SSet.const_comp]
  have wt : W ≫ tgt (Arr C) = SSet.const (Frame.line.app _ b) := by
    unfold W; rw [tgt,ev,t,SSet.const_comp]
  have wr : W ≫ act (tgt C) = U.ι ≫ d ≫ act R := by
    rw [← Category.assoc,← w]; exact (Frame.arrowSides e).2
  let m := SSet.const (X := T) (Frame.line.app _ a)
  let n := SSet.const (X := T) (Frame.line.app _ b)
  have ends (z : Vertex (Frame 0 R)) :
      SSet.const (X := T) (Frame.line.app _ z) ≫ src C = SSet.const (Frame.proj.app _ z) ∧
      SSet.const (X := T) (Frame.line.app _ z) ≫ tgt C =
        SSet.const (Frame.tip.app _ z) ≫ R := by
    have h := Frame.sides (SSet.const (X := T) z)
    simp only [SSet.const_comp] at h
    simp only [SSet.const_comp]
    exact h
  obtain ⟨u,u₂,u₀,iu⟩ := liftSpine U.ι m (d ≫ act R) (tri W 0)
    (by rw [src,ev,l]; exact (ends a).2)
    (by rw [bottom,ws,SSet.comp_const]) ((right W).trans wr)
  obtain ⟨v,v₀,v₁,iv⟩ := liftRight U.ι n (u ≫ edgeRestriction C 1) (tri W 1)
    (by rw [(faceEnds u).2.1,u₀,tgt,ev,r]; exact (ends b).2) (hb T)
    (by rw [top,wt,SSet.comp_const]) (by rw [← Category.assoc,iu,seam])
  obtain ⟨z,j,k⟩ := Square.glue u v v₁.symm
  have iz : U.ι ≫ z = W := by
    apply Square.ext <;> rw [triPre]
    · rw [j,iu]
    · rw [k,iv]
  obtain ⟨g,gp,gt,gl⟩ := Frame.arrowMake 0 R (z ≫ act (src C)) d z rfl
    (by change z ≫ act (tgt C) = _; rw [← right,j,u₀])
  have endG (i : Fin 2) (x : Vertex (Frame 0 R))
      (hd : d ≫ evalAt A 1 i = SSet.const (Frame.tip.app _ x))
      (hz : z ≫ evalAt (Arr C) 1 i = SSet.const (Frame.line.app _ x)) :
      g ≫ evalAt _ 1 i = SSet.const x := by
    apply Frame.ext
    · rw [← ev,gp,ev,hz,(ends x).1,SSet.const_comp]
    · rw [← ev,gt,hd,SSet.const_comp]
    · rw [← ev,gl,hz,SSet.const_comp]
  refine ⟨g,endG 0 a l (by rw [← bottom,j,u₂]),endG 1 b r (by rw [← top,k,v₀]),?_,gt⟩
  apply Frame.arrowExt
  · rw [Category.assoc,gp,← Category.assoc,iz]; exact (Frame.arrowSides e).1
  · rw [Category.assoc,gt,w]
  · rw [Category.assoc,gl,iz]

lemma pinInitial [A.Quasicategory] [C.Quasicategory] {R : A ⟶ C}
    (full : Mot.Yoneda.fullyFaithful R) (x : Vertex A) (y : Vertex C)
    (c : Vertex (paths (SSet.const y) R)) (hy : y = R.app _ x)
    (hc : foot c = x) (hl : bar c = frozen Δ[1] (R.app _ x)) : Initial c := by
  subst y
  obtain ⟨a,ha,la,ia⟩ := identityInitial full x
  have h : ident (R.app _ x) = SSet.const (frozen Δ[1] (R.app _ x)) := by
    apply uncurry_injective
    rw [ident,uncurry_curry,frozenEq]
  rw [h,MotPointed.constVertex] at la
  have e : c = a := Subtype.ext (Prod.ext (hc.trans ha.symm) (hl.trans la.symm))
  rw [e]
  exact ia

/-- The identity section is universal over the source projection, while
arrows to the section lift locally over the target projection. -/
lemma identitySection [A.Quasicategory] [C.Quasicategory] (R : A ⟶ C)
    (full : Mot.Yoneda.fullyFaithful R) :
    ∃ j : A ⟶ Frame 0 R, j ≫ Frame.tip = 𝟙 A ∧
      (∀ (x : Vertex A) (y : Vertex (Frame 0 R)), Border.Local Frame.proj (j.app _ x) y) ∧
      (∀ (x : Vertex (Frame 0 R)) (y : Vertex A), Border.Local Frame.tip x (j.app _ y)) := by
  obtain ⟨j,jp,jt,jl⟩ := Frame.make 0 R R (𝟙 A) (still R) (stillEnd R 0)
    (by rw [Category.id_comp]; exact stillEnd R 1)
  have e (x : Vertex A) : Frame.line.app _ (j.app _ x) = frozen Δ[1] (R.app _ x) :=
    (values jl x).trans (stillVertex R x)
  refine ⟨j,jt,fun x y => Frame.localOfUniversal _ _ ?_,fun x y => localTipZero _ _ ?_⟩
  · exact pinInitial full x _ (Frame.pin (j.app _ x)) (values jp x) (values jt x) (e x)
  · intro T
    rw [e]
    have eq : SSet.const (X := T) (frozen Δ[1] (R.app _ y)) =
        still (𝟙 T) ≫ act (SSet.const (R.app _ y)) := by
      apply uncurry_injective
      rw [frozenEq,act,uncurry_natural_right,SSet.comp_const]
    rw [eq]
    exact fixedGood _ _

end GeoVolumeTwo.MotPointed.Adjunction

namespace GeoVolumeTwo.MotPointed.Reflection
open Mot Mot.Motivic Mot.Pointed Mot.MappingCore Mot.MappingUniversal
open MotMappingCore MotMappingCore.Pointwise Comparison MotMappingPointwise.Border SSet
open Adjunction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {A C D : SSet.{u+1}} [A.Quasicategory] [C.Quasicategory] [D.Quasicategory]

lemma fullComp {R : C ⟶ A} {S : D ⟶ C}
    (h : Mot.Yoneda.fullyFaithful R) (k : Mot.Yoneda.fullyFaithful S) :
    Mot.Yoneda.fullyFaithful (S ≫ R) := by
  intro x y
  obtain ⟨a,l,wa⟩ := k x y
  obtain ⟨b,r,wb⟩ := h (S.app _ x) (S.app _ y)
  have := mappingKan x y
  have := mappingKan (S.app _ x) (S.app _ y)
  have := mappingKan (R.app _ (S.app _ x)) (R.app _ (S.app _ y))
  rw [compAt,compAt]
  exact ⟨a ≫ b, by rw [Category.assoc,r,← Category.assoc,l,Functor.map_comp,Category.assoc],
    weakComp wa wb⟩

def UnitTest (R : C ⟶ A) (x : Vertex A) (z y : Vertex C) (e : Vertex (Arr A)) : Prop :=
  ∃ (p : mappingSpace z y ⟶ mappingSpace x (R.app _ y)) (a : mappingSpace z y ⟶ Tri A),
    Mot.WeakEquivalence p ∧ a ≫ edgeRestriction _ 2 = SSet.const e ∧
    a ≫ edgeRestriction _ 0 = forgetEndpoints _ _ ≫ act R ∧
    a ≫ edgeRestriction _ 1 = p ≫ forgetEndpoints _ _

lemma initialTest (R : C ⟶ A) (x : Vertex A) (z y : Vertex C) (e : Vertex (Arr A))
    (h : ∃ c : Vertex (paths (SSet.const x) R), c.val.1 = z ∧ c.val.2 = e ∧ Initial c) :
    UnitTest R x z y e := by
  obtain ⟨c,rfl,rfl,hc⟩ := h
  have w := Mot.MappingUniversal.col x R y c hc
  unfold MappingUniversal.inc fiberAt at w
  rw [MotPointed.constVertex] at w
  exact w

/-- The two universal comparisons and the triangle composing the units
give three faces of an inner horn, parameterized by the last mapping space. -/
lemma composeTest (R : C ⟶ A) (S : D ⟶ C) (x : Vertex A) (z : Vertex C)
    (w y : Vertex D) (v : Vertex (Tri A)) (e : Vertex (Arr A)) (f : Vertex (Arr C))
    (l : (edgeRestriction A 2).app _ v = e)
    (r : (edgeRestriction A 0).app _ v = (act R).app _ f)
    (h : UnitTest R x z (S.app _ y) e) (k : UnitTest S z w y f) :
    UnitTest (S ≫ R) x w y ((edgeRestriction A 1).app _ v) := by
  obtain ⟨p,a,hp,a₂,a₀,a₁⟩ := k
  obtain ⟨q,b,hq,b₂,b₀,b₁⟩ := h
  let T := mappingSpace w y
  let X := Mapping T A
  have : InnerFibration (toUnit X) :=
    (quasicategory_iff_of_isTerminal _ isTerminalTensorUnit).mp inferInstance
  let F := (Pointwise.flip T A 2).symm
  obtain ⟨d,da,db,dv,_⟩ := lift31 (toUnit X) PUnit.unit
    (F (a ≫ (ihom Δ[2]).map R)) (F (p ≫ b)) (F (SSet.const v))
    (by unfold F; rw [face_flip,face_flip,facesPost,a₁,Category.assoc,Category.assoc,b₀])
    (by unfold F; rw [face_flip,face_flip,facesPost,a₂,const_comp,const_comp,r])
    (by unfold F; rw [face_flip,face_flip,Category.assoc,b₂,comp_const,const_comp,l])
    rfl rfl rfl
  have := mappingKan w y
  have := mappingKan z (S.app _ y)
  have := mappingKan x (R.app _ (S.app _ y))
  have hcomp := weakComp hp hq
  refine ⟨p ≫ q, Pointwise.flip T A 2 (X.δ 1 d), hcomp, ?_, ?_, ?_⟩
  all_goals
    apply (Pointwise.flip T A 1).symm.injective
    rw [← face_flip,Equiv.symm_apply_apply]
  · refine (δ_comp_δ_apply (i := 1) (j := 2) (by decide) d).symm.trans ((congrArg (X.δ 1) dv).trans ?_)
    unfold F
    rw [face_flip,const_comp]
  · refine (δ_comp_δ_apply (i := 0) (j := 0) (by decide) d).trans ((congrArg (X.δ 0) da).trans ?_)
    unfold F
    rw [face_flip,facesPost,a₀,actComp]
  · refine (δ_comp_δ_apply (i := 1) (j := 1) (by decide) d).symm.trans ((congrArg (X.δ 1) db).trans ?_)
    unfold F
    rw [face_flip,Category.assoc,b₁,Category.assoc]
    rfl

lemma adjComp {L : A ⟶ C} {R : C ⟶ A} {K : C ⟶ D} {S : D ⟶ C}
    (h : Adj L R) (k : Adj K S) : Adj (L ≫ K) (S ≫ R) := by
  obtain ⟨a,l,r,ha⟩ := h
  obtain ⟨b,m,n,hb⟩ := k
  let d := (L ≫ b) ≫ act R
  have ds : d ≫ src _ = a ≫ tgt _ := by
    unfold d
    rw [src,ev,Category.assoc L b,m,Category.comp_id,tgt,r]
  obtain ⟨v,hv,hv'⟩ := Comparison.compose a d ds.symm
  apply adjOfComparisons (L ≫ K) (S ≫ R) (v ≫ edgeRestriction _ 1)
  · rw [(faceEnds v).1,hv]; exact l
  · rw [(faceEnds v).2.1,hv']
    unfold d
    rw [tgt,ev,Category.assoc L b,n,Category.assoc,Category.assoc,Category.assoc]
  intro x y
  exact composeTest R S x (L.app _ x) (K.app _ (L.app _ x)) y
    (v.app _ x) (a.app _ x) (b.app _ (L.app _ x)) (values hv x) (values hv' x)
    (initialTest R x _ _ _ (ha x)) (initialTest S _ _ _ _ (hb (L.app _ x)))

variable {k : Type u} [Field k]

lemma localizationAdj (M : Model k) : Adj (localization M) (inclusion M) := by
  obtain ⟨_,hP,_⟩ := M.ambient.1.1
  obtain ⟨_,hD,_⟩ := M.nis.generated.1.1
  obtain ⟨_,hH,_⟩ := M.line.generated.1.1
  exact adjComp (adjunction M.nis.full M.nis.unit) (adjunction M.line.full M.line.unit)

lemma localizationFull (M : Model k) : Mot.Yoneda.fullyFaithful (inclusion M) := by
  obtain ⟨_,hP,_⟩ := M.ambient.1.1
  obtain ⟨_,hD,_⟩ := M.nis.generated.1.1
  obtain ⟨_,hH,_⟩ := M.line.generated.1.1
  exact fullComp (fullFaithful M.nis.full) (fullFaithful M.line.full)
end GeoVolumeTwo.MotPointed.Reflection

namespace GeoVolumeTwo.MotPointed.UnderLift
open Mot Mot.Pointed Mot.MappingCore Mot.MappingUniversal MotMappingCore MotMappingCore.Pointwise
open Comparison MotMappingPointwise MotMappingPointwise.Border Reflection SSet
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {C D T J : SSet.{u+1}}

/-- An extension prescribed both on the parameter subcomplex and at the
two endpoints of the interval. -/
abbrev rim (S : T.Subcomplex) := (∂Δ[1]).unionProd S

lemma glueEnds (S : T.Subcomplex) (a : (S : SSet) ⟶ Arr C) (f g : T ⟶ C)
    (s : a ≫ src C = S.ι ≫ f) (t : a ≫ tgt C = S.ι ≫ g) :
    ∃ d : (rim S : SSet) ⟶ C,
      Subcomplex.unionProd.ι₁ ∂Δ[1] S ≫ d = uncurry a ∧
      Subcomplex.unionProd.ι₂ ∂Δ[1] S ≫ d = uncurry (pairEnds f g) := by
  apply (Subcomplex.unionProd.isPushout ∂Δ[1] S).exists_desc
  rw [← uncurry_pre_app,← uncurry_natural_left,pairPre,(pairIff _ _ a).mpr ⟨s,t⟩]

lemma gluedOver {S : T.Subcomplex} {a : (S : SSet) ⟶ Arr C} {f g : T ⟶ C}
    {d : (rim S : SSet) ⟶ C}
    (l : Subcomplex.unionProd.ι₁ ∂Δ[1] S ≫ d = uncurry a)
    (r : Subcomplex.unionProd.ι₂ ∂Δ[1] S ≫ d = uncurry (pairEnds f g))
    (p : C ⟶ D) (b : T ⟶ Arr D)
    (s : b ≫ src D = f ≫ p) (t : b ≫ tgt D = g ≫ p)
    (e : a ≫ act p = S.ι ≫ b) : d ≫ p = (rim S).ι ≫ uncurry b := by
  apply (Subcomplex.unionProd.isPushout ∂Δ[1] S).hom_ext
  · rw [← Category.assoc,l,Subcomplex.unionProd.ι₁_ι_assoc,← uncurry_natural_right]
    exact (congrArg uncurry e).trans (uncurry_natural_left _ _)
  · rw [← Category.assoc,r,Subcomplex.unionProd.ι₂_ι_assoc,← uncurry_natural_right,
      pairPost,← uncurry_pre_app,(pairIff _ _ _).mpr ⟨s,t⟩]

lemma fullEnds {S : T.Subcomplex} {a : (S : SSet) ⟶ Arr C} {f g : T ⟶ C}
    {d : (rim S : SSet) ⟶ C}
    (l : Subcomplex.unionProd.ι₁ ∂Δ[1] S ≫ d = uncurry a)
    (r : Subcomplex.unionProd.ι₂ ∂Δ[1] S ≫ d = uncurry (pairEnds f g))
    {z : Δ[1] ⊗ T ⟶ C} (h : (rim S).ι ≫ z = d) :
    curry z ≫ src C = f ∧ curry z ≫ tgt C = g ∧ S.ι ≫ curry z = a := by
  subst d
  rw [Subcomplex.unionProd.ι₁_ι_assoc] at l
  rw [Subcomplex.unionProd.ι₂_ι_assoc] at r
  have w := (pairIff f g (curry z)).mp
    (uncurry_injective (by rw [uncurry_pre_app,uncurry_curry,r]))
  exact ⟨w.1,w.2,uncurry_injective (by rw [uncurry_natural_left,uncurry_curry,l])⟩

def endpoint {n : ℕ} (x : T _⦋n+1⦌) (i : Fin (n+2)) : Vertex T :=
  (SSet.yonedaEquiv.symm x).app _ (stdSimplex.obj₀Equiv.symm i)

/-- A simplex missing from the rim crosses the interval. -/
lemma crosses {n : ℕ} {S : T.Subcomplex} (x : (Δ[1] ⊗ T) _⦋n+1⦌)
    (h : x ∉ (rim S).obj _) :
    endpoint x 0 = (stdSimplex.obj₀Equiv.symm 0,endpoint x.2 0) ∧
    endpoint x (Fin.last _) = (stdSimplex.obj₀Equiv.symm 1,endpoint x.2 (Fin.last _)) := by
  have sur : Function.Surjective (stdSimplex.asOrderHom x.1) := by
    by_contra hh
    exact h (.inr ⟨hh,Set.mem_univ _⟩)
  have eq (i : Fin (n+2)) : endpoint x i =
      (stdSimplex.obj₀Equiv.symm (stdSimplex.asOrderHom x.1 i),endpoint x.2 i) := by
    refine Prod.ext ?_ rfl
    apply stdSimplex.ext
    intro j
    have : j = 0 := by omega
    subst j
    rfl
  obtain ⟨i,hi⟩ := sur 0
  obtain ⟨j,hj⟩ := sur 1
  have l := le_antisymm (((stdSimplex.asOrderHom x.1).monotone (Fin.zero_le i)).trans_eq hi)
    (Fin.zero_le _)
  have r : stdSimplex.asOrderHom x.1 (Fin.last _) = 1 :=
    le_antisymm (Fin.le_last _) (hj ▸ (stdSimplex.asOrderHom x.1).monotone (Fin.le_last j))
  rw [eq 0,eq (Fin.last _),l,r]
  exact ⟨rfl,rfl⟩

lemma fillArrow [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) [InnerFibration p]
    (S : T.Subcomplex) (a : (S : SSet) ⟶ Arr C) (f g : T ⟶ C) (b : T ⟶ Arr D)
    (s : a ≫ src C = S.ι ≫ f) (t : a ≫ tgt C = S.ι ≫ g)
    (u : b ≫ src D = f ≫ p) (v : b ≫ tgt D = g ≫ p) (e : a ≫ act p = S.ι ≫ b)
    (h : ∀ n (x : T _⦋n+1⦌), x ∉ S.obj _ →
      Border.Local p (f.app _ (endpoint x 0)) (g.app _ (endpoint x (Fin.last _)))) :
    ∃ z : T ⟶ Arr C, z ≫ src C = f ∧ z ≫ tgt C = g ∧ S.ι ≫ z = a ∧ z ≫ act p = b := by
  obtain ⟨d,l,r⟩ := glueEnds S a f g s t
  have w := gluedOver l r p b u v e
  let inc (x : Vertex (Δ[1] ⊗ T)) : Vertex (rim S : SSet) :=
    ⟨x,Or.inr ⟨by rw [boundary_obj_eq_univ 0 1]; trivial,Set.mem_univ _⟩⟩
  let y := fun x => d.app _ (inc x)
  have left (x : Vertex T) : y (stdSimplex.obj₀Equiv.symm 0,x) = f.app _ x := by
    rw [pairEnds,uncurry_curry] at r
    exact ConcreteCategory.congr_hom (NatTrans.congr_app r (Opposite.op ⦋0⦌))
      ((((MotKan.ins T 0).app _ x).2,x) : Vertex (bd ⊗ T))
  have right (x : Vertex T) : y (stdSimplex.obj₀Equiv.symm 1,x) = g.app _ x := by
    rw [pairEnds,uncurry_curry] at r
    exact ConcreteCategory.congr_hom (NatTrans.congr_app r (Opposite.op ⦋0⦌))
      ((((MotKan.ins T 1).app _ x).2,x) : Vertex (bd ⊗ T))
  obtain ⟨m,mp,md,_⟩ := relativeLift p _ _ d w y
    (fun x => ConcreteCategory.congr_hom (NatTrans.congr_app w _) (inc x)) (fun _ => rfl)
    (by
      intro n x hx
      change Border.Local p (y (endpoint x 0)) (y (endpoint x (Fin.last _)))
      rw [(crosses x hx).1,(crosses x hx).2,left,right]
      exact h n x.2 (fun hx' => hx (.inl ⟨Set.mem_univ _,hx'⟩)))
  obtain ⟨a₀,a₁,q⟩ := fullEnds l r md
  exact ⟨_,a₀,a₁,q,uncurry_injective (by rw [act,uncurry_natural_right,uncurry_curry,mp])⟩

lemma underEnds {t : Vertex C} (f : J ⟶ Under t) :
    (f ≫ sectionMap t) ≫ src C = SSet.const t ∧
    (f ≫ sectionMap t) ≫ tgt C = f ≫ forget t := by
  simpa only [SSet.comp_const,Category.comp_id] using endsOf f

lemma underExt {t : Vertex C} {a b : J ⟶ Under t}
    (h : a ≫ sectionMap t = b ≫ sectionMap t) : a = b :=
  over_ext (by rw [← (underEnds a).2,← (underEnds b).2,h]) h

lemma liftPointing [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) [InnerFibration p]
    (t : Vertex C) (S : T.Subcomplex) (a : (S : SSet) ⟶ Under t)
    (g : T ⟶ C) (b : T ⟶ Under (p.app _ t))
    (s : a ≫ forget t = S.ι ≫ g) (r : b ≫ forget _ = g ≫ p)
    (w : a ≫ mapUnder p t = S.ι ≫ b)
    (h : ∀ n (x : T _⦋n+1⦌), x ∉ S.obj _ →
      Border.Local p t (g.app _ (endpoint x (Fin.last _)))) :
    ∃ z : T ⟶ Under t, z ≫ forget t = g ∧ S.ι ≫ z = a ∧ z ≫ mapUnder p t = b := by
  obtain ⟨v,vs,vt,va,vb⟩ := fillArrow p S (a ≫ sectionMap t) (SSet.const t) g
    (b ≫ sectionMap _)
    (by rw [(underEnds a).1,SSet.comp_const]) ((underEnds a).2.trans s)
    (by rw [(underEnds b).1,SSet.const_comp]) ((underEnds b).2.trans r)
    (by rw [Category.assoc,← mapUnderSections,← Category.assoc,w,Category.assoc])
    (by intro n x hx; rw [MotPointed.constVertex]; exact h n x hx)
  let z : T ⟶ Under t := pack g v (by rw [vs,SSet.comp_const]) (by rw [vt,Category.comp_id])
  refine ⟨z,rfl,underExt ?_,underExt ?_⟩
  · rw [Category.assoc]; exact va
  · rw [Category.assoc,mapUnderSections,← Category.assoc]; exact vb

/-- Local lifting on based arrows reduces to two instances of local lifting
in the original category, one from the source and one from the basepoint. -/
lemma localUnder [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) [InnerFibration p]
    (t : Vertex C) (x y : Vertex (Under t))
    (h : Border.Local p (foot x) (foot y)) (k : Border.Local p t (foot y)) :
    Border.Local (mapUnder p t) x y := by
  intro T U a b s r bs br w
  let q := mapUnder p t
  have ls : (a ≫ act (forget t)) ≫ src C = SSet.const (foot x) := by
    rw [src,ev,s,SSet.const_comp]; rfl
  have lt : (a ≫ act (forget t)) ≫ tgt C = SSet.const (foot y) := by
    rw [tgt,ev,r,SSet.const_comp]; rfl
  obtain ⟨d,ds,dt,da,db⟩ := h U (a ≫ act (forget t)) (b ≫ act (forget _)) ls lt
    (by rw [src,ev,bs,SSet.const_comp]; rfl)
    (by rw [tgt,ev,br,SSet.const_comp]; rfl)
    (by rw [actComp,← mapUnderObjects,← actComp,w,Category.assoc])
  obtain ⟨m,l,u⟩ := glueEnds U a (SSet.const x) (SSet.const y)
    (by rw [SSet.comp_const,s]) (by rw [SSet.comp_const,r])
  have hm := gluedOver l u (forget t) d (by rw [ds,SSet.const_comp]; rfl)
    (by rw [dt,SSet.const_comp]; rfl) da.symm
  have hw := gluedOver l u q b (by rw [SSet.const_comp]; exact bs)
    (by rw [SSet.const_comp]; exact br) w
  obtain ⟨v,_,vm,vp⟩ := liftPointing p t (rim U) m (uncurry d) (uncurry b) hm
    (by rw [← uncurry_natural_right,← uncurry_natural_right]; exact congrArg uncurry db.symm) hw
    (by
      intro n z hz
      rw [(crosses z hz).2]
      change Border.Local p t ((atEnd 1 T ≫ uncurry d).app _ (endpoint z.2 (Fin.last _)))
      rw [end_uncurry,show d ≫ evalAt C 1 1 = _ from dt,MotPointed.constVertex]
      exact k)
  obtain ⟨a₀,a₁,va⟩ := fullEnds l u vm
  exact ⟨_,a₀,a₁,va,uncurry_injective (by rw [act,uncurry_natural_right,uncurry_curry,vp])⟩

/-- First lift the base of the section. The remaining lifting problem
has the pushout product of the given inclusion with ∂Δ[1] as its left side. -/
lemma liftUnderAnodyne (p : C ⟶ D) [InnerFibration p] (t : Vertex C)
    (S : T.Subcomplex) (h : innerAnodyneExtensions S.ι) :
    HasLiftingProperty S.ι (mapUnder p t) := by
  constructor
  intro a b w
  have : HasLiftingProperty S.ι p := h p (mem_innerFibrations p)
  have sq : CommSq (a ≫ forget t) S.ι p (b ≫ forget _) := by
    constructor
    rw [Category.assoc,← mapUnderObjects,← Category.assoc,w.w,Category.assoc]
  let g := sq.lift
  obtain ⟨d,l,r⟩ := glueEnds S (a ≫ sectionMap t) (SSet.const t) g
    (by rw [(underEnds a).1,SSet.comp_const]) ((underEnds a).2.trans sq.fac_left.symm)
  have q : CommSq d (rim S).ι p (uncurry (b ≫ sectionMap _)) :=
    ⟨gluedOver l r _ _ (by rw [(underEnds b).1,SSet.const_comp])
      ((underEnds b).2.trans sq.fac_right.symm)
      (by rw [Category.assoc,← mapUnderSections,← Category.assoc,w.w,Category.assoc])⟩
  have : HasLiftingProperty (rim S).ι p :=
    innerAnodyneExtensions_unionProd_ι _ S h p (mem_innerFibrations p)
  obtain ⟨s,v,e⟩ := fullEnds l r q.fac_left
  let z : T ⟶ Under t := pack g (curry q.lift) (by rw [s,SSet.comp_const])
    (by rw [v,Category.comp_id])
  refine ⟨⟨z,underExt ?_,underExt ?_⟩⟩
  · rw [Category.assoc]; exact e
  · rw [Category.assoc,mapUnderSections,← Category.assoc]
    change curry q.lift ≫ (ihom Δ[1]).map p = _
    apply uncurry_injective
    rw [uncurry_natural_right,uncurry_curry,q.fac_right]

lemma innerUnder (p : C ⟶ D) [InnerFibration p] (t : Vertex C) :
    InnerFibration (mapUnder p t) := by
  constructor
  rintro _ _ _ ⟨i,l,r⟩
  exact liftUnderAnodyne p t _ (innerAnodyneExtensions.horn_ι l r)

/-- A section of the projection lifts to based objects as soon as all
arrows out of the chosen basepoint into that section lift locally. -/
lemma sectionUnder [C.Quasicategory] [D.Quasicategory]
    (p : C ⟶ D) [InnerFibration p] (t : Vertex C) (j : D ⟶ C)
    (hj : j ≫ p = 𝟙 D) (k : ∀ y : Vertex D, Border.Local p t (j.app _ y)) :
    ∃ z : Under (p.app _ t) ⟶ Under t, z ≫ mapUnder p t = 𝟙 _ ∧
      z ≫ forget t = forget _ ≫ j := by
  obtain ⟨z,f,_,h⟩ := liftPointing p t ⊥ (Subcomplex.isInitialBot.to _)
    (forget (p.app _ t) ≫ j) (𝟙 _) (Subcomplex.isInitialBot.hom_ext _ _)
    (by rw [Category.id_comp,Category.assoc,hj,Category.comp_id])
    (Subcomplex.isInitialBot.hom_ext _ _) (fun _ _ _ => k _)
  exact ⟨z,h,f⟩

open Adjunction
variable {A : SSet.{u+1}}

/-- The section on the right can be lifted on the nose over the based
category, retaining the local mapping-space comparisons for both projections. -/
lemma basedCorrespondence [A.Quasicategory] [C.Quasicategory] [D.Quasicategory]
    (p : A ⟶ C) (q : A ⟶ D) [InnerFibration p] [InnerFibration q] (e : Vertex A)
    (i : Under (p.app _ e) ⟶ Under e)
    (hi : i ≫ mapUnder p e = 𝟙 _)
    (hu : ∀ (x : Vertex (Under (p.app _ e))) (a : Vertex A), Border.Local p (foot (i.app _ x)) a)
    (he : ∀ a, Border.Local p e a)
    (j : D ⟶ A) (hj : j ≫ q = 𝟙 D)
    (hp : ∀ (y : Vertex D) (a : Vertex A), Border.Local p (j.app _ y) a)
    (hq : ∀ (a : Vertex A) (y : Vertex D), Border.Local q a (j.app _ y)) :
    ∃ G : Under (q.app _ e) ⟶ Under (p.app _ e),
      Adj (i ≫ mapUnder q e) G ∧ Mot.Yoneda.fullyFaithful G := by
  have := underQuasicategory e
  have := underQuasicategory (p.app _ e)
  have := underQuasicategory (q.app _ e)
  have := innerUnder q e
  obtain ⟨s,hs,fs⟩ := sectionUnder q e j hj (hq e)
  have footS (x : Vertex (Under (q.app _ e))) :
      foot (s.app _ x) = j.app _ (foot x) := values fs x
  have locQ (x : Vertex (Under e)) (y : Vertex (Under (q.app _ e))) :
      Border.Local (mapUnder q e) x (s.app _ y) :=
    localUnder q e _ _ (by rw [footS]; exact hq _ _) (by rw [footS]; exact hq _ _)
  refine ⟨s ≫ mapUnder p e, correspondence _ _ i s hi hs
    (fun x y => localUnder p e _ _ (hu x _) (he _)) (fun x y => locQ _ y),
    fullSection _ _ s hs ?_ (fun x y => locQ _ y)⟩
  intro x y
  exact localUnder p e _ _ (by rw [footS]; exact hp _ _) (he _)

/-- The graph of a natural unit, with the two coordinates kept explicit. -/
def unitGraph (L : C ⟶ D) (R : D ⟶ C) (η : C ⟶ Arr C)
    (s : η ≫ src C = 𝟙 C) (t : η ≫ tgt C = L ≫ R) : C ⟶ Frame 0 R :=
  pack (CartesianMonoidalCategory.lift (𝟙 C) L) η s t

lemma graphLocal [C.Quasicategory] [D.Quasicategory]
    (L : C ⟶ D) (R : D ⟶ C) (η : C ⟶ Arr C)
    (s : η ≫ src C = 𝟙 C) (t : η ≫ tgt C = L ≫ R)
    (h : ∀ x : Vertex C, ∃ c : Vertex (paths (SSet.const x) R),
      c.val.1 = L.app _ x ∧ c.val.2 = η.app _ x ∧ Initial c)
    (x : Vertex C) (y : Vertex (Frame 0 R)) :
    Border.Local Frame.proj ((unitGraph L R η s t).app _ x) y := by
  apply Frame.localOfUniversal
  obtain ⟨c,l,r,hc⟩ := h x
  have e : c = Frame.pin ((unitGraph L R η s t).app _ x) := Subtype.ext (Prod.ext l r)
  rw [e] at hc
  exact hc

/-- The unit section is a strict section in the first coordinate, and
in the second coordinate it applies the reflector to the given arrow. -/
lemma graphSections (L : C ⟶ D) (R : D ⟶ C) (η : C ⟶ Arr C)
    (s : η ≫ src C = 𝟙 C) (r : η ≫ tgt C = L ≫ R) (t : Vertex C) :
    let i := unitGraph L R η s r
    mapUnder i t ≫ mapUnder Frame.proj (i.app _ t) = 𝟙 (Under t) ∧
    mapUnder i t ≫ mapUnder Frame.tip (i.app _ t) = mapUnder L t := by
  let i := unitGraph L R η s r
  have h : i ≫ Frame.proj = 𝟙 C := rfl
  have k : i ≫ Frame.tip = L := rfl
  constructor
  · apply underExt (t := t)
    change (mapUnder i t ≫ mapUnder Frame.proj (i.app _ t)) ≫ sectionMap (Frame.proj.app _ (i.app _ t)) =
      𝟙 _ ≫ sectionMap t
    rw [Category.assoc,mapUnderSections,← Category.assoc,mapUnderSections,Category.assoc,
      ← Functor.map_comp,h,CategoryTheory.Functor.map_id,Category.comp_id,Category.id_comp]
  · apply underExt (t := L.app _ t)
    change (mapUnder i t ≫ mapUnder Frame.tip (i.app _ t)) ≫ sectionMap (Frame.tip.app _ (i.app _ t)) =
      mapUnder L t ≫ sectionMap (L.app _ t)
    rw [Category.assoc,mapUnderSections,← Category.assoc,mapUnderSections,Category.assoc,
      ← Functor.map_comp,k,mapUnderSections]

/-- A reflection induces a reflection on undercategories, based at an
arbitrary object and its image. The intermediary is the category of
arrows from the unit at the basepoint in the comma category of R. -/
theorem underReflection [C.Quasicategory] [D.Quasicategory]
    {L : C ⟶ D} {R : D ⟶ C} (adj : Adj L R) (full : Mot.Yoneda.fullyFaithful R)
    (t : Vertex C) :
    ∃ G : Under (L.app _ t) ⟶ Under t, Adj (mapUnder L t) G ∧ Mot.Yoneda.fullyFaithful G := by
  obtain ⟨η,s,r,h⟩ := adj
  let i := unitGraph L R η s r
  have hp := Frame.inner 0 R
  have hq := tipInner 0 R
  obtain ⟨j,hj,pj,qj⟩ := identitySection R full
  obtain ⟨li,ri⟩ := graphSections L R η s r t
  obtain ⟨G,ha,hf⟩ := basedCorrespondence Frame.proj Frame.tip (i.app _ t) (mapUnder i t) li
    (fun x y => graphLocal L R η s r h (foot x) y) (graphLocal L R η s r h t)
    j hj pj qj
  refine ⟨G,?_,hf⟩
  rw [← ri]
  exact ha

end GeoVolumeTwo.MotPointed.UnderLift

namespace GeoVolumeTwo.MotPointed
open Mot Mot.Pointed Mot.Motivic Reflection
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- Reflect a pointed presheaf by applying both localization stages to
its structure arrow. The right adjoint is fully faithful on mapping spaces. -/
theorem pointedReflection {k : Type u} [Field k] (M : Model k) (t : Vertex (P k)) :
    ∃ G : Under ((localization M).app _ t) ⟶ Under t,
      Adj (mapUnder (localization M) t) G ∧ Mot.Yoneda.fullyFaithful G := by
  obtain ⟨_,hP,_⟩ := M.ambient.1.1
  obtain ⟨_,hH,_⟩ := M.line.generated.1.1
  exact UnderLift.underReflection (localizationAdj M) (localizationFull M) t

/-- Assemble the pointed construction using one localization model,
one presheaf product, and the same smash functor throughout. -/
theorem construction_conditional
    (models : Motivic.Expected.construction.{u})
    (coherence : Based.Expected.coherence.{u})
    (generation : Based.Expected.generation.{u})
    (separate : Based.Expected.productSeparate.{u})
    (smash : Based.Expected.smash.{u})
    (tests : MotPointedTests.Expected.productTests.{u}) :
    Pointed.Expected.construction.{u} := by
  intro k inst
  obtain ⟨M⟩ := models k
  obtain ⟨p,hp,_⟩ := presheafProduct k
  have sep : Separate p := separate M p hp
  have stable := stableFromChecks M p sep (tests M p hp sep)
  obtain ⟨t,ht,hl,hr,_,_,F,hF⟩ := pointing M
  let L := mapUnder (localization M) t
  have ls := mapUnderSections (localization M) t
  have lo := mapUnderObjects (localization M) t
  obtain ⟨G,ha,hg⟩ := pointedReflection M t
  obtain ⟨present,gen⟩ := generation M t ht hl hr L G ls lo ha hg F hF
  obtain ⟨raw,sm,quot,hs,hd,pres,formula⟩ :=
    smash M t ht hl hr L G ls lo ha hg F hF p hp sep stable
  have mon := coherence M t ht hl hr L G ls lo ha hg F hF sm hs pres
  exact ⟨M, ⟨{
    prod := p
    product := hp
    separate := sep
    stable := stable
    pt := t
    terminal := ht
    localPt := hl
    reflected := hr
    L := L
    sections := ls
    objects := lo
    R := G
    adj := ha
    full := hg
    presentable := present
    free := F
    pointing := hF
    generated := gen
    raw := raw
    quotient := quot
    sm := sm
    smash := hs
    descends := hd
    coherent := mon
    preserves := pres
    formula := formula }⟩⟩

end GeoVolumeTwo.MotPointed

universe v8_closure_87ade8539949fa0d_u0
theorem _root_.«GeoVolumeTwo».«MotPointed».«construction» : _root_.«GeoVolumeTwo».«Mot».«Pointed».«Expected».«construction».{v8_closure_87ade8539949fa0d_u0} :=
  @_root_.«GeoVolumeTwo».«MotPointed».«construction_conditional».{v8_closure_87ade8539949fa0d_u0} (@_root_.«GeoVolumeTwo».«MotLocal».«construction».{v8_closure_87ade8539949fa0d_u0}) (@_root_.«GeoVolumeTwo».«Mot».«Based».«coherence».{v8_closure_87ade8539949fa0d_u0}) (@_root_.«GeoVolumeTwo».«Mot».«Based».«generation».{v8_closure_87ade8539949fa0d_u0}) (@_root_.«GeoVolumeTwo».«Mot».«Based».«productSeparate».{v8_closure_87ade8539949fa0d_u0}) (@_root_.«GeoVolumeTwo».«Mot».«Based».«smash».{v8_closure_87ade8539949fa0d_u0}) (@_root_.«GeoVolumeTwo».«MotPointedTests».«productTests».{v8_closure_87ade8539949fa0d_u0})
