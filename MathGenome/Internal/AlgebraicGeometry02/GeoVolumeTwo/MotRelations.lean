import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotRelations
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotRelationsRank
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotRelationsCells
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotRelationsTransfer

/-!
# Reflection at a small set of arrows

The cell construction supplies a universal arrow for each vertex. We assemble these
arrows into a functor and a coherent unit using the projection from the category
of arrows with local target. We test colimit comparisons on families indexed by
arbitrary simplicial sets, and prove full faithfulness on mapping spaces of functors.
-/

open CategoryTheory MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.MotRelations
open Mot Mot.Relations

variable {C : SSet.{u}}

/-- The raised rank gives filtered presentations, hence in particular presentations
by small colimits. Both ends of every relation are compact at this same rank. -/
theorem commonRank : Relations.Expected.commonRank.{u,v} := by
  intro C hC S sS
  obtain ⟨κ, hr, hκ, ends, G, sg, _, cg, gen⟩ := MotRelationsRank.raised C hC S sS
  refine ⟨κ, hr, hκ, ⟨G, sg, cg, ?_⟩, ends⟩
  intro y
  obtain ⟨J, sj, _, rest⟩ := gen y
  exact ⟨J, sj, rest⟩

lemma local_iff_extensions [C.Quasicategory] (S : Set (Relations.Arrow C)) (z : Vertex C) :
    Local S z ↔ ∀ a ∈ S, ∃ p, Restriction a z p ∧ Kan.HomotopyTest p :=
  MotRelationsCells.local_iff_extensions S z

variable (S : Set (Relations.Arrow C))

def localObjects : C.Subcomplex where
  obj n := {x | ∀ a : n ⟶ Opposite.op ⦋0⦌, Local S (C.map a x)}
  map {n m} f := by
    intro x hx a
    have h := hx (f ≫ a)
    rw [C.map_comp] at h
    exact h

lemma localImage : LocalImage S (localObjects S).ι := by
  constructor
  · intro x
    have h := x.property (𝟙 _)
    rw [C.map_id] at h
    exact h
  intro T f hf
  have h : SSet.Subcomplex.range f ≤ localObjects S := by
    rintro n _ ⟨x, rfl⟩ a
    rw [← NatTrans.naturality_apply]
    exact hf _
  exact ⟨SSet.Subcomplex.lift f h, rfl, fun g e => (cancel_mono (localObjects S).ι).mp e⟩

instance localQuasicategory [C.Quasicategory] : (localObjects S : SSet).Quasicategory where
  hornFilling' n i f h0 hn := by
    obtain ⟨σ, e⟩ := SSet.Quasicategory.hornFilling' (f ≫ (localObjects S).ι) h0 hn
    have hs (x : Vertex Δ[n+2]) : Local S (σ.app _ x) := by
      let y : Vertex (Λ[n+2,i] : SSet) := ⟨x, by rw [SSet.horn_obj_zero]; trivial⟩
      change Local S ((Λ[n+2,i].ι ≫ σ).app _ y)
      rw [← e]
      exact (localImage S).1 _
    obtain ⟨g, hg, _⟩ := (localImage S).2 _ σ hs
    refine ⟨g, (cancel_mono (localObjects S).ι).mp ?_⟩
    rw [Category.assoc, hg, e]

open MotMappingCore MotMappingCore.Pointwise MotMappingCore.Pointwise.Comparison
open Mot.MappingUniversal

open MotRelationsCells.Transport (onMaps onMaps_forget EquivEdge src_trivial tgt_trivial
  rawEdge raw_src raw_tgt equiv_of_good)
open SSet
variable {A B : SSet.{u}}

variable {D E : SSet.{u}}

lemma preserves_comp (L : C ⟶ D) (F : D ⟶ E)
    (hL : Preserves.{u,v} L) (hF : Preserves.{u,v} F) :
    Preserves.{u,v} (L ≫ F) := by
  intro J s f c hc
  obtain ⟨d, ⟨a,b⟩, hd⟩ := hL J s f c hc
  obtain ⟨e, ⟨k,l⟩, he⟩ := hF J s (f ≫ L) d hd
  refine ⟨e, ⟨?_, ?_⟩, he⟩
  · rw [k,a]
    rfl
  · rw [l,b,Functor.map_comp,Functor.map_comp]
    rfl

lemma inverts_comp (L : C ⟶ D) (F : D ⟶ E) (hL : Inverts S L) :
    Inverts S (L ≫ F) := by
  intro a ha
  exact good_map F (hL a ha)

/-- Once extensions and full faithfulness are known, only the reflector
itself needs to be checked for preservation and inversion. -/
lemma universal_of_descent (L : C ⟶ D) (hL : Preserves.{u,v} L) (inv : Inverts S L)
    (ext : ∀ (Y : SSet.{u}) [Y.Quasicategory] (F : C ⟶ Y),
      Preserves.{u,v} F → Inverts S F →
        ∃ G : D ⟶ Y, Preserves.{u,v} G ∧ NaturallyEquivalent (L ≫ G) F)
    (ff : ∀ (Y : SSet.{u}) [Y.Quasicategory] (F G : D ⟶ Y),
      Preserves.{u,v} F → Preserves.{u,v} G → FullyFaithfulOn L F G) :
    Universal.{u,v} S L := by
  intro Y _
  exact ⟨fun F hF => ⟨preserves_comp L F hL hF, inverts_comp S L F inv⟩, ext Y, ff Y⟩

namespace Transport
open Mot.Kan

lemma onMaps_comp (f : A ⟶ B) (g : B ⟶ C) (x y : Vertex A) :
    onMaps (f ≫ g) x y = onMaps f x y ≫ onMaps g (f.app _ x) (f.app _ y) := by
  apply mapExt
  rw [onMaps_forget]
  rfl

lemma via_unit [C.Quasicategory] (H : C ⟶ Arr C) (h : H ≫ src C = 𝟙 C)
    (x y : Vertex C) (hx : EquivEdge (H.app _ x)) (hy : EquivEdge (H.app _ y)) :
    MotKan.SphereIso (onMaps (H ≫ tgt C) x y) := by
  have aux {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z)
      (hq : Trivial q) (e : MotKan.SphereIso (p ≫ q)) : MotKan.SphereIso p := by
    have k := MotKan.trivialIso q hq
    have a := e.1
    rw [MotKan.compZero] at a
    refine ⟨(Function.Bijective.of_comp_iff' k.1 _).mp a, fun n t => ?_⟩
    have b := e.2 n t
    rw [MotKan.groupComp] at b
    exact (Function.Bijective.of_comp_iff' (k.2 n _) _).mp b
  rw [onMaps_comp]
  refine MotKan.SphereIso.comp (aux _ _ (src_trivial _ _ hx) ?_)
    (MotKan.trivialIso _ (tgt_trivial _ _ hy))
  rw [← onMaps_comp]
  change MotKan.SphereIso (onMaps (H ≫ src C) x y)
  rw [h]
  have hid : onMaps (𝟙 C) x y = 𝟙 (mappingSpace x y) := by
    apply mapExt
    rw [onMaps_forget,act,(ihom Δ[1]).map_id,Category.comp_id,Category.id_comp]
    rfl
  rw [hid]
  have := mappingKan x y
  exact MotKan.anodyneIso (𝟙 (mappingSpace x y)) (anodyneExtensions.of_isIso _)

lemma cancel_middle {X Y Z W : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z) (r : Z ⟶ W)
    (h : MotKan.SphereIso (p ≫ q)) (k : MotKan.SphereIso (q ≫ r)) :
    MotKan.SphereIso p := by
  have a := h.1
  have b := k.1
  rw [MotKan.compZero] at a b
  refine ⟨⟨Function.Injective.of_comp a.1, fun y => ?_⟩, fun n x => ?_⟩
  · obtain ⟨t,ht⟩ := a.2 (mapπ₀ q y)
    exact ⟨t,Function.Injective.of_comp b.1 ht⟩
  have c := h.2 n x
  have d := k.2 n (p.app _ x)
  rw [MotKan.groupComp] at c d
  refine ⟨Function.Injective.of_comp c.1,fun y => ?_⟩
  obtain ⟨t,ht⟩ := c.2 (onGroup q (n+1) (p.app _ x) y)
  exact ⟨t,Function.Injective.of_comp d.1 ht⟩

lemma raw_post (H : C ⟶ Arr D) (F : D ⟶ E) (x : Vertex C) :
    component (H ≫ act F) x = F.app _ (component H x) :=
  MotRelationsCells.Families.raw_act F (H.app _ x)

def whisker (H : C ⟶ Arr D) (Y : SSet.{u}) :
    Mapping D Y ⟶ Arr (Mapping C Y) :=
  curry (curry ((α_ C Δ[1] (Mapping D Y)).inv ≫
    (((β_ C Δ[1]).hom ≫ uncurry H) ▷ Mapping D Y) ≫ uncurry (𝟙 (Mapping D Y))))

lemma whisker_end (H : C ⟶ Arr D) (Y : SSet.{u}) (i : Fin 2) :
    whisker H Y ≫ evalAt _ 1 i = (pre (H ≫ evalAt _ 1 i)).app Y := by
  rw [← end_uncurry,whisker,uncurry_curry]
  apply uncurry_injective
  rw [uncurry_natural_left,uncurry_curry,uncurry_pre,← end_uncurry,uncurry_id_eq_ev]
  rfl

lemma pre_named (f : C ⟶ D) (F : D ⟶ E) :
    ((pre f).app E).app _ (Named F) = Named (f ≫ F) := by
  have h : name F ≫ (pre f).app E = name (f ≫ F) := by
    apply uncurry_injective
    rw [uncurry_pre_app,name,name,uncurry_curry,uncurry_curry]
    rfl
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (Opposite.op ⦋0⦌)) PUnit.unit

lemma whisker_raw (H : C ⟶ Arr D) (F : D ⟶ E) :
    rawEdge ((whisker H E).app _ (Named F)) =
      (Pointwise.flip C E 1).symm (H ≫ act F) := by
  rw [Equiv.eq_symm_apply,Pointwise.flip_def,rawEdge,Equiv.symm_apply_apply,
    ← const_comp,constName,whisker]
  apply uncurry_injective
  rw [act,uncurry_natural_right]
  simp only [uncurry_curry,uncurry_natural_left]
  have e := uncurry_natural_left (name F) (𝟙 (Mapping D E))
  rw [Category.comp_id,name,uncurry_curry] at e
  change ((uncurry H) ≫ (ρ_ D).inv) ≫
      (D ◁ name F) ≫ uncurry (𝟙 (Mapping D E)) = _
  unfold name
  rw [← e]
  rfl

lemma good_whisker_edge [E.Quasicategory] (H : C ⟶ Arr D) (F : D ⟶ E)
    (h : ∀ x, Good (F.app _ (component H x))) :
    Good (rawEdge ((whisker H E).app _ (Named F))) := by
  rw [whisker_raw]
  apply Pointwise.detect
  intro x
  rw [eval_flip]
  change Good (component (H ≫ act F) x)
  rw [raw_post]
  exact h x

lemma pre_unit [E.Quasicategory] (H : C ⟶ Arr C) (s : H ≫ src C = 𝟙 C)
    (R : C ⟶ C) (t : H ≫ tgt C = R) (F G : C ⟶ E)
    (hF : ∀ x, Good (F.app _ (component H x)))
    (hG : ∀ x, Good (G.app _ (component H x))) :
    MotKan.SphereIso (onMaps ((pre R).app E) (Named F) (Named G)) := by
  have e : whisker H E ≫ src _ = 𝟙 _ := by
    rw [src,whisker_end,show H ≫ evalAt C 1 0 = 𝟙 C from s,pre_id]
    rfl
  have q := via_unit (whisker H E) e (Named F) (Named G)
    (equiv_of_good _ (good_whisker_edge H F hF)) (equiv_of_good _ (good_whisker_edge H G hG))
  have w : whisker H E ≫ tgt _ = (pre R).app E := by
    rw [tgt,whisker_end,show H ≫ evalAt C 1 1 = R from t]
  rw [w] at q
  exact q

lemma maps_congr {f : A ⟶ B} {x y : Vertex A} {z w : Vertex B}
    (e : f.app _ x = z) (k : f.app _ y = w) (h : MotKan.SphereIso (onMaps f x y))
    [A.Quasicategory] [B.Quasicategory] :
    ∃ p : mappingSpace x y ⟶ mappingSpace z w,
      p ≫ forgetEndpoints _ _ = forgetEndpoints _ _ ≫ act f ∧ Mot.WeakEquivalence p := by
  subst z w
  have := mappingKan x y
  have := mappingKan (f.app _ x) (f.app _ y)
  exact ⟨onMaps f x y, rfl, (MotKan.weakIso _).mpr h⟩

/-- Precomposition is fully faithful if the unit is inverted by L and
the identity of D is naturally equivalent to i followed by L. -/
lemma fully_faithful [E.Quasicategory] (L : C ⟶ D) (i : D ⟶ C)
    (H : C ⟶ Arr C) (s : H ≫ src C = 𝟙 C) (t : H ≫ tgt C = L ≫ i)
    (h : ∀ x, Good (L.app _ (component H x)))
    (K : D ⟶ Arr D) (u : K ≫ src D = 𝟙 D) (v : K ≫ tgt D = i ≫ L)
    (k : ∀ x, Good (component K x)) (F G : D ⟶ E) :
    FullyFaithfulOn L F G := by
  have a := pre_unit K u _ v F G (fun x => good_map F (k x)) (fun x => good_map G (k x))
  have b := pre_unit H s _ t (L ≫ F) (L ≫ G)
    (fun x => good_map F (h x)) (fun x => good_map G (h x))
  rw [pre_map,NatTrans.comp_app,onMaps_comp] at a b
  rw [← pre_named L F,← pre_named L G] at b
  exact maps_congr (pre_named L F) (pre_named L G) (cancel_middle _ _ _ a b)

lemma descent_iso [E.Quasicategory] (H : C ⟶ Arr C) (s : H ≫ src C = 𝟙 C)
    (R : C ⟶ C) (t : H ≫ tgt C = R) (F : C ⟶ E)
    (h : ∀ x, Good (F.app _ (component H x))) : NaturallyEquivalent (R ≫ F) F := by
  let a := (whisker H E).app _ (Named F)
  have g : Good (rawEdge a) := good_whisker_edge H F h
  have e : (Mapping C E).δ 1 (rawEdge a) = Named F := by
    rw [raw_src]
    change (whisker H E ≫ evalAt _ 1 0).app (Opposite.op ⦋0⦌) (Named F) = _
    rw [whisker_end,show H ≫ evalAt _ 1 0 = 𝟙 C from s,pre_id]
    rfl
  have d : (Mapping C E).δ 0 (rawEdge a) = Named (R ≫ F) := by
    rw [raw_tgt]
    change (whisker H E ≫ evalAt _ 1 1).app (Opposite.op ⦋0⦌) (Named F) = _
    rw [whisker_end,show H ≫ evalAt _ 1 1 = R from t,pre_named]
  let f : Edge (Named F) (Named (R ≫ F)) := ⟨rawEdge a,e,d⟩
  have := (good_iff f).mp g
  exact ⟨(asIso (HomotopyCategory.homMk f)).symm⟩

end Transport
namespace Classes
open SSet.HomotopyCategory MappingUniversal.Square
open CartesianMonoidalCategory
variable {x y z : Vertex C}

open MotRelationsCells.Classes (readSimplex encode read_encode edgeOf encode_end read_square
  underlyingArrow asEdge toHom toHom_surj toHom_inj Tests tests_of_orthogonal good_of_tests)

lemma tests_square {w : Vertex C} (a : Edge x y) (b : Edge y z) (c : Edge x w)
    (d : Edge w z) (h : homMk a ≫ homMk b = homMk c ≫ homMk d)
    (u : Vertex C) (ha : Tests a u) (hb : Tests b u) (hc : Tests c u) :
    Tests d u := by
  unfold Tests at *
  apply (Function.Bijective.of_comp_iff' hc _).mp
  have l := ha.comp hb
  convert l using 1
  funext f
  simp only [Function.comp_apply,← Category.assoc,h]

variable {R : C ⟶ C}

def unitEdge (H : C ⟶ Arr C) (s : H ≫ src C = 𝟙 C) (t : H ≫ tgt C = R)
    (x : Vertex C) : Edge x (R.app _ x) :=
  edgeOf (SSet.const x ≫ H) (by rw [Category.assoc,s,Category.comp_id])
    (by rw [Category.assoc,t,const_comp])

lemma unitEdge_eq (H : C ⟶ Arr C) (s : H ≫ src C = 𝟙 C) (t : H ≫ tgt C = R)
    (x : Vertex C) : (unitEdge H s t x).edge = component H x := by
  change readSimplex (SSet.const x ≫ H) = _
  rw [const_comp]
  rfl

lemma naturality (H : C ⟶ Arr C) (s : H ≫ src C = 𝟙 C) (t : H ≫ tgt C = R)
    (e : Edge x y) :
    homMk e ≫ homMk (unitEdge H s t y) = homMk (unitEdge H s t x) ≫ homMk (e.map R) := by
  -- In this square the unit edges run horizontally.
  symm
  apply read_square (encode e.edge ≫ act H)
  · rw [src,ev,(encode_end e).1]; rfl
  · unfold act
    rw [Category.assoc,← CategoryTheory.Functor.map_comp,t]
    change SSet.yonedaEquiv ((ρ_ _).inv ≫ uncurry (encode e.edge ≫ (ihom Δ[1]).map R)) = _
    rw [uncurry_natural_right,← Category.assoc,SSet.yonedaEquiv_comp]
    exact congrArg (R.app _) (read_encode e.edge)
  · unfold act
    rw [Category.assoc,← CategoryTheory.Functor.map_comp,s,(ihom Δ[1]).map_id,Category.comp_id,
      read_encode]
  · rw [tgt,ev,(encode_end e).2]; rfl

lemma inverted_by_unit [C.Quasicategory] (H : C ⟶ Arr C) (s : H ≫ src C = 𝟙 C)
    (t : H ≫ tgt C = R) (localR : ∀ x, Local S (R.app _ x))
    (unit : ∀ x z, Local S z → Orthogonal (component H x) z)
    (e : Edge x y) (he : ∀ z, Local S z → Orthogonal e.edge z) :
    Good (R.app _ e.edge) := by
  have test (z : Vertex C) (hz : Local S z) : Tests (e.map R) z := by
    apply tests_square e (unitEdge H s t y) (unitEdge H s t x) _ (naturality H s t e)
    · exact tests_of_orthogonal _ (he z hz)
    · apply tests_of_orthogonal
      rw [unitEdge_eq]
      exact unit y z hz
    · apply tests_of_orthogonal
      rw [unitEdge_eq]
      exact unit x z hz
  exact good_of_tests (e.map R) (test _ (localR x)) (test _ (localR y))

open Transport

lemma toHom_map (i : D ⟶ C) {x y : Vertex D} (b : π₀ (mappingSpace x y)) :
    toHom (mapπ₀ (onMaps i x y) b) = (mapHomotopyCategory i).map (toHom b) := by
  obtain ⟨b,rfl⟩ := π₀.mk_surjective b
  rw [mapπ₀_mk]
  change homMk (asEdge _) = (mapHomotopyCategory i).map (homMk (asEdge b))
  rw [mapHomotopyCategory_map_homMk]
  apply congrArg homMk
  ext
  change readSimplex (SSet.const ((onMaps i x y).app _ b) ≫ forgetEndpoints _ _) =
    i.app _ (readSimplex (underlyingArrow b))
  rw [← const_comp,Category.assoc,onMaps_forget,← Category.assoc]
  change SSet.yonedaEquiv ((ρ_ _).inv ≫ uncurry (underlyingArrow b ≫ (ihom Δ[1]).map i)) = _
  rw [uncurry_natural_right,← Category.assoc,SSet.yonedaEquiv_comp]
  rfl

variable {S} {i : D ⟶ C}

lemma full_of_local (hi : LocalImage S i) : MotRelationsTransfer.Full i := by
  intro T f hT
  apply hi.2 T f
  intro j
  obtain ⟨z, hz⟩ := hT j
  rw [← hz]
  exact hi.1 z

lemma inclusion_mono (hi : LocalImage S i) : Mono i :=
  MotRelationsTransfer.inclusion_mono (full_of_local hi)

lemma lift_family (hi : LocalImage S i) (v : A ⟶ Arr C) (p q : A ⟶ D)
    (s : v ≫ src C = p ≫ i) (t : v ≫ tgt C = q ≫ i) :
    ∃ w : A ⟶ Arr D, w ≫ act i = v ∧ w ≫ src D = p ∧ w ≫ tgt D = q :=
  MotRelationsTransfer.lift_family (full_of_local hi) v p q s t

def FullFamilies (i : D ⟶ C) : Prop :=
  ∀ {A : SSet.{u}} (v : A ⟶ Arr C) (p q : A ⟶ D),
    v ≫ src C = p ≫ i → v ≫ tgt C = q ≫ i →
      ∃ w : A ⟶ Arr D, w ≫ act i = v ∧ w ≫ src D = p ∧ w ≫ tgt D = q

lemma maps_iso [Mono i] (hi : FullFamilies i) (x y : Vertex D) :
    IsIso (onMaps i x y) := by
  let M := mappingSpace (i.app _ x) (i.app _ y)
  have h := MappingUniversal.mem (𝟙 M)
  rw [Category.id_comp] at h
  obtain ⟨w,e,s,t⟩ := hi (forgetEndpoints (i.app _ x) (i.app _ y))
    (SSet.const x) (SSet.const y) (by rw [const_comp]; exact h.1) (by rw [const_comp]; exact h.2)
  let r := restrictTo w s t
  have hr : r ≫ onMaps i x y = 𝟙 M := by
    apply mapExt
    rw [Category.assoc,onMaps_forget,← Category.assoc,Category.id_comp]
    exact e
  have inj {T : SSet.{u}} (a b : T ⟶ mappingSpace x y) (hab : a ≫ onMaps i x y = b ≫ onMaps i x y) :
      a = b := by
    apply mapExt
    apply uncurry_injective
    apply (cancel_mono i).mp
    rw [← uncurry_natural_right,← uncurry_natural_right, Category.assoc,Category.assoc,
      ← show onMaps i x y ≫ forgetEndpoints _ _ =
        forgetEndpoints x y ≫ (ihom Δ[1]).map i from rfl,← Category.assoc,hab,Category.assoc]
  exact ⟨r,inj _ _ (by rw [Category.assoc,hr,Category.comp_id,Category.id_comp]),hr⟩

lemma inclusion_maps_iso (hi : LocalImage S i) (x y : Vertex D) :
    IsIso (onMaps i x y) := by
  have := inclusion_mono hi
  exact maps_iso (fun v => lift_family hi v) x y

lemma full_hom [C.Quasicategory] [D.Quasicategory] (hi : LocalImage S i)
    (x y : Vertex D) :
    Function.Bijective (fun f : mk x ⟶ mk y => (mapHomotopyCategory i).map f) := by
  have := inclusion_maps_iso hi x y
  have := mappingKan x y
  have := mappingKan (i.app _ x) (i.app _ y)
  have k := (MotKan.anodyneIso (onMaps i x y) (anodyneExtensions.of_isIso _)).1
  constructor
  · intro f g
    obtain ⟨a,rfl⟩ := toHom_surj f
    obtain ⟨b,rfl⟩ := toHom_surj g
    intro h
    exact congrArg toHom (k.1 (toHom_inj ((toHom_map i a).trans (h.trans (toHom_map i b).symm))))
  · intro f
    obtain ⟨b,rfl⟩ := toHom_surj (x := i.app _ x) (y := i.app _ y) f
    obtain ⟨a,rfl⟩ := k.2 b
    exact ⟨toHom a,(toHom_map i a).symm⟩

lemma reflects [C.Quasicategory] [D.Quasicategory] (hi : LocalImage S i) (a : Relations.Arrow D)
    (h : Good (i.app _ a)) : Good a := by
  let e := Edge.mk' a
  let F := mapHomotopyCategory i
  have iso : IsIso (F.map (homMk e)) := (good_iff (e.map i)).mp h
  obtain ⟨b,hb⟩ := (full_hom hi (D.δ 0 a) (D.δ 1 a)).2 (inv (F.map (homMk e)))
  change F.map b = _ at hb
  refine ⟨b,(full_hom hi _ _).1 ?_,(full_hom hi _ _).1 ?_⟩
  · change F.map (homMk e ≫ b) = F.map (𝟙 _)
    rw [F.map_comp,hb,IsIso.hom_inv_id,F.map_id]
  · change F.map (b ≫ homMk e) = F.map (𝟙 _)
    rw [F.map_comp,hb,IsIso.inv_hom_id,F.map_id]

lemma unit_local [C.Quasicategory] (H : C ⟶ Arr C) (s : H ≫ src C = 𝟙 C)
    (t : H ≫ tgt C = R) (localR : ∀ x, Local S (R.app _ x))
    (unit : ∀ x z, Local S z → Orthogonal (component H x) z)
    (x : Vertex C) (hx : Local S x) : Good (component H x) := by
  rw [← unitEdge_eq H s t]
  apply good_of_tests
  · apply tests_of_orthogonal
    rw [unitEdge_eq]
    exact unit x x hx
  · apply tests_of_orthogonal
    rw [unitEdge_eq]
    exact unit x _ (localR x)

lemma unit_inversion [C.Quasicategory] [D.Quasicategory] (L : C ⟶ D)
    (hi : LocalImage S i) (hu : UnitProperty S L i)
    (a : Relations.Arrow C) (ha : ∀ z, Local S z → Orthogonal a z) :
    Good (L.app _ a) := by
  obtain ⟨H,s,t,h⟩ := hu
  apply reflects hi
  exact inverted_by_unit S H s t (fun x => hi.1 (L.app _ x)) h (Edge.mk' a) ha

lemma inverts_of_unit [C.Quasicategory] [D.Quasicategory] (L : C ⟶ D)
    (hi : LocalImage S i) (hu : UnitProperty S L i) : Inverts S L :=
  fun a ha => unit_inversion L hi hu a (fun _ hz => hz a ha)

/-- Restrict the unit to the local objects. Every component there is an equivalence. -/
lemma unit_on_image [C.Quasicategory] [D.Quasicategory] (L : C ⟶ D)
    (hi : LocalImage S i) (hu : UnitProperty S L i) :
    ∃ K : D ⟶ Arr D, K ≫ src D = 𝟙 D ∧ K ≫ tgt D = i ≫ L ∧
      ∀ x, Good (component K x) := by
  obtain ⟨H,s,t,h⟩ := hu
  obtain ⟨K,q,u,v⟩ := lift_family hi (i ≫ H) (𝟙 D) (i ≫ L)
    (by rw [Category.assoc,s,Category.comp_id,Category.id_comp])
    (by rw [Category.assoc,t,Category.assoc])
  refine ⟨K,u,v,fun x => reflects hi _ ?_⟩
  rw [← raw_post,q]
  exact unit_local H s t (fun y => hi.1 (L.app _ y)) h _ (hi.1 x)

/-- Full faithfulness for *all* diagrams, without preservation assumptions. -/
theorem fully_faithful_of_unit [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    (L : C ⟶ D) (hi : LocalImage S i) (hu : UnitProperty S L i) (F G : D ⟶ E) :
    FullyFaithfulOn L F G := by
  obtain ⟨K,u,v,k⟩ := unit_on_image L hi hu
  obtain ⟨H,s,t,h⟩ := hu
  exact fully_faithful L i H s t
    (fun x => unit_inversion L hi ⟨H,s,t,h⟩ _ (h x)) K u v k F G

end Classes
namespace Reflection
open MotMappingExistence Transport Classes

variable {S : Set (Relations.Arrow C)} {i : D ⟶ C}

def UniversalArrow (i : D ⟶ C) (x : Vertex C) (d : Vertex D) (a : Vertex (Arr C)) : Prop :=
  (src C).app _ a = x ∧ (tgt C).app _ a = i.app _ d ∧
  ∀ z : Vertex D, Orthogonal (rawEdge a) (i.app _ z)

lemma comparison [C.Quasicategory] [D.Quasicategory] (hi : LocalImage S i)
    (x : Vertex C) (d : Vertex D) (a : Vertex (Arr C)) (ha : UniversalArrow i x d a)
    (z : Vertex D) :
    ∃ (e : mappingSpace d z ⟶ mappingSpace x (i.app _ z))
      (t : mappingSpace d z ⟶ Tri C), Mot.WeakEquivalence e ∧
      t ≫ edgeRestriction C 2 = SSet.const a ∧
      t ≫ edgeRestriction C 0 = forgetEndpoints _ _ ≫ act i ∧
      t ≫ edgeRestriction C 1 = e ≫ forgetEndpoints _ _ := by
  have h := ha.2.2 z
  have k := MotRelationsCells.Families.named_raw a
  unfold Orthogonal CellTests.Orthogonal at h
  rw [raw_src,raw_tgt,ha.1,ha.2.1,k] at h
  obtain ⟨p,⟨t,l,r,w⟩,hp⟩ := h
  have := mappingKan d z
  have := mappingKan (i.app _ d) (i.app _ z)
  have := mappingKan x (i.app _ z)
  have := inclusion_maps_iso hi d z
  refine ⟨onMaps i d z ≫ p,onMaps i d z ≫ t,(MotKan.weakIso _).mpr
    ((MotKan.anodyneIso _ (anodyneExtensions.of_isIso _)).comp ((MotKan.weakIso p).mp hp)),
    by rw [Category.assoc,l,comp_const],by rw [Category.assoc,r,onMaps_forget],?_⟩
  rw [Category.assoc,w,Category.assoc]

lemma initial [C.Quasicategory] [D.Quasicategory] (hi : LocalImage S i)
    (x : Vertex C) (a : Vertex (paths (SSet.const x) i))
    (ha : UniversalArrow i x (foot a) (bar a)) :
    ∀ b, Contractible (mappingSpace a b) := by
  apply initialOfComparison x i a
  intro z
  unfold inc fiberAt
  rw [constVertex]
  exact comparison hi x _ _ ha z

lemma local_lift (hi : LocalImage S i) {y : Vertex C} (hy : Local S y) :
    ∃ d : Vertex D, i.app _ d = y := by
  obtain ⟨p,hp,_⟩ := hi.2 (𝟙_ SSet) (SSet.const y) (fun t => by simpa using hy)
  refine ⟨p.app _ PUnit.unit,?_⟩
  change (p ≫ i).app (Opposite.op ⦋0⦌) PUnit.unit = y
  rw [hp]
  simp

end Reflection

namespace Param
open SSet.HomotopyCategory CartesianMonoidalCategory MotMappingCopowers
open MappingUniversal.Square
variable {T J : SSet.{u}} {x y z : Vertex C}

open MotRelationsCells.Param (obj Hom cls cls_surj compose_cls cls_of_rel rel_of_cls weak_iff
  leg_src leg_tgt)
variable {w z' : Vertex D}

/-- Read a homotopy category morphism from a parametrized family. -/
def read (a : T ⟶ Arr C) (s : a ≫ src C = SSet.const x) (t : a ≫ tgt C = SSet.const y) :
    Hom T x y := cls (restrictTo a s t)

lemma read_eq {a b : T ⟶ Arr C} {s : a ≫ src C = SSet.const x} {t : a ≫ tgt C = SSet.const y}
    {p : b ≫ src C = SSet.const x} {q : b ≫ tgt C = SSet.const y} (h : a = b) :
    read a s t = read b p q := by subst b; rfl

lemma read_triangle (v : T ⟶ Tri C) {a b d : T ⟶ Arr C}
    {s : a ≫ src C = SSet.const x} {t : a ≫ tgt C = SSet.const y}
    {p : b ≫ src C = SSet.const y} {q : b ≫ tgt C = SSet.const z}
    {u : d ≫ src C = SSet.const x} {w : d ≫ tgt C = SSet.const z}
    (l : v ≫ edgeRestriction C 2 = a) (r : v ≫ edgeRestriction C 0 = b)
    (m : v ≫ edgeRestriction C 1 = d) :
    read a s t ≫ read b p q = read d u w :=
  compose_cls _ _ _ v l r m

lemma read_square (v : T ⟶ Arr (Arr C)) {w : Vertex C} {a b c d : T ⟶ Arr C}
    {s : a ≫ src C = SSet.const x} {t : a ≫ tgt C = SSet.const y}
    {p : b ≫ src C = SSet.const y} {q : b ≫ tgt C = SSet.const z}
    {i : c ≫ src C = SSet.const x} {j : c ≫ tgt C = SSet.const w}
    {u : d ≫ src C = SSet.const w} {k : d ≫ tgt C = SSet.const z}
    (ha : v ≫ src _ = a) (hb : v ≫ act (tgt C) = b)
    (hc : v ≫ act (src C) = c) (hd : v ≫ tgt _ = d) :
    read a s t ≫ read b p q = read c i j ≫ read d u k := by
  let e := restrictTo (tri v 0 ≫ edgeRestriction C 1)
    (by rw [(faceEnds _).1,bottom,ha,s] : _ = SSet.const x)
    (by rw [(faceEnds _).2.1,right,hb,q] : _ = SSet.const z)
  exact (compose_cls (restrictTo a s t) (restrictTo b p q) e (tri v 0)
    ((bottom v).trans ha) ((right v).trans hb) rfl).trans
    (compose_cls (restrictTo c i j) (restrictTo d u k) e (tri v 1)
      ((left v).trans hc) ((top v).trans hd) (seam v).symm).symm

variable [C.Quasicategory]

def rep (f : Hom T x y) : T ⟶ mappingSpace x y := Function.surjInv cls_surj f

lemma cls_rep (f : Hom T x y) : cls (rep f) = f := Function.surjInv_eq cls_surj _

def push (F : C ⟶ D) (s : F.app _ x = w) (t : F.app _ y = z') (f : Hom T x y) :
    Hom T w z' :=
  read ((rep f ≫ forgetEndpoints _ _) ≫ act F)
    (by rw [src,ev,(MappingUniversal.mem _).1,const_comp,s])
    (by rw [tgt,ev,(MappingUniversal.mem _).2,const_comp,t])

lemma push_cls (F : C ⟶ D) (s : F.app _ x = w) (t : F.app _ y = z')
    (a : T ⟶ mappingSpace x y) {b : T ⟶ mappingSpace w z'}
    (k : b ≫ forgetEndpoints _ _ = (a ≫ forgetEndpoints _ _) ≫ act F) :
    push F s t (cls a) = cls b := by
  subst w z'
  have ha : Rel (rep (cls a)) a := rel_of_cls (cls_rep _)
  have hb : b = a ≫ onMaps F x y := by
    apply mapExt
    rw [k,Category.assoc,Category.assoc,onMaps_forget]
  rw [hb]
  exact cls_of_rel (MotMappingCopowers.post ha (onMaps F x y))

lemma push_read (F : C ⟶ D) (s : F.app _ x = w) (t : F.app _ y = z')
    {a : T ⟶ Arr C} {b : T ⟶ Arr D}
    {l : a ≫ src C = SSet.const x} {r : a ≫ tgt C = SSet.const y}
    {p : b ≫ src D = SSet.const w} {q : b ≫ tgt D = SSet.const z'}
    (k : b = a ≫ act F) : push F s t (read a l r) = read b p q :=
  push_cls F s t (restrictTo a l r) (b := restrictTo b p q) k

lemma push_comp [D.Quasicategory] (F : C ⟶ D) (G : D ⟶ E) (R : C ⟶ E)
    {v w' : Vertex E} (s : F.app _ x = w) (t : F.app _ y = z')
    (l : G.app _ w = v) (r : G.app _ z' = w') (p : R.app _ x = v) (q : R.app _ y = w')
    (h : F ≫ G = R) (f : Hom T x y) :
    push G l r (push F s t f) = push R p q f := by
  conv_lhs => arg 4; unfold push
  conv_rhs => unfold push
  apply push_read
  simp only [Category.assoc,act,← CategoryTheory.Functor.map_comp,h]


lemma push_mul (F : C ⟶ D) {z'' : Vertex D}
    (s : F.app _ x = w) (t : F.app _ y = z') (u : F.app _ z = z'')
    (a : Hom T x y) (b : Hom T y z) :
    push F s u (a ≫ b) = push F s t a ≫ push F t u b := by
  obtain ⟨p,rfl⟩ := cls_surj a
  obtain ⟨q,rfl⟩ := cls_surj b
  obtain ⟨v,l,r⟩ := Comparison.compose (p ≫ forgetEndpoints _ _) (q ≫ forgetEndpoints _ _)
    ((MappingUniversal.mem p).2.trans (MappingUniversal.mem q).1.symm)
  let m := restrictTo (v ≫ edgeRestriction C 1)
    (by rw [(faceEnds _).1,l,(MappingUniversal.mem p).1] : _ = SSet.const x)
    (by rw [(faceEnds _).2.1,r,(MappingUniversal.mem q).2] : _ = SSet.const z)
  subst w z' z''
  have h {x y : Vertex C} (a : T ⟶ mappingSpace x y) :
      push F rfl rfl (cls a) = cls (a ≫ onMaps F x y) :=
    push_cls F rfl rfl _ (by rw [Category.assoc,onMaps_forget,Category.assoc])
  rw [compose_cls p q m v l r rfl,h,h,h]
  symm
  apply compose_cls _ _ _ (v ≫ (ihom Δ[2]).map F)
  all_goals
    rw [Category.assoc,edgeRestriction,← pre_comm_ihom_map,← Category.assoc,
      Category.assoc _ (onMaps ..),onMaps_forget]
  · unfold edgeRestriction at l; rw [l,Category.assoc]
  · unfold edgeRestriction at r; rw [r,Category.assoc]
  · rw [← Category.assoc m]; rfl

variable (T) (f : J ⟶ C) (c : Vertex (cocones f))

def legClass : Hom T (Named f) (obj J (apex f c)) :=
  read _ (leg_src T f c) (leg_tgt T f c)

def comparison (z : Vertex C) (a : Hom T (apex f c) z) :
    Hom T (Named f) (obj J z) := legClass T f c ≫ push (diagonal J C) rfl rfl a

open MotMappingExistence

lemma compare_iff (z : Vertex C)
    (e : mappingSpace (apex f c) z ⟶ mappingSpace (Named f) (obj J z))
    (h : mappingSpace (apex f c) z ⟶ Tri (Mapping J C))
    (l : h ≫ edgeRestriction _ 2 = SSet.const c.val.2)
    (r : h ≫ edgeRestriction _ 0 = forgetEndpoints _ _ ≫ act (diagonal J C))
    (d : h ≫ edgeRestriction _ 1 = e ≫ forgetEndpoints _ _) :
    Mot.WeakEquivalence e ↔ ∀ T, Function.Bijective (comparison T f c z) := by
  apply weak_iff
  intro U a
  unfold comparison legClass
  rw [push_cls (diagonal J C) rfl rfl a (b := a ≫ onMaps _ _ _)
    (by rw [Category.assoc,onMaps_forget,Category.assoc])]
  symm
  apply compose_cls _ _ _ (a ≫ h)
  · rw [Category.assoc,l,comp_const]; rfl
  · rw [Category.assoc,r,Category.assoc,onMaps_forget]
  · rw [Category.assoc,d,Category.assoc]

theorem colimit_iff : IsColimit f c ↔ ∀ z T, Function.Bijective (comparison T f c z) := by
  rw [isColimit_iff]
  constructor
  · intro h z
    obtain ⟨e,v,w,l,r,d⟩ := h z
    exact (compare_iff f c z e v l r d).mp w
  intro h z
  let b := forgetEndpoints (apex f c) z ≫ act (diagonal J C)
  have k := MappingUniversal.mem (𝟙 (mappingSpace (apex f c) z))
  rw [Category.id_comp] at k
  obtain ⟨v,l,r⟩ := Comparison.compose (SSet.const c.val.2) b
    (by unfold b; rw [leg_tgt,src,ev,k.1,const_comp])
  let e := restrictTo (v ≫ edgeRestriction _ 1)
    (by rw [(faceEnds _).1,l,leg_src] : _ = SSet.const (Named f))
    (by unfold b at r; rw [(faceEnds _).2.1,r,tgt,ev,k.2,const_comp] :
      _ = SSet.const (obj J z))
  exact ⟨e,v,(compare_iff f c z e v l r rfl).mpr (h z),l,r,rfl⟩

variable {T f c}
open MotMappingPointwise.Border (swap swapInj swapEnd swapRight swapSurj)
open Classes (FullFamilies)

omit [C.Quasicategory] in
lemma full_diagrams {i : D ⟶ C} (h : FullFamilies i) : FullFamilies ((ihom J).map i) := by
  intro A v p q s t
  obtain ⟨w,e,l,r⟩ := h (swap v) (uncurry p) (uncurry q)
    (by rw [src,swapEnd,s,uncurry_natural_right])
    (by rw [tgt,swapEnd,t,uncurry_natural_right])
  obtain ⟨u,rfl⟩ := swapSurj w
  exact ⟨u,swapInj (by rw [swapRight,e]),uncurry_injective ((swapEnd u 0).symm.trans l),
    uncurry_injective ((swapEnd u 1).symm.trans r)⟩

omit [C.Quasicategory] in
lemma mono_diagrams {i : D ⟶ C} [Mono i] : Mono ((ihom J).map i) := by
  constructor
  intro T a b h
  apply uncurry_injective
  apply (cancel_mono i).mp
  rw [← uncurry_natural_right,← uncurry_natural_right,h]

lemma push_bij [D.Quasicategory] {i : C ⟶ D} [Mono i] (h : FullFamilies i)
    (s : i.app _ x = w) (t : i.app _ y = z') :
    Function.Bijective (push (T := T) i s t) := by
  subst w z'
  have := Classes.maps_iso h x y
  have := mappingKan x y
  have := mappingKan (i.app _ x) (i.app _ y)
  apply (weak_iff (onMaps i x y) (fun _ => push i rfl rfl)
    (fun _ a => (push_cls _ _ _ a (by rw [Category.assoc,onMaps_forget,
      Category.assoc])).symm)).mp
  exact (MotKan.weakIso _).mpr (MotKan.anodyneIso _ (anodyneExtensions.of_isIso _))

omit [C.Quasicategory] in
lemma named_map (i : C ⟶ D) (f : J ⟶ C) :
    ((ihom J).map i).app _ (Named f) = Named (f ≫ i) := by
  have h : name f ≫ (ihom J).map i = name (f ≫ i) := by
    rw [name,name,← curry_natural_right,Category.assoc]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (Opposite.op ⦋0⦌)) PUnit.unit

omit [C.Quasicategory] in
lemma obj_map (i : C ⟶ D) (J : SSet.{u}) {x : Vertex C} {y : Vertex D} (h : i.app _ x = y) :
    ((ihom J).map i).app _ (obj J x) = obj J y := by
  rw [obj,obj,diagonalNamed,diagonalNamed,named_map,const_comp,h]

lemma push_diag [D.Quasicategory] (i : C ⟶ D) (J : SSet.{u})
    (s : i.app _ x = w) (t : i.app _ y = z') (a : Hom T x y) :
    push ((ihom J).map i) (obj_map i J s) (obj_map i J t) (push (diagonal J C) rfl rfl a) =
    push (diagonal J D) rfl rfl (push i s t a) := by
  subst w z'
  rw [push_comp _ _ (i ≫ diagonal J D) _ _ _ _ rfl rfl (MotMappingPointwise.diagNat J i).symm,
    push_comp _ _ (i ≫ diagonal J D) _ _ _ _ rfl rfl rfl]

lemma push_leg (i : C ⟶ D) {b : Vertex (cocones (f ≫ i))} (h : Diagram.imageCocone i f c b) :
    push ((ihom J).map i) (named_map i f) (obj_map i J h.1.symm) (legClass T f c) =
      legClass T _ b := by
  unfold legClass
  apply push_read
  rw [const_comp,h.2]

lemma push_comparison [D.Quasicategory] (i : C ⟶ D)
    {b : Vertex (cocones (f ≫ i))} (h : Diagram.imageCocone i f c b)
    (z : Vertex C) (a : Hom T (apex f c) z) :
    push ((ihom J).map i) (named_map i f) (obj_map i J (x := z) rfl) (comparison T f c z a) =
      comparison T (f ≫ i) b (i.app _ z)
        (push i (show i.app _ (apex f c) = apex (f ≫ i) b from h.1.symm) rfl a) := by
  have e : i.app _ (apex f c) = apex (f ≫ i) b := h.1.symm
  exact (push_mul _ (named_map i f) (obj_map i J e) (obj_map i J (x := z) rfl)
    (legClass T f c) (push (diagonal J C) rfl rfl a)).trans
    (congrArg₂ (fun u v => u ≫ v) (push_leg (T := T) i h) (push_diag i J e rfl a))

lemma bij_square {W X Y Z : Type u} (a : W → X) (b : Y → Z) (c : W → Y) (d : X → Z)
    (eq : ∀ x, d (a x) = b (c x)) (hc : Function.Bijective c) (hd : Function.Bijective d) :
    Function.Bijective a ↔ Function.Bijective b := by
  have e : d ∘ a = b ∘ c := funext eq
  rw [← Function.Bijective.of_comp_iff' hd a,e,Function.Bijective.of_comp_iff b hc]

lemma reflect_colimit [D.Quasicategory] (i : C ⟶ D) [Mono i] (hi : FullFamilies i)
    {b : Vertex (cocones (f ≫ i))} (h : Diagram.imageCocone i f c b)
    (hb : IsColimit _ b) : IsColimit f c := by
  rw [colimit_iff] at hb ⊢
  intro z U
  have := mono_diagrams (J := J) (i := i)
  exact (bij_square _ _ _ _ (push_comparison (T := U) i h z) (push_bij hi _ _)
    (push_bij (full_diagrams hi) _ _)).mpr (hb _ U)

end Param
namespace Param
open SSet.HomotopyCategory Transport
open MotRelationsCells.Param (obj Hom cls leg_src leg_tgt)
variable {T J : SSet.{u}} {x y z : Vertex C}

structure UnitData (C : SSet.{u}) where
  R : C ⟶ C
  H : C ⟶ Arr C
  s : H ≫ src C = 𝟙 C
  t : H ≫ tgt C = R

namespace UnitData

variable (u : UnitData C)

abbrev atObj (x : Vertex C) := u.R.app _ x

def η (T : SSet.{u}) (h : u.atObj x = y) : Hom T x y :=
  read (SSet.const x ≫ u.H) (by rw [Category.assoc,u.s,Category.comp_id])
    (by rw [Category.assoc,u.t,const_comp]; exact congrArg SSet.const h)

lemma iso [C.Quasicategory] (h : u.atObj x = y) (k : Good (component u.H x)) :
    IsIso (u.η T h) := by
  apply (good_iff _).mp
  change Good ((Pointwise.flip T C 1).symm (SSet.const x ≫ u.H))
  rw [const_comp]
  exact equiv_of_good _ k _

lemma post_iso [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D) (h : u.atObj x = y)
    {w z : Vertex D} (l : F.app _ x = w) (r : F.app _ y = z)
    (k : Good (F.app _ (component u.H x))) : IsIso (push F l r (u.η T h)) := by
  let a := SSet.const (X := T) x ≫ u.H
  have s : a ≫ src C = SSet.const x := by unfold a; rw [Category.assoc,u.s,Category.comp_id]
  have t : a ≫ tgt C = SSet.const y := by unfold a; rw [Category.assoc,u.t,const_comp]; exact congrArg SSet.const h
  have p : (a ≫ act F) ≫ src D = SSet.const w := by rw [src,ev,s,const_comp,l]
  have q : (a ≫ act F) ≫ tgt D = SSet.const z := by rw [tgt,ev,t,const_comp,r]
  change IsIso (push F l r (read a s t))
  rw [push_read F l r (p := p) (q := q) rfl]
  apply (good_iff _).mp
  change Good ((Pointwise.flip T D 1).symm (a ≫ act F))
  unfold a
  rw [Category.assoc,const_comp]
  apply equiv_of_good
  change Good (component (u.H ≫ act F) x)
  rw [raw_post]
  exact k

variable [C.Quasicategory]

lemma natural {x' y' : Vertex C} (l : u.atObj x = x') (r : u.atObj y = y')
    (a : Hom T x y) :
    a ≫ u.η T r = u.η T l ≫ push u.R l r a := by
  let d := rep a ≫ forgetEndpoints _ _
  have e : read d (MappingUniversal.mem (rep a)).1 (MappingUniversal.mem (rep a)).2 = a := by
    apply Eq.trans _ (cls_rep a)
    apply congrArg cls
    exact mapExt rfl
  conv_lhs => rw [← e]
  unfold η push
  symm
  apply read_square (d ≫ act u.H)
  · rw [src,ev]; unfold d; rw [(MappingUniversal.mem _).1]
  · rw [Category.assoc,← show act (u.H ≫ tgt C) = act u.H ≫ act (tgt C) from
      (ihom Δ[1]).map_comp _ _,u.t]
  · rw [Category.assoc,← show act (u.H ≫ src C) = act u.H ≫ act (src C) from
      (ihom Δ[1]).map_comp _ _,u.s,act,(ihom Δ[1]).map_id,Category.comp_id]
  · rw [tgt,ev]; unfold d; rw [(MappingUniversal.mem _).2]

lemma pre_bij (h : u.atObj x = y) (hx : Good (u.R.app _ (component u.H x)))
    (hz : Good (component u.H z)) :
    Function.Bijective (fun a : Hom T y z => u.η T h ≫ a) := by
  have := u.iso (T := T) (x := z) rfl hz
  constructor
  · intro a b e
    have k := congrArg (push u.R rfl rfl) e
    change push u.R rfl rfl (u.η T h ≫ a) = push u.R rfl rfl (u.η T h ≫ b) at k
    rw [push_mul _ _ rfl, push_mul _ _ rfl] at k
    have := u.post_iso (T := T) u.R h rfl rfl hx
    have p := (cancel_epi (push u.R rfl rfl (u.η T h))).mp k
    apply (cancel_mono (u.η T (x := z) rfl)).mp
    rw [u.natural rfl rfl a,u.natural rfl rfl b,p]
  · intro a
    refine ⟨push u.R h rfl a ≫ inv (u.η T (x := z) rfl),?_⟩
    exact (Category.assoc _ _ _).symm.trans
      (by rw [← u.natural h rfl a,Category.assoc,IsIso.hom_inv_id,Category.comp_id])

omit [C.Quasicategory] in section
open MotMappingPointwise.Border (swap swapInj swapEnd swapLeft swapSurj swapRight frozenEq)
open CartesianMonoidalCategory

def diagram (J : SSet.{u}) : UnitData (Mapping J C) where
  R := (ihom J).map u.R
  H := (swapSurj (uncurry (𝟙 (Mapping J C)) ≫ u.H)).choose
  s := by
    apply uncurry_injective
    rw [src,← swapEnd,(swapSurj _).choose_spec,Category.assoc,u.s,Category.comp_id]
  t := by
    apply uncurry_injective
    rw [tgt,← swapEnd,(swapSurj _).choose_spec,Category.assoc,u.t,
      uncurry_id_eq_ev,uncurry_ihom_map]

lemma swap_diagram (J : SSet.{u}) :
    MotMappingPointwise.Border.swap (u.diagram J).H =
      uncurry (𝟙 (Mapping J C)) ≫ u.H := (swapSurj _).choose_spec

lemma whisker_diagram (J : SSet.{u}) :
    diagonal J C ≫ (u.diagram J).H = u.H ≫ act (diagonal J C) := by
  apply swapInj
  rw [swapLeft,swap_diagram,← Category.assoc,← uncurry_natural_left,Category.comp_id,
    diagonal,uncurry_curry]
  apply uncurry_injective
  rw [uncurry_natural_left,MotMappingPointwise.Border.swap,uncurry_curry,
    act,uncurry_natural_right,uncurry_natural_left,uncurry_curry]
  rfl

lemma diagram_eval (j : Vertex J) :
    (u.diagram J).H ≫ act (MappingCore.evaluate C j) = MappingCore.evaluate C j ≫ u.H := by
  have h := u.swap_diagram J
  unfold MotMappingPointwise.Border.swap at h
  have k := congrArg uncurry h
  rw [uncurry_curry,uncurry_natural_left] at k
  apply uncurry_injective
  rw [act,uncurry_natural_right,uncurry_natural_left]
  let X := Mapping J C
  let m : Δ[1] ⊗ X ⟶ Δ[1] ⊗ (J ⊗ X) :=
    Δ[1] ◁ ((λ_ X).inv ≫ (SSet.const j ▷ X))
  exact congrArg (m ≫ ·) k

lemma diagram_point (j : Vertex J) (a : Vertex (Mapping J C)) :
    (MappingCore.evaluate C j).app _ (component (u.diagram J).H a) =
      component u.H ((MappingCore.evaluate C j).app _ a) := by
  rw [← raw_post,diagram_eval]
  rfl

end
lemma diag_η (J T : SSet.{u}) (p : u.atObj x = y) :
    push (diagonal J C) rfl rfl (u.η T p) =
      (u.diagram J).η T (obj_map u.R J p) := by
  unfold η
  apply push_read
  rw [← const_comp (X := T) x (diagonal J C),Category.assoc,whisker_diagram,Category.assoc]

omit [C.Quasicategory] in
lemma good_diag (J : SSet.{u}) (z : Vertex C) (h : Good (component u.H z)) :
    Good (component (u.diagram J).H (obj J z)) := by
  change Good (component (diagonal J C ≫ (u.diagram J).H) z)
  rw [whisker_diagram,raw_post]
  exact good_map _ h

lemma good_post (J : SSet.{u}) (h : ∀ x, Good (u.R.app _ (component u.H x)))
    (a : Vertex (Mapping J C)) :
    Good ((u.diagram J).R.app _ (component (u.diagram J).H a)) := by
  apply Pointwise.detect
  intro j
  have e : (ihom J).map u.R ≫ MappingCore.evaluate C j = MappingCore.evaluate C j ≫ u.R := by
    have l := uncurry_natural_left ((ihom J).map u.R) (𝟙 (Mapping J C))
    have r := uncurry_natural_right (𝟙 (Mapping J C)) u.R
    rw [Category.comp_id] at l
    rw [Category.id_comp] at r
    let m : Mapping J C ⟶ J ⊗ Mapping J C :=
      (λ_ _).inv ≫ (SSet.const j ▷ _)
    exact congrArg (m ≫ ·) (l.symm.trans r)
  change Good (((ihom J).map u.R ≫ MappingCore.evaluate C j).app (Opposite.op ⦋1⦌)
    (component (u.diagram J).H a))
  rw [e]
  change Good (u.R.app _ ((MappingCore.evaluate C j).app _ (component (u.diagram J).H a)))
  rw [diagram_point]
  exact h _

variable {f : J ⟶ C} {c : Vertex (cocones f)} {b : Vertex (cocones (f ≫ u.R))}

lemma compare_unit (h : Diagram.imageCocone u.R f c b)
    (z : Vertex C) (a : Hom T (apex _ b) z) :
    (u.diagram J).η T (named_map u.R f) ≫ comparison T _ b z a =
      comparison T f c z (u.η T (show u.atObj (apex f c) = apex _ b from h.1.symm) ≫ a) := by
  have e : u.atObj (apex f c) = apex _ b := h.1.symm
  have k := (u.diagram J).natural (named_map u.R f) (obj_map u.R J e) (legClass T f c)
  have q : (u.diagram J).η T (named_map u.R f) ≫ legClass T _ b =
      legClass T f c ≫ (u.diagram J).η T (obj_map u.R J e) :=
    (congrArg ((u.diagram J).η T (named_map u.R f) ≫ ·)
      (push_leg (T := T) u.R h).symm).trans k.symm
  let g := push (diagonal J C) rfl rfl a
  have m : (u.diagram J).η T (obj_map u.R J e) ≫ g =
      push (diagonal J C) rfl rfl (u.η T e ≫ a) :=
    (congrArg (· ≫ g) (u.diag_η J T e).symm).trans
      (push_mul (diagonal J C) rfl rfl rfl (u.η T e) a).symm
  exact (Category.assoc _ _ g).symm.trans ((congrArg (· ≫ g) q).trans
    ((Category.assoc _ _ g).trans (congrArg (legClass T f c ≫ ·) m)))

lemma ambient_colimit (hr : ∀ x, Good (u.R.app _ (component u.H x)))
    (hc : IsColimit f c) (h : Diagram.imageCocone u.R f c b)
    (z : Vertex C) (hz : Good (component u.H z)) (T : SSet.{u}) :
    Function.Bijective (comparison T _ b z) := by
  have e : u.atObj (apex f c) = apex _ b := h.1.symm
  exact (bij_square (comparison T _ b z) (comparison T f c z)
    (fun a => u.η T e ≫ a) (fun a => (u.diagram J).η T (named_map u.R f) ≫ a)
    (u.compare_unit h z) (u.pre_bij _ (hr _) hz)
    ((u.diagram J).pre_bij _ (u.good_post J hr _) (u.good_diag J z hz))).mpr
      ((colimit_iff f c).mp hc z T)

end UnitData

open MotMappingPointwise (mapCocone imageCocone_iff)
variable {S : Set (Relations.Arrow C)} {i : D ⟶ C}

theorem preserves_of_unit [C.Quasicategory] [D.Quasicategory] (L : C ⟶ D)
    (hi : LocalImage S i) (hu : UnitProperty S L i) : Preserves.{u,v} L := by
  obtain ⟨H,s,t,h⟩ := hu
  let u : UnitData C := ⟨L ≫ i,H,s,t⟩
  have hr (x : Vertex C) : Good (u.R.app _ (component u.H x)) :=
    good_map i (Classes.unit_inversion L hi ⟨H,s,t,h⟩ _ (h x))
  have := Classes.inclusion_mono hi
  have full : Classes.FullFamilies i := fun v => Classes.lift_family hi v
  intro J _ f c hc
  let b := (mapCocone f L).app _ c
  let d := (mapCocone (f ≫ L) i).app _ b
  have hd : Diagram.imageCocone i (f ≫ L) b d := ⟨rfl,rfl⟩
  have hd' : Diagram.imageCocone u.R f c d := by
    refine ⟨rfl,?_⟩
    change _ = ((ihom Δ[1]).map ((ihom J).map (L ≫ i))).app _ c.val.2
    rw [(ihom J).map_comp,(ihom Δ[1]).map_comp]
    rfl
  refine ⟨b,⟨rfl,rfl⟩,(colimit_iff _ b).mpr ?_⟩
  intro z T
  have := mono_diagrams (J := J) (i := i)
  have hz : Good (component u.H (i.app _ z)) :=
    Classes.unit_local H s t (fun y => hi.1 (L.app _ y)) h _ (hi.1 z)
  exact (bij_square _ _ _ _ (push_comparison (T := T) i hd z)
    (push_bij full _ _) (push_bij (full_diagrams full) _ _)).mpr
      (u.ambient_colimit hr hc hd' _ hz T)

variable [C.Quasicategory] {f : J ⟶ C} {c : Vertex (cocones f)}
variable {g : J ⟶ C} {d : Vertex (cocones g)}

lemma bij_pre {A : Type u} [Category.{u} A] {x y : A} (a : x ⟶ y) [IsIso a] (z : A) :
    Function.Bijective (fun b : y ⟶ z => a ≫ b) :=
  ⟨fun _ _ h => (cancel_epi a).mp h,fun b => ⟨inv a ≫ b,by simp⟩⟩

lemma change_colimit
    (h : ∀ T : SSet.{u}, ∃ (a : Hom T (apex f c) (apex g d)) (b : Hom T (Named f) (Named g)),
      IsIso a ∧ IsIso b ∧ b ≫ legClass T g d = legClass T f c ≫ push (diagonal J C) rfl rfl a) :
    IsColimit g d ↔ IsColimit f c := by
  rw [colimit_iff,colimit_iff]
  refine forall_congr' fun z => forall_congr' fun T => ?_
  obtain ⟨a,b,ha,hb,e⟩ := h T
  apply bij_square _ _ _ _ _ (bij_pre a (HomotopyCategory.mk (obj T z)))
    (bij_pre b (HomotopyCategory.mk (obj T (obj J z))))
  intro r
  change b ≫ (legClass T g d ≫ push (diagonal J C) rfl rfl r) =
    legClass T f c ≫ push (diagonal J C) rfl rfl (a ≫ r)
  rw [← Category.assoc,e,Category.assoc,push_mul _ _ rfl]

omit [C.Quasicategory] in
lemma image_of_image (F : C ⟶ D) (G : D ⟶ E) {a : Vertex (cocones (f ≫ F))}
    {b : Vertex (cocones ((f ≫ F) ≫ G))} (h : Diagram.imageCocone F f c a)
    (k : Diagram.imageCocone G (f ≫ F) a b) :
    Diagram.imageCocone (F ≫ G) f c b := by
  refine ⟨?_,?_⟩
  · rw [k.1,h.1]; rfl
  · rw [k.2,h.2,(ihom J).map_comp,(ihom Δ[1]).map_comp]; rfl

lemma post_change [D.Quasicategory] (u : UnitData C) (F : C ⟶ D)
    (inv : ∀ x, Good (F.app _ (component u.H x)))
    {b : Vertex (cocones (f ≫ u.R))} (hb : Diagram.imageCocone u.R f c b)
    {p : Vertex (cocones (f ≫ F))} (hp : Diagram.imageCocone F f c p)
    {q : Vertex (cocones ((f ≫ u.R) ≫ F))} (hq : Diagram.imageCocone F (f ≫ u.R) b q) :
    IsColimit _ q ↔ IsColimit _ p := by
  apply change_colimit
  intro T
  have e : u.atObj (apex f c) = apex _ b := hb.1.symm
  have a : F.app _ (apex f c) = apex _ p := hp.1.symm
  have b' : F.app _ (apex _ b) = apex _ q := hq.1.symm
  let v := u.η T e
  let w := (u.diagram J).η T (named_map u.R f)
  have j : Good (((ihom J).map F).app _ (component (u.diagram J).H (Named f))) := by
    apply Pointwise.detect
    intro x
    have m : (ihom J).map F ≫ MappingCore.evaluate D x = MappingCore.evaluate C x ≫ F := by
      have l := uncurry_natural_left ((ihom J).map F) (𝟙 (Mapping J D))
      have r := uncurry_natural_right (𝟙 (Mapping J C)) F
      rw [Category.comp_id] at l
      rw [Category.id_comp] at r
      let n : Mapping J C ⟶ J ⊗ Mapping J C := (λ_ _).inv ≫ (SSet.const x ▷ _)
      exact congrArg (n ≫ ·) (l.symm.trans r)
    change Good (((ihom J).map F ≫ MappingCore.evaluate D x).app (Opposite.op ⦋1⦌)
      (component (u.diagram J).H (Named f)))
    rw [m]
    change Good (F.app _ ((MappingCore.evaluate C x).app _ (component (u.diagram J).H (Named f))))
    rw [u.diagram_point]
    exact inv _
  refine ⟨push F a b' v,push ((ihom J).map F) (named_map F f) (named_map F (f ≫ u.R)) w,
    u.post_iso _ _ _ _ (inv _),(u.diagram J).post_iso _ _ _ _ j,?_⟩
  have k := (u.diagram J).natural (named_map u.R f) (obj_map u.R J e) (legClass T f c)
  have eq : w ≫ legClass T _ b = legClass T f c ≫ push (diagonal J C) rfl rfl v :=
    (congrArg (w ≫ ·) (push_leg (T := T) u.R hb).symm).trans
      (k.symm.trans (congrArg (legClass T f c ≫ ·) (u.diag_η J T e).symm))
  have m := congrArg (push ((ihom J).map F) (named_map F f) (obj_map F J b')) eq
  rw [push_mul _ _ (named_map F (f ≫ u.R)),push_mul _ _ (obj_map F J a)] at m
  exact (congrArg (_ ≫ ·) (push_leg (T := T) F hq).symm).trans
    (m.trans (congrArg₂ (fun l r => l ≫ r) (push_leg (T := T) F hp) (push_diag F J a b' v)))

lemma before_equivalence (u : UnitData C) (k : ∀ x, Good (component u.H x))
    (f : J ⟶ C) (b : Vertex (cocones (f ≫ u.R))) (hb : IsColimit _ b) :
    ∃ a, IsColimit f a := by
  let v := (u.diagram J).H
  let a := SSet.const (X := MotRelationsCells.Classes.pt) (Named f) ≫ v
  have s : a ≫ src _ = SSet.const (Named f) := by
    unfold a v
    rw [Category.assoc,(u.diagram J).s,Category.comp_id]
  have t : a ≫ tgt _ = SSet.const (Named (f ≫ u.R)) := by
    unfold a v
    rw [Category.assoc,(u.diagram J).t,const_comp]
    exact congrArg SSet.const (named_map u.R f)
  obtain ⟨m,l,r⟩ := Comparison.compose a (SSet.const b.val.2) (t.trans (leg_src _ _ b).symm)
  let h := m ≫ edgeRestriction _ 1
  have hs : h ≫ src _ = SSet.const (Named f) := by unfold h; rw [(faceEnds _).1,l,s]
  have ht : h ≫ tgt _ = SSet.const (obj J (apex _ b)) := by
    unfold h; rw [(faceEnds _).2.1,r,leg_tgt]
  let c := pack (f := fixedDiagram f) (g := diagonal J C) (SSet.const (apex _ b)) h
    (by rw [hs,show fixedDiagram f = SSet.const (X := C) (Named f) from (constName C f).symm,
      comp_const]) (by rw [ht,const_comp])
  let d : Vertex (cocones f) := c.app _ PUnit.unit
  have de : apex f d = apex _ b := by
    change (SSet.const (X := MotRelationsCells.Classes.pt) (apex _ b)).app (Opposite.op ⦋0⦌) PUnit.unit = _
    simp
  have dl : SSet.const (X := MotRelationsCells.Classes.pt) d.val.2 = h := MotRelationsCells.Classes.decode_const h
  have g : Good (component v (Named f)) := by
    apply Pointwise.detect
    intro j
    unfold v
    rw [u.diagram_point]
    exact k _
  refine ⟨d,?_⟩
  have aux (d : Vertex (cocones f)) (de : apex f d = apex _ b)
      (dl : SSet.const (X := MotRelationsCells.Classes.pt) d.val.2 = h) :
      ∀ (z : Vertex C) (T : SSet.{u}), Function.Bijective (comparison T f d z) := by
    intro z T
    have := (u.diagram J).iso (T := T) (named_map u.R f) g
    let j := (u.diagram J).η T (named_map u.R f)
    have E : Function.Bijective
        (fun p : Hom T (apex _ b) z => (j ≫ legClass T _ b) ≫ push (diagonal J C) rfl rfl p) := by
      simpa only [Function.comp_def,comparison,Category.assoc] using
        (bij_pre j (mk (obj T (obj J z)))).comp ((colimit_iff _ _).mp hb z T)
    have step (x : Vertex C) (p : T ⟶ Arr (Mapping J C))
        (s₀ : p ≫ src _ = SSet.const (Named f)) (t₀ : p ≫ tgt _ = SSet.const (obj J x))
        (e : x = apex _ b) (w : p = CartesianMonoidalCategory.toUnit T ≫ h) :
        Function.Bijective (fun a : Hom T x z => read p s₀ t₀ ≫ push (diagonal J C) rfl rfl a) := by
      subst x
      have e' : j ≫ legClass T _ b = read p s₀ t₀ := by
        unfold j UnitData.η legClass
        apply read_triangle (CartesianMonoidalCategory.toUnit T ≫ m)
        · rw [Category.assoc,l]; unfold a; rw [← Category.assoc,comp_const]
        · rw [Category.assoc,r,comp_const]
        · rw [w,Category.assoc]
      rwa [e'] at E
    exact step _ _ (leg_src T f d) (leg_tgt T f d) de (by rw [← dl,comp_const])
  exact (colimit_iff _ _).mpr (aux _ de dl)

open MotMappingPointwise (goodBetween moveUniversal obtainArrow readAct)

lemma all_images [D.Quasicategory] (F : C ⟶ D) {b : Vertex (cocones f)}
    (hc : IsColimit f c) (hb : IsColimit f b)
    (h : IsColimit _ ((mapCocone f F).app _ c)) : IsColimit _ ((mapCocone f F).app _ b) := by
  have : (cocones f).Quasicategory := pathsQuasi _ _
  have : (cocones (f ≫ F)).Quasicategory := pathsQuasi _ _
  obtain ⟨d,_⟩ := obtainArrow (hc b)
  let a := d ≫ forgetEndpoints _ _
  have s := (MappingUniversal.mem d).1
  have t := (MappingUniversal.mem d).2
  have w := goodBetween 0 (x := c) (y := b) hc hb a s t
  apply moveUniversal 0 (a ≫ act (mapCocone f F)) _ _ _ h
  · rw [atI,ev,s,const_comp]
  · change (a ≫ act _) ≫ evalAt _ 1 1 = _
    rw [ev,t,const_comp]
  · rw [readAct]
    exact good_map _ w

omit [C.Quasicategory] in
lemma identity_image (f : J ⟶ C) (c : Vertex (cocones f)) :
    Diagram.imageCocone (𝟙 C) f c c := by
  refine ⟨rfl,?_⟩
  rw [(ihom J).map_id,(ihom Δ[1]).map_id]
  rfl

lemma change_by_equivalence (u : UnitData C) (k : ∀ x, Good (component u.H x))
    {b : Vertex (cocones (f ≫ u.R))} (hb : Diagram.imageCocone u.R f c b)
    (hc : IsColimit f c) : IsColimit _ b :=
  (post_change u (𝟙 _) k hb (identity_image _ _) (identity_image _ _)).mpr hc

variable [D.Quasicategory]

theorem local_colimits (L : C ⟶ D) (hi : LocalImage S i) (hu : UnitProperty S L i)
    (col : HasSmallColimits.{u,v} C) : HasSmallColimits.{u,v} D := by
  obtain ⟨K,l,r,hk⟩ := Classes.unit_on_image L hi hu
  let k : UnitData D := ⟨i ≫ L,K,l,r⟩
  intro J s f
  obtain ⟨c,hc⟩ := col J s (f ≫ i)
  obtain ⟨b,_,hb⟩ := preserves_of_unit L hi hu J s _ c hc
  exact before_equivalence k hk f b hb

theorem descends [E.Quasicategory] (L : C ⟶ D) (hi : LocalImage S i)
    (u : UnitData C) (e : u.R = L ≫ i)
    (hu : ∀ x z, Local S z → Orthogonal (component u.H x) z)
    (col : HasSmallColimits.{u,v} C) (F : C ⟶ E)
    (hf : Preserves.{u,v} F) (h : ∀ x, Good (F.app _ (component u.H x))) :
    Preserves.{u,v} (i ≫ F) := by
  obtain ⟨R,H,s,t⟩ := u
  change R = L ≫ i at e
  cases e.symm
  let u : UnitData C := ⟨L ≫ i,H,s,t⟩
  have hp : UnitProperty S L i := ⟨H,s,t,hu⟩
  obtain ⟨K,l,r,hk⟩ := Classes.unit_on_image L hi hp
  let k : UnitData D := ⟨i ≫ L,K,l,r⟩
  intro J sj f b hb
  obtain ⟨c,hc⟩ := col J sj (f ≫ i)
  obtain ⟨d,hd,hcd⟩ := preserves_of_unit L hi hp J sj _ c hc
  obtain ⟨p,ep,hp'⟩ := hf J sj _ c hc
  let G := i ≫ F
  let q := (mapCocone _ G).app _ d
  have hq : Diagram.imageCocone G _ d q := ⟨rfl,rfl⟩
  let a := (mapCocone _ i).app _ d
  have ha : Diagram.imageCocone i _ d a := ⟨rfl,rfl⟩
  have eq : Diagram.imageCocone F _ a q := by
    refine ⟨rfl,?_⟩
    change ((ihom Δ[1]).map ((ihom J).map (i ≫ F))).app _ d.val.2 = _
    rw [(ihom J).map_comp,(ihom Δ[1]).map_comp]
    rfl
  have hq' : IsColimit _ q := (post_change u F h (image_of_image L i hd ha) ep eq).mpr hp'
  let b' := (mapCocone _ k.R).app _ b
  have eb : Diagram.imageCocone k.R _ b b' := ⟨rfl,rfl⟩
  have hb' : IsColimit _ b' := change_by_equivalence k hk eb hb
  have eq' : IsColimit _ ((mapCocone _ G).app _ b') := all_images G hcd hb' hq'
  apply (imageCocone_iff _ _ _).mpr
  exact (post_change k G (fun x => good_map G (hk x)) eb
    (p := (mapCocone _ G).app _ b) ⟨rfl,rfl⟩ (q := (mapCocone _ G).app _ b') ⟨rfl,rfl⟩).mp eq'

/-- The remaining inversion test for the cellular construction. -/
def StableUnit (S : Set (Relations.Arrow C)) (H : C ⟶ Arr C) : Prop :=
  ∀ (Y : SSet.{u}) [Y.Quasicategory] (F : C ⟶ Y), Preserves.{u,v} F → Inverts S F →
    ∀ x, Good (F.app _ (component H x))

theorem universal_of_unit (L : C ⟶ D) (hi : LocalImage S i)
    (H : C ⟶ Arr C) (s : H ≫ src C = 𝟙 C) (t : H ≫ tgt C = L ≫ i)
    (h : ∀ x z, Local S z → Orthogonal (component H x) z)
    (col : HasSmallColimits.{u,v} C) (stable : StableUnit.{u,v} S H) :
    Universal.{u,v} S L := by
  have hu : UnitProperty S L i := ⟨H,s,t,h⟩
  refine universal_of_descent S L (preserves_of_unit L hi hu)
    (Classes.inverts_of_unit L hi hu) ?_ (fun _ _ F G _ _ => Classes.fully_faithful_of_unit L hi hu F G)
  intro Y _ F hf inv
  have k := stable Y F hf inv
  exact ⟨i ≫ F,descends L hi ⟨L ≫ i,H,s,t⟩ rfl h col F hf k,
    descent_iso H s _ t F k⟩

end Param
namespace Build
open Reflection Transport
variable {S : Set (Relations.Arrow C)} {i : D ⟶ C}
/-- Individual reflections, with no functoriality data. -/
def Choices (S : Set (Relations.Arrow C)) (P : Vertex C → Vertex C → Relations.Arrow C → Prop) : Prop :=
  ∀ x : Vertex C, ∃ (y : Vertex C) (a : Vertex (Arr C)), Local S y ∧
    (src C).app _ a = x ∧ (tgt C).app _ a = y ∧
    (∀ z, Local S z → Orthogonal (rawEdge a) z) ∧ P x y (rawEdge a)

variable {P : Vertex C → Vertex C → Relations.Arrow C → Prop}
open MotMappingPointwise (Frame)
open MotMappingPointwise.Border (sectionOfLocal)

lemma choose_frame (hi : LocalImage S i) (h : Choices S P) (x : Vertex C) :
    ∃ a : Vertex (Frame 0 i), Frame.proj.app _ a = x ∧
      UniversalArrow i (Frame.proj.app _ a) (Frame.tip.app _ a) (Frame.line.app _ a) ∧
      P x (i.app _ (Frame.tip.app _ a)) (rawEdge (Frame.line.app _ a)) := by
  obtain ⟨y,b,hy,s,t,u,p⟩ := h x
  obtain ⟨d,rfl⟩ := local_lift hi hy
  let a : Vertex (Frame 0 i) := ⟨((x,d),b),by
    change (x,i.app _ d) = ((src C).app _ b,(tgt C).app _ b)
    rw [s,t]⟩
  exact ⟨a,rfl,⟨s,t,fun z => u _ (hi.1 z)⟩,p⟩

/-- Assemble pointwise choices by lifting the identity through the projection
from the category of arrows ending in local objects. -/
theorem assemble [C.Quasicategory] [D.Quasicategory] (hi : LocalImage S i) (h : Choices S P) :
    ∃ (L : C ⟶ D) (H : C ⟶ Arr C), H ≫ src C = 𝟙 C ∧ H ≫ tgt C = L ≫ i ∧
      (∀ x z, Local S z → Orthogonal (component H x) z) ∧
      ∀ x, P x (i.app _ (L.app _ x)) (component H x) := by
  have : InnerFibration (Frame.proj (i := 0) (g := i)) := Frame.inner _ _
  choose v hv hu hp using choose_frame hi h
  have localV (x y : Vertex C) : MotMappingPointwise.Border.Local Frame.proj (v x) (v y) := by
    apply Frame.localOfUniversal
    exact initial hi _ (Frame.pin (v x)) (hu x)
  obtain ⟨p,s,t⟩ := sectionOfLocal Frame.proj (𝟙 C) v hv localV
  refine ⟨p ≫ Frame.tip,p ≫ Frame.line,(Frame.sides p).1.trans s,(Frame.sides p).2,?_,?_⟩
  case refine_2 =>
    intro x
    change P x (i.app _ (Frame.tip.app _ (p.app _ x))) (rawEdge (Frame.line.app _ (p.app _ x)))
    rw [t]
    exact hp x
  intro x z hz
  obtain ⟨d,rfl⟩ := local_lift hi hz
  change Orthogonal (rawEdge (Frame.line.app _ (p.app _ x))) _
  rw [t]
  exact (hu x).2.2 d

def Stable (S : Set (Relations.Arrow C)) (a : Relations.Arrow C) : Prop :=
  ∀ (Y : SSet.{u}) [Y.Quasicategory] (F : C ⟶ Y), Preserves.{u,v} F → Inverts S F →
    Good (F.app _ a)

lemma id_orthogonal [C.Quasicategory] (x z : Vertex C) : Orthogonal (C.σ 0 x) z :=
  (MotRelationsCells.Transport.good_iff_orthogonal _).mp (goodConstant C x) z

lemma normalized [C.Quasicategory] (h : Choices S (fun _ _ => Stable.{u,v} S)) :
    Choices S (fun x y a => Stable.{u,v} S a ∧ (Local S x → y = x)) := by
  intro x
  by_cases hx : Local S x
  · let a := (diagonal Δ[1] C).app _ x
    have e : rawEdge a = C.σ 0 x := by
      change MotRelationsCells.Classes.readSimplex (SSet.const a) = _
      have k : SSet.const (X := MotRelationsCells.Classes.pt) a = MotRelationsCells.Classes.ident x := by
        unfold a
        rw [← const_comp,diagonal,← curry_natural_left]
        rfl
      rw [k,MotRelationsCells.Classes.readIdent]
    refine ⟨x,a,hx,?_,?_,?_,?_,fun _ => rfl⟩
    · rw [← raw_src,e,show C.δ 1 (C.σ 0 x) = x from (Edge.id x).src_eq]
    · rw [← raw_tgt,e,show C.δ 0 (C.σ 0 x) = x from (Edge.id x).tgt_eq]
    · rw [e]; exact fun z _ => id_orthogonal _ _
    · rw [e]; exact fun _ _ F _ _ => good_map F (goodConstant C x)
  obtain ⟨y,a,l,r,t,u,p⟩ := h x
  exact ⟨y,a,l,r,t,u,p,fun e => (hx e).elim⟩

lemma lift_cocone {J : SSet.{u}} (hi : LocalImage S i) (f : J ⟶ D)
    (c : Vertex (cocones (f ≫ i))) (y : Vertex D) (hy : i.app _ y = apex _ c) :
    ∃ b, Diagram.imageCocone i f b c := by
  have full : Classes.FullFamilies i := fun v => Classes.lift_family hi v
  obtain ⟨w,e,l,r⟩ := Param.full_diagrams (J := J) full (SSet.const (X := MotRelationsCells.Classes.pt) c.val.2)
    (SSet.const (Named f)) (SSet.const (MotRelationsCells.Param.obj J y))
    (by rw [MotRelationsCells.Param.leg_src,const_comp,Param.named_map])
    (by rw [MotRelationsCells.Param.leg_tgt,const_comp,Param.obj_map i J hy])
  let v := pack (f := fixedDiagram f) (g := diagonal J D) (SSet.const y) w
    (by rw [l,show fixedDiagram f = SSet.const (X := D) (Named f) from (constName D f).symm,
      comp_const]) (by rw [r,const_comp])
  let b : Vertex (cocones f) := v.app _ PUnit.unit
  refine ⟨b,by
    constructor
    · change apex _ c = i.app _ ((SSet.const (X := MotRelationsCells.Classes.pt) y).app (Opposite.op ⦋0⦌) PUnit.unit)
      simpa using hy.symm
    · change c.val.2 = (w ≫ act ((ihom J).map i)).app (Opposite.op ⦋0⦌) PUnit.unit
      rw [e]
      simp⟩

lemma filtered_inclusion [C.Quasicategory] [D.Quasicategory] (hi : LocalImage S i)
    (κ : Cardinal.{v}) (col : HasSmallColimits.{u,v} C)
    (closed : ∀ (J : SSet.{u}), Small.{v} J.N → FilteredAt κ J → ∀ (f : J ⟶ C),
      (∀ j : Vertex J, Local S (f.app _ j)) →
      ∀ c, IsColimit f c → Local S (apex f c)) : PreservesFiltered κ i := by
  intro J sj hj f d hd
  obtain ⟨c,hc⟩ := col J sj (f ≫ i)
  obtain ⟨y,hy⟩ := local_lift hi (closed J sj hj (f ≫ i) (fun j => hi.1 (f.app _ j)) c hc)
  obtain ⟨b,hb⟩ := lift_cocone hi f c y hy
  have full : Classes.FullFamilies i := fun v => Classes.lift_family hi v
  have := Classes.inclusion_mono hi
  exact (MotMappingPointwise.imageCocone_iff f i d).mpr
    (Param.all_images i (Param.reflect_colimit i full hb hc) hd
      ((MotMappingPointwise.imageCocone_iff f i b).mp ⟨c,hb,hc⟩))

lemma small_of_unit [C.Quasicategory] [D.Quasicategory] (L : C ⟶ D)
    (hi : LocalImage S i) (hu : UnitProperty S L i)
    (x : Vertex C) (z : Vertex D) (hs : SmallMapping.{u,v} x (i.app _ z)) :
    SmallMapping.{u,v} (L.app _ x) z := by
  obtain ⟨H,s,t,h⟩ := hu
  have k : UniversalArrow i x (L.app _ x) (H.app _ x) := by
    refine ⟨?_,?_,fun w => h x _ (hi.1 w)⟩
    · change (H ≫ evalAt _ 1 0).app (Opposite.op ⦋0⦌) x = _
      rw [s]; rfl
    · change (H ≫ evalAt _ 1 1).app (Opposite.op ⦋0⦌) x = _
      rw [t]; rfl
  obtain ⟨p,_,hp,_⟩ := Reflection.comparison hi _ _ _ k z
  have := mappingKan (L.app _ x) z
  have := mappingKan x (i.app _ z)
  have iso := (MotKan.weakIso p).mp hp
  constructor
  · have := hs.1
    exact small_of_injective iso.1.1
  · intro n a
    have := hs.2 n (p.app _ a)
    exact small_of_injective (iso.2 n a).1

lemma image_generates [C.Quasicategory] [D.Quasicategory] (L : C ⟶ D)
    (hi : LocalImage S i) (hu : UnitProperty S L i)
    (fixed : ∀ y : Vertex D, L.app _ (i.app _ y) = y)
    (κ : Cardinal.{v}) (hr : κ.IsRegular) (col : HasSmallColimits.{u,v} C)
    (G : Set (Vertex C)) (sg : Small.{v} G)
    (hs : ∀ x ∈ G, ∀ y : Vertex C, SmallMapping.{u,v} x y)
    (compact : ∀ x ∈ G, CompactAt κ (L.app _ x))
    (gen : ∀ y : Vertex C, ∃ J : SSet.{u}, Small.{v} J.N ∧ FilteredAt κ J ∧
      ∃ f : J ⟶ C, (∀ j : Vertex J, f.app _ j ∈ G) ∧
        ∃ c, IsColimit f c ∧ apex f c = y) : AccessibleAt κ D := by
  have := sg
  refine ⟨inferInstance,hr,fun J sj _ => Param.local_colimits L hi hu col J sj,
    (L.app _ '' G),inferInstance,?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩ z _
    exact small_of_unit L hi hu _ _ (hs x hx _)
  · rintro _ ⟨x,hx,rfl⟩
    exact compact x hx
  · intro y
    obtain ⟨J,sj,hj,f,hf,c,hc,e⟩ := gen (i.app _ y)
    obtain ⟨d,hd,k⟩ := Param.preserves_of_unit L hi hu J sj f c hc
    exact ⟨J,sj,hj,f ≫ L,fun j => Set.mem_image_of_mem _ (hf j),d,k,
      hd.1.trans ((congrArg (L.app _) e).trans (fixed y))⟩

lemma composite_filtered (κ : Cardinal.{v}) {L : C ⟶ D}
    (p : Preserves.{u,v} L) (q : PreservesFiltered κ i) :
    PreservesFiltered κ (L ≫ i) := by
  intro J sj hj f c hc
  obtain ⟨d,h,k⟩ := p J sj f c hc
  obtain ⟨e,m,n⟩ := q J sj hj _ _ k
  exact ⟨e,Param.image_of_image L i h m,n⟩

/-- Reduction to objectwise cell attachments and the compactness and
smallness assertions at a common accessibility rank. -/
theorem reflection_of_data [C.Quasicategory] (col : HasSmallColimits.{u,v} C)
    (cells : Choices S (fun _ _ => Stable.{u,v} S))
    (κ : Cardinal.{v}) (hr : κ.IsRegular)
    (ends : ∀ a ∈ S, CompactAt κ (C.δ 1 a) ∧ CompactAt κ (C.δ 0 a))
    (G : Set (Vertex C)) (sg : Small.{v} G)
    (hs : ∀ x ∈ G, ∀ y : Vertex C, SmallMapping.{u,v} x y)
    (cg : ∀ x ∈ G, CompactAt κ x)
    (gen : ∀ y : Vertex C, ∃ J : SSet.{u}, Small.{v} J.N ∧ FilteredAt κ J ∧
      ∃ f : J ⟶ C, (∀ j : Vertex J, f.app _ j ∈ G) ∧
        ∃ c, IsColimit f c ∧ apex f c = y)
    (closed : ∀ (J : SSet.{u}), Small.{v} J.N → FilteredAt κ J → ∀ (f : J ⟶ C),
      (∀ j : Vertex J, Local S (f.app _ j)) →
      ∀ c, IsColimit f c → Local S (apex f c))
    (transport : ∀ L : C ⟶ (localObjects S : SSet),
      UnitProperty S L (localObjects S).ι → PreservesFiltered κ (localObjects S).ι →
      ∀ x : Vertex C, CompactAt κ x → CompactAt κ (L.app _ x)) :
    ∃ (D : SSet.{u}) (L : C ⟶ D) (i : D ⟶ C),
      Presentable.{u,v} D ∧ LocalImage S i ∧ UnitProperty S L i ∧
      Preserves.{u,v} L ∧ Inverts S L ∧
      (∃ μ : Cardinal.{v}, μ.IsRegular ∧ AccessibleAt μ C ∧ AccessibleAt μ D ∧
        PreservesFiltered μ i ∧ PreservesFiltered μ (L ≫ i) ∧
        ∀ a ∈ S, CompactAt μ (C.δ 1 a) ∧ CompactAt μ (C.δ 0 a)) ∧
      Universal.{u,v} S L := by
  have hi := localImage S
  obtain ⟨L,H,s,t,h,k⟩ := assemble hi (normalized cells)
  have hu : UnitProperty S L (localObjects S).ι := ⟨H,s,t,h⟩
  have fixed (y : Vertex (localObjects S : SSet)) :
      L.app _ ((localObjects S).ι.app _ y) = y :=
    Subtype.ext ((k _).2 (hi.1 y))
  have hf := filtered_inclusion hi κ col closed
  have hL := Param.preserves_of_unit.{u,v} L hi hu
  have hC : AccessibleAt κ C :=
    ⟨inferInstance,hr,fun J sj _ => col J sj,G,sg,fun x hx y _ => hs x hx y,cg,gen⟩
  have hD := image_generates L hi hu fixed κ hr col G sg hs
    (fun x hx => transport L hu hf x (cg x hx)) gen
  exact ⟨_,L,_,⟨⟨κ,hD⟩,Param.local_colimits L hi hu col⟩,hi,hu,hL,
    Classes.inverts_of_unit L hi hu,⟨κ,hr,hC,hD,hf,composite_filtered κ hL hf,ends⟩,
    Param.universal_of_unit L hi H s t h col (fun Y _ F p r x => (k x).1 Y F p r)⟩

end Build

/-- The cellular arrows and both filtered-colimit arguments use a single
rank, the same generating set and the same compact endpoints. -/
theorem reflection : Relations.Expected.reflection.{u,v} := by
  intro C hC S sS
  obtain ⟨κ, hr, hκ, ends, G, sg, hs, cg, gen⟩ := MotRelationsRank.raised C hC S sS
  obtain ⟨_, hq, _⟩ := hC.1
  have choices : Build.Choices S (fun _ _ => Build.Stable.{u,v} S) :=
    MotRelationsCells.cells C hC S sS κ hr hκ ends G sg hs cg gen
  refine Build.reflection_of_data hC.2 choices κ hr ends G sg hs cg gen ?_ ?_
  · intro J sj hj f hf c hc a ha
    exact MotRelationsTransfer.closed κ hr hκ C a (ends a ha).1 (ends a ha).2 J sj hj f
      (fun j => hf j a ha) c hc
  · rintro L ⟨H, s, t, h⟩ hf x hx
    have hi := localImage S
    let e := Classes.unitEdge H s t x
    refine MotRelationsTransfer.transport κ hr hκ C (localObjects S : SSet) (localObjects S).ι
      (fun _ _ hxy => Subtype.ext hxy) (Classes.full_of_local hi) hf
      x (L.app _ x) e.edge e.src_eq e.tgt_eq hx ?_
    intro z
    rw [show e.edge = component H x from Classes.unitEdge_eq H s t x]
    exact h x _ (hi.1 z)

end GeoVolumeTwo.MotRelations
