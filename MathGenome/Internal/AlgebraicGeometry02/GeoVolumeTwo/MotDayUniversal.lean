import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayUniversal
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayMixedTransport
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayCoherentExtension
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingUniversal
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCategoriesQuasi

import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayCoherentExtension
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayMixedTransport
open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u v
namespace GeoVolumeTwo.MotDay.Restriction
open Mot Mot.Day MotMappingCore MotMappingCore.Pointwise.Comparison Mot.MappingUniversal

variable {C L T : SSet.{v}} {x y z : Vertex C} (j : Vertex (mappingSpace x y))
  (l : L ⟶ mappingSpace y z)

/-- The first two edges are the fixed map and the member of the given family. -/
def spine := lift (fixed j L) (l ≫ forgetEndpoints y z)
def sides (C : SSet.{v}) := lift (edgeRestriction C 2) (edgeRestriction C 0)
/-- The space of composable pairs in this family equipped with a composition triangle. -/
abbrev triangles := fiberProduct (spine j l) (sides C)
abbrev proj := first (spine j l) (sides C)
abbrev family := second (spine j l) (sides C)

lemma faces :
    family j l ≫ edgeRestriction C 2 = fixed j _ ∧
    family j l ≫ edgeRestriction C 0 = proj j l ≫ l ≫ forgetEndpoints y z := by
  have h := (fiberProductSquare (spine j l) (sides C)).w.symm
  constructor
  · simpa only [Category.assoc,family,proj,spine,sides,lift_fst,fixed,SSet.comp_const] using
      congrArg (· ≫ fst _ _) h
  · simpa only [Category.assoc,family,proj,spine,sides,lift_snd] using congrArg (· ≫ snd _ _) h

def bundle (a : T ⟶ L) (t : T ⟶ Tri C)
    (h : t ≫ edgeRestriction C 2 = fixed j _)
    (k : t ≫ edgeRestriction C 0 = a ≫ l ≫ forgetEndpoints y z) :
    T ⟶ triangles j l :=
  pairOver a t (by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [Category.assoc,spine,sides,lift_fst,lift_snd,h,k,fixed,SSet.comp_const])

lemma fixedEnds (T : SSet.{v}) :
    fixed j T ≫ src C = SSet.const x ∧ fixed j T ≫ tgt C = SSet.const y := by
  simpa only [SSet.const_comp] using
    (MappingUniversal.mem (SSet.const (X := T) j))

def diagonal : triangles j l ⟶ mappingSpace x z :=
  restrictTo (family j l ≫ edgeRestriction C 1)
    (by rw [(faceEnds _).1,(faces j l).1,(fixedEnds j _).1])
    (by rw [(faceEnds _).2.1,(faces j l).2,← Category.assoc,(MappingUniversal.mem _).2])

lemma trivialProj [C.Quasicategory] : Kan.Trivial (proj j l) := by
  intro U T i hi
  have : Mono i := hi
  constructor
  intro a b sq
  obtain ⟨t,h,k,w⟩ := liftSpine i (fixed j T) ((b ≫ l) ≫ forgetEndpoints y z)
    (a ≫ family j l)
    (by rw [(fixedEnds _ _).2,(MappingUniversal.mem _).1])
    (by rw [Category.assoc,(faces _ _).1]; exact (SSet.comp_const _ _).symm)
    (by rw [Category.assoc,(faces _ _).2,← Category.assoc,sq.w]; simp only [Category.assoc])
  refine ⟨⟨bundle j l b t h (by rw [← Category.assoc]; exact k),?_,rfl⟩⟩
  exact over_ext sq.w.symm w

/-- Lift a family of strong maps with its extension data fixed on the entire boundary. -/
def Relative : Prop :=
  ∀ (n : ℕ) (a : (∂Δ[n] : SSet) ⟶ L) (t : (∂Δ[n] : SSet) ⟶ Tri C)
    (b : Δ[n] ⟶ mappingSpace x z),
    t ≫ edgeRestriction C 2 = fixed j _ →
    t ≫ edgeRestriction C 0 = a ≫ l ≫ forgetEndpoints y z →
    t ≫ edgeRestriction C 1 = ∂Δ[n].ι ≫ b ≫ forgetEndpoints x z →
    ∃ (d : Δ[n] ⟶ L) (s : Δ[n] ⟶ Tri C), ∂Δ[n].ι ≫ d = a ∧ ∂Δ[n].ι ≫ s = t ∧
      s ≫ edgeRestriction C 2 = fixed j _ ∧
      s ≫ edgeRestriction C 0 = d ≫ l ≫ forgetEndpoints y z ∧
      s ≫ edgeRestriction C 1 = b ≫ forgetEndpoints x z

lemma trivialDiagonal (hr : Relative j l) : Kan.Trivial (diagonal j l) := by
  apply (MotKan.boundary _).mp
  intro n
  constructor
  intro a b sq
  obtain ⟨d,s,hd,hs,h,k,w⟩ := hr n (a ≫ proj j l) (a ≫ family j l) b
    (by rw [Category.assoc,(faces _ _).1]; exact SSet.comp_const _ _)
    (by rw [Category.assoc,(faces _ _).2,Category.assoc])
    (by rw [← Category.assoc (∂Δ[n].ι),← sq.w,Category.assoc,Category.assoc]; rfl)
  exact ⟨⟨bundle j l d s h k,over_ext hd hs,mapExt w⟩⟩

open Limits HomotopicalAlgebra

lemma chooseSection [C.Quasicategory] :
    ∃ s : L ⟶ triangles j l, s ≫ proj j l = 𝟙 _ := by
  have : HasLiftingProperty (initial.to L) (proj j l) :=
    trivialProj j l _ (MorphismProperty.monomorphisms.infer_property _)
  let sq : CommSq (initial.to _) (initial.to L) (proj j l) (𝟙 L) := ⟨by simp⟩
  exact ⟨sq.lift,sq.fac_right⟩

lemma leftKan [C.Quasicategory] (hr : Relative j l) : L.KanComplex := by
  obtain ⟨s,hs⟩ := chooseSection j l
  have : (mappingSpace x z).KanComplex := Pointwise.mappingKan _ _
  have : Fibration (diagonal j l) := MotKan.trivialFib _ (trivialDiagonal j l hr)
  apply kanOfExtensions
  intro U V i hi a
  obtain ⟨b,hb⟩ := extendKan i hi ((a ≫ s) ≫ diagonal j l)
  have : HasLiftingProperty i (diagonal j l) :=
    hi _ ((HomotopicalAlgebra.fibration_iff _).mp inferInstance)
  let sq : CommSq (a ≫ s) i (diagonal j l) b := ⟨hb.symm⟩
  exact ⟨sq.lift ≫ proj j l,by rw [← Category.assoc,sq.fac_left,Category.assoc,hs,Category.comp_id]⟩

lemma restriction [C.Quasicategory] (hr : Relative j l) :
    ∃ (p : L ⟶ mappingSpace x z) (h : L ⟶ Tri C),
      Mot.WeakEquivalence p ∧ h ≫ edgeRestriction C 2 = fixed j _ ∧
      h ≫ edgeRestriction C 0 = l ≫ forgetEndpoints _ _ ∧
      h ≫ edgeRestriction C 1 = p ≫ forgetEndpoints _ _ := by
  obtain ⟨s,hs⟩ := chooseSection j l
  have : L.KanComplex := leftKan j l hr
  have : (mappingSpace x z).KanComplex := Pointwise.mappingKan _ _
  refine ⟨s ≫ diagonal j l,s ≫ family j l,(MotKan.weakIso _).mpr
    ((MotKan.sectionIso _ (trivialProj j l) s hs).comp
      (MotKan.trivialIso _ (trivialDiagonal j l hr))),?_,?_,rfl⟩
  · rw [Category.assoc,(faces _ _).1]; exact SSet.comp_const _ _
  · rw [Category.assoc,(faces _ _).2,← Category.assoc,hs,Category.id_comp]

end GeoVolumeTwo.MotDay.Restriction

namespace GeoVolumeTwo.MotDay
open Mot Mot.Day

private lemma ambientQuasi : Monoidal.Ambient.{v}.Quasicategory := by
  have : Categories.{v}.Quasicategory := MotCategoriesQuasi.quasi
  exact MotMappingCore.exponentials.2 _ _

theorem universalOfRelative
    {F G : SymmetricMonoidal.{v}} (j : Vertex (strong F G))
    (h : ∀ E : SymmetricMonoidal.{v}, Presentable.{v,u} (value E.val 1) →
      Compatible.{u,v} E → Restriction.Relative j (leftMaps.{u,v} G E).ι) :
    Universal.{u,v} (F := F) (G := G) j := by
  intro E he hc
  have : Monoidal.Ambient.{v}.Quasicategory := ambientQuasi
  exact Restriction.restriction j (leftMaps.{u,v} G E).ι (h E he hc)

end GeoVolumeTwo.MotDay

namespace GeoVolumeTwo.MotDay.Restriction
open Mot Mot.Day MotMappingCore MotMappingCore.Pointwise.Comparison Mot.MappingUniversal
open MonoidalClosed

variable {F G E : SymmetricMonoidal.{v}} {T : SSet.{v+1}}

lemma allowedOfLeft (a : T ⟶ (leftMaps.{u,v} F G).toSSet) :
    allowed.{u,v} (a ≫ (leftMaps.{u,v} F G).ι ≫ forgetEndpoints _ _) F G := by
  intro t
  have h := (a.app _ t).property (𝟙 _)
  rw [(strong F G).map_id] at h
  obtain ⟨f,hf,hp⟩ := h
  exact ⟨(a.app _ t).val,f,rfl,hf,hp⟩

lemma leftOfAllowed (a : T ⟶ strong F G)
    (ha : allowed.{u,v} (a ≫ forgetEndpoints _ _) F G) :
    ∃ b : T ⟶ (leftMaps.{u,v} F G).toSSet, b ≫ (leftMaps.{u,v} F G).ι = a := by
  have h (m : SimplexCategoryᵒᵖ) (x : T.obj m) :
      a.app _ x ∈ (leftMaps.{u,v} F G).obj m := by
    intro i
    rw [← NatTrans.naturality_apply]
    obtain ⟨b,f,hb,hf,hp⟩ := ha (T.map i x)
    have e : b = a.app _ (T.map i x) := Subtype.ext (Prod.ext rfl hb)
    exact ⟨f,e ▸ hf,hp⟩
  exact ⟨{app m := ↾fun x => ⟨a.app _ x,h m x⟩
          naturality := by
            intro m n i
            apply ConcreteCategory.hom_ext; intro x
            have eq := NatTrans.naturality_apply a i x
            apply Subtype.ext
            exact eq},rfl⟩

/-- In positive dimension every vertex of the extension is already prescribed. -/
lemma allowedBoundary {n : ℕ} (a : Δ[n] ⟶ Arr Monoidal.Ambient.{v})
    (ha : allowed.{u,v} (∂Δ[n].ι ≫ a) F G)
    (h0 : n = 0 → allowed.{u,v} a F G) : allowed.{u,v} a F G := by
  by_cases e : n = 0
  · exact h0 e
  intro t
  exact ha ⟨t,by rw [SSet.boundary_obj_eq_univ 0 n (by omega)]; trivial⟩

lemma diagram_injective {k : ℕ} :
    Function.Injective (diagram (T := T) (k := k)) :=
  fun _ _ h => uncurry_injective (uncurry_injective h)

lemma diagram_pre {U : SSet.{v+1}} {k : ℕ} (i : U ⟶ T)
    (t : T ⟶ Mapping Δ[k] Monoidal.Ambient.{v}) :
    diagram (i ≫ t) = (arities ◁ (Δ[k] ◁ i)) ≫ diagram t := by
  rw [diagram,uncurry_natural_left,uncurry_natural_left]; rfl

lemma diagram_face (s : T ⟶ Tri Monoidal.Ambient.{v}) (i : Fin 3) :
    diagram (s ≫ edgeRestriction _ i) =
      (arities ◁ (SSet.stdSimplex.map (SimplexCategory.δ i) ▷ T)) ≫ diagram s := by
  rw [diagram,edgeRestriction,uncurry_pre_app,uncurry_natural_left]; rfl

lemma recoverFace (s : T ⟶ Tri Monoidal.Ambient.{v}) (i : Fin 3) :
    curry (curry (restrictFace (diagram s) i)) = s ≫ edgeRestriction _ i := by
  rw [restrictFace,← diagram_face,diagram,curry_uncurry,curry_uncurry]

theorem relativeOfDiagram (j : Vertex (strong F G)) (h : DiagramExtension.{u,v} j E) :
    Relative j (leftMaps.{u,v} G E).ι := by
  intro n a t b h₂ h₀ h₁
  obtain ⟨s,hs,s₂,s₁,ha⟩ := h n (diagram t) b
    (by rw [restrictFace,← diagram_face,h₂])
    (by rw [restrictFace,← diagram_face,h₁,diagram_pre])
    (by rw [recoverFace,h₀]; exact allowedOfLeft a)
  let r : Δ[n] ⟶ Tri Monoidal.Ambient.{v} := curry (curry s)
  have er : diagram r = s := by rw [diagram]; simp only [r,uncurry_curry]
  have hr : ∂Δ[n].ι ≫ r = t := diagram_injective (by rw [diagram_pre,er,hs])
  have e₂ : r ≫ edgeRestriction _ 2 = fixed j _ :=
    diagram_injective (by rw [diagram_face,er]; exact s₂)
  have e₁ : r ≫ edgeRestriction _ 1 = b ≫ forgetEndpoints _ _ :=
    diagram_injective (by rw [diagram_face,er]; exact s₁)
  let c : Δ[n] ⟶ strong G E := restrictTo (r ≫ edgeRestriction _ 0)
    (by rw [← (faceEnds r).2.2,e₂,(fixedEnds _ _).2])
    (by rw [← (faceEnds r).2.1,e₁,(MappingUniversal.mem _).2])
  have hc : c ≫ forgetEndpoints _ _ = r ≫ edgeRestriction _ 0 := rfl
  have hbd : ∂Δ[n].ι ≫ c = a ≫ (leftMaps.{u,v} G E).ι := by
    apply mapExt
    rw [Category.assoc,hc,← Category.assoc,hr,h₀,Category.assoc]
  obtain ⟨d,hd⟩ := leftOfAllowed.{u,v} c (allowedBoundary _
    (by rw [← Category.assoc,hbd,Category.assoc]; exact allowedOfLeft a)
    (by rw [hc]; rw [← er,recoverFace] at ha; exact ha))
  refine ⟨d,r,?_,hr,e₂,?_,e₁⟩
  · apply (cancel_mono (leftMaps.{u,v} G E).ι).mp
    rw [Category.assoc,hd,hbd]
  · rw [← Category.assoc,hd,hc]

/-- A choice of composition for the whole family exists independently of extension. -/
theorem composition
    (j : Vertex (strong F G)) (E : SymmetricMonoidal.{v}) :
    ∃ (p : (leftMaps.{u,v} G E).toSSet ⟶ strong F E)
      (h : (leftMaps.{u,v} G E).toSSet ⟶ Tri Monoidal.Ambient.{v}),
      h ≫ edgeRestriction _ 2 = fixed j _ ∧
      h ≫ edgeRestriction _ 0 = (leftMaps.{u,v} G E).ι ≫ forgetEndpoints _ _ ∧
      h ≫ edgeRestriction _ 1 = p ≫ forgetEndpoints _ _ := by
  have : Monoidal.Ambient.{v}.Quasicategory := ambientQuasi
  obtain ⟨s,hs⟩ := chooseSection j (leftMaps.{u,v} G E).ι
  refine ⟨s ≫ diagonal j _,s ≫ family j _,?_,?_,rfl⟩
  · rw [Category.assoc,(faces _ _).1]; exact SSet.comp_const _ _
  · rw [Category.assoc,(faces _ _).2,← Category.assoc,hs,Category.id_comp]

/-- Once relative extension holds, every family with these three faces
induces a weak equivalence. -/
theorem weakOfDiagram
    (j : Vertex (strong F G)) (h : DiagramExtension.{u,v} j E)
    (p : (leftMaps.{u,v} G E).toSSet ⟶ strong F E)
    (t : (leftMaps.{u,v} G E).toSSet ⟶ Tri Monoidal.Ambient.{v})
    (h₂ : t ≫ edgeRestriction _ 2 = fixed j _)
    (h₀ : t ≫ edgeRestriction _ 0 = (leftMaps.{u,v} G E).ι ≫ forgetEndpoints _ _)
    (h₁ : t ≫ edgeRestriction _ 1 = p ≫ forgetEndpoints _ _) :
    WeakEquivalence p := by
  have : Monoidal.Ambient.{v}.Quasicategory := ambientQuasi
  let l := (leftMaps.{u,v} G E).ι
  have hr := relativeOfDiagram j h
  have : (leftMaps.{u,v} G E).toSSet.KanComplex := leftKan j l hr
  have : (strong F E).KanComplex := Pointwise.mappingKan _ _
  let s := bundle j l (𝟙 _) t h₂ (by rw [Category.id_comp]; exact h₀)
  have ep : s ≫ diagonal j l = p := mapExt h₁
  rw [← ep]
  exact (MotKan.weakIso _).mpr ((MotKan.sectionIso _ (trivialProj j l) s rfl).comp
    (MotKan.trivialIso _ (trivialDiagonal j l hr)))

end GeoVolumeTwo.MotDay.Restriction

namespace GeoVolumeTwo.MotDay

/-- Restriction along the specified strong Yoneda map. The two transport
results apply to its actual unary component, so the extension theorem uses
the given comparison up to natural equivalence throughout. -/
theorem universal_conditional
    (extend : Restriction.Expected.coherentExtension.{u,v})
    (free : Expected.freeComponent.{u,v})
    (multilinear : Expected.multilinearComponent.{u,v}) :
    Mot.Day.Expected.universal.{u,v} := by
  intro X hX hs F e he y hr hf hd G q j f hq hj hw hg hc
  have hfree := free hs F G e he y hr hf hd q hq f hw
  have hmulti := multilinear hs F G e he y hr hf hd q hq f hw
  have h := extend X hs F e he y hr hf hd G q j f hq hj hw hg hc hfree hmulti
  apply universalOfRelative j
  intro E hp ht
  exact Restriction.relativeOfDiagram j (h E hp ht)

end GeoVolumeTwo.MotDay

universe v8_closure_cbbbd05c18b88563_u0 v8_closure_cbbbd05c18b88563_u1
theorem _root_.«GeoVolumeTwo».«MotDay».«universal» : _root_.«GeoVolumeTwo».«Mot».«Day».«Expected».«universal».{v8_closure_cbbbd05c18b88563_u0, v8_closure_cbbbd05c18b88563_u1} :=
  @_root_.«GeoVolumeTwo».«MotDay».«universal_conditional».{v8_closure_cbbbd05c18b88563_u0, v8_closure_cbbbd05c18b88563_u1} (@_root_.«GeoVolumeTwo».«MotDay».«Restriction».«coherentExtension».{v8_closure_cbbbd05c18b88563_u0, v8_closure_cbbbd05c18b88563_u1}) (@_root_.«GeoVolumeTwo».«MotDay».«Invariance».«freeComponent».{v8_closure_cbbbd05c18b88563_u0, v8_closure_cbbbd05c18b88563_u1}) (@_root_.«GeoVolumeTwo».«MotDay».«Invariance».«multilinearComponent».{v8_closure_cbbbd05c18b88563_u0, v8_closure_cbbbd05c18b88563_u1})
