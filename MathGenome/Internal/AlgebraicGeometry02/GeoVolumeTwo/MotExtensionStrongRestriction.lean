import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotExtensionStrongRestriction
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotStrongOuterHorns
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaFreeReduction
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotStrongDiagramHorns
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotStrongSegal

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u v
namespace GeoVolumeTwo.MotExtensionStrongRestriction
open Mot Mot.StrongRestriction MotYonedaFree MotYonedaFree.Transport
open MotStrongSegal (vertical atArity underlying_iff)

lemma fullKan {E : SSet.{v}} [E.KanComplex] (P : Vertex E → Prop) :
    (fullPart E P : SSet).KanComplex := by
  refine (HomotopicalAlgebra.isFibrant_iff _).2 ⟨?_⟩
  rw [modelCategoryQuillen.fibrations_eq]
  intro S T u hf
  simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  refine ⟨fun {t _} _ => ?_⟩
  cases n with
  | zero =>
    let z := MotKan.hornPoint.{v} i
    refine ⟨⟨SSet.const (t.app _ z), ?_, by subsingleton⟩⟩
    rw [comp_const, ← const_comp]
    conv_rhs => rw [← Category.id_comp t]
    congr 1
    ext m x
    apply Subtype.ext
    exact (MotKan.horn_val i ((SSet.const (X := (Λ[1,i] : SSet)) z).app m x)).trans (MotKan.horn_val i x).symm
  | succ n =>
    obtain ⟨b,e⟩ := KanComplex.hornFilling (t ≫ (fullPart E P).ι)
    have h (x : Vertex Δ[n+2]) : P (b.app _ x) := by
      let y : Vertex (Λ[n+2,i] : SSet) := ⟨x, by rw [horn_obj_zero]; trivial⟩
      change P (((Λ[n+2,i]).ι ≫ b).app _ y)
      rw [← e]
      exact onPart _
    exact ⟨⟨intoPart b h,(cancel_mono (fullPart E P).ι).mp e.symm,by subsingleton⟩⟩

abbrev Mark (F G : SM.{u}) (P : (base F ⟶ base G) → Prop) :=
  fun x : Vertex (strong F G) => ∃ f, Underlying x f ∧ P f

section Evaluation
open MonoidalClosed
variable {F G : SM.{u}}

lemma mark_iff (a : Vertex (strong F G)) (P : (base F ⟶ base G) → Prop) :
    Mark F G P a ↔ P (atArity a 1) := by
  constructor
  · rintro ⟨f,h,w⟩
    rwa [(underlying_iff _ _).mp h]
  · exact fun h => ⟨_,(underlying_iff _ _).mpr rfl,h⟩


def triangleAt (w : Vertex (Mapping Δ[2] diagrams.{u})) (n : ℕ) :=
  SSet.yonedaEquiv (unname w ≫ Diagram.evaluate Categories (nerveEquiv.symm ⟨n⟩))

lemma triangleFace (w : Vertex (Mapping Δ[2] diagrams.{u})) (n : ℕ)
    (j : Fin 3) (a : Vertex (strong F G))
    (h : (edgeRestriction _ j).app _ w = a.val.2) :
    Categories.δ j (triangleAt w n) = vertical a n := by
  have e : stdSimplex.δ j ≫ unname w = unname a.val.2 := by
    rw [← h,edgeRestriction,unname,unname,← SSet.const_comp,uncurry_pre_app]
    rfl
  rw [triangleAt,← stdSimplex.yonedaEquiv_δ_comp,← Category.assoc,e,MotStrongSegal.vertical_eval]

/-- The same diagram of triangles supplies a coherent simplex at each arity.
The diagonal is the component of the actual chosen restriction map. -/
theorem triangleComponents {B : SM.{u}} {T : SSet.{u+2}}
    (i : Vertex (strong B F)) (f : T ⟶ strong F G) (g : T ⟶ strong B G)
    (w : T ⟶ Mapping Δ[2] diagrams)
    (w₂ : w ≫ edgeRestriction _ 2 = SSet.const i.val.2)
    (w₀ : w ≫ edgeRestriction _ 0 = f ≫ forgetEndpoints _ _)
    (w₁ : w ≫ edgeRestriction _ 1 = g ≫ forgetEndpoints _ _)
    (x : Vertex T) (n : ℕ) :
    let t := triangleAt (w.app _ x) n
    Categories.δ 2 t = vertical i n ∧
    Categories.δ 0 t = vertical (f.app _ x) n ∧
    Categories.δ 1 t = vertical (g.app _ x) n := by
  refine ⟨triangleFace (w.app _ x) n 2 i ?_,triangleFace (w.app _ x) n 0 (f.app _ x) ?_,
    triangleFace (w.app _ x) n 1 (g.app _ x) ?_⟩
  · have h := ConcreteCategory.congr_hom (NatTrans.congr_app w₂ (op ⦋0⦌)) x
    rw [MappingUniversal.constVertex] at h
    exact h
  · have h := ConcreteCategory.congr_hom (NatTrans.congr_app w₀ (op ⦋0⦌)) x
    simp only [NatTrans.comp_app,ConcreteCategory.comp_apply] at h
    exact h
  · have h := ConcreteCategory.congr_hom (NatTrans.congr_app w₁ (op ⦋0⦌)) x
    simp only [NatTrans.comp_app,ConcreteCategory.comp_apply] at h
    exact h

end Evaluation

/-- Evaluate the composition witness at arity n and use the transported
composition law for a triangle in the coherent nerve. -/
lemma componentComposition {B F G : SM.{u}} (i : Vertex (strong B F))
    (f : Vertex (strong F G)) (g : Vertex (strong B G)) (n : ℕ)
    (t : Tri.{u+1}) (l : Categories.δ 2 t = vertical i n)
    (r : Categories.δ 0 t = vertical f n)
    (d : Categories.δ 1 t = vertical g n) :
    NaturallyEquivalent (atArity g n) (atArity i n ≫ atArity f n) := by
  have readComponent {U V : SM.{u}} (a : Vertex (strong U V)) (j : Fin 3)
      (w : Categories.δ j t = vertical a n) :
      Displays (Categories.δ j t) (atArity a n) := by
    rw [w]
    exact MotStrongSegal.vertRep a n
  exact displayedComposition t (readComponent i 2 l) (readComponent f 0 r) (readComponent g 1 d)

/-- Restrict a trivial fibration to an inverse image of a full subcomplex.
The mono m allows a nested vertex condition in the codomain. -/
lemma trivialOnParts {Z Y X : SSet.{v}} (q : Z ⟶ Y) (hq : Kan.Trivial q)
    (m : Y ⟶ X) [Mono m] (P : Vertex Z → Prop) (Q : Vertex X → Prop)
    (k : (fullPart X Q : SSet) ⟶ Y) (hk : k ≫ m = (fullPart X Q).ι)
    (matchMarks : ∀ z, P z ↔ Q ((q ≫ m).app _ z)) :
    ∃ s : (fullPart Z P : SSet) ⟶ (fullPart X Q : SSet),
      Kan.Trivial s ∧ s ≫ (fullPart X Q).ι = (fullPart Z P).ι ≫ q ≫ m := by
  let U := fullPart Z P
  let V := fullPart X Q
  let s := intoPart (P := Q) (U.ι ≫ q ≫ m) (fun x => (matchMarks x.val).mp (onPart x))
  have hs : s ≫ V.ι = U.ι ≫ q ≫ m := rfl
  refine ⟨s,?_,hs⟩
  intro A B j hj
  have : HasLiftingProperty j q := hq _ hj
  refine ⟨fun {a b} w => ?_⟩
  have t : CommSq (a ≫ U.ι) j q (b ≫ k) := by
    constructor
    apply (cancel_mono m).mp
    rw [Category.assoc,Category.assoc,← hs,← Category.assoc,w.w,Category.assoc,Category.assoc,Category.assoc b k,hk]
  have good (x : Vertex B) : P (t.lift.app _ x) := by
    apply (matchMarks _).mpr
    change Q ((t.lift ≫ q ≫ m).app _ x)
    rw [← Category.assoc,t.fac_right,Category.assoc,hk]
    exact onPart (b.app _ x)
  let d := intoPart (P := P) t.lift good
  refine ⟨⟨d,(cancel_mono U.ι).mp ?_,(cancel_mono V.ι).mp ?_⟩⟩
  · rw [Category.assoc]; exact t.fac_left
  · rw [Category.assoc,hs,← Category.assoc,show d ≫ U.ι = t.lift from rfl,
      ← Category.assoc,t.fac_right,Category.assoc,hk]

open MotStrongSegal.SliceTransport (PreservesShape shapePre shapeNat)

namespace ColimitTransport
variable {A C D J : SSet.{v}}

lemma shapeEquiv [A.Quasicategory] [C.Quasicategory] [D.Quasicategory] {e : A ⟶ C}
    (he : CategoricalEquivalence e) (F : C ⟶ D) :
    PreservesShape J (e ≫ F) ↔ PreservesShape J F := by
  refine ⟨fun h => ?_,shapePre he⟩
  obtain ⟨g,l,r⟩ := he
  have hg : CategoricalEquivalence g := ⟨e,r,l⟩
  have k := whisker r (𝟙 _) F
  rw [Category.id_comp,Category.id_comp,Category.id_comp,Category.assoc] at k
  exact (shapeNat k).mp (shapePre hg h)

end ColimitTransport

section Transfer
variable {B F G : SM.{u}} {C : SSet.{u+1}}

/-- Invariance statements needed to move the ordinary criterion from C and
its compact objects to the arity-one models. -/
structure TransportLaws (D : SSet.{u+1}) : Prop where
  all : ∀ {X Y : SSet.{u+1}} [X.Quasicategory] [Y.Quasicategory] (e : X ⟶ Y), CategoricalEquivalence e →
    ∀ f : Y ⟶ D, Relations.Preserves.{u+1,u} (e ≫ f) ↔ Relations.Preserves.{u+1,u} f
  filtered : ∀ {X Y : SSet.{u+1}} [X.Quasicategory] [Y.Quasicategory] (e : X ⟶ Y), CategoricalEquivalence e →
    ∀ f : Y ⟶ D, CompactGeneration.PreservesFiltered (e ≫ f) ↔
      CompactGeneration.PreservesFiltered f
  finite : ∀ {X Y : SSet.{u+1}} [X.Quasicategory] [Y.Quasicategory] (e : X ⟶ Y), CategoricalEquivalence e →
    ∀ f : Y ⟶ D, FinitePreserving (e ≫ f) ↔ FinitePreserving f
  natural : ∀ {X : SSet.{u+1}} {f g : X ⟶ D}, NaturallyEquivalent f g →
    (FinitePreserving f ↔ FinitePreserving g)

open ColimitTransport

theorem transportLaws (D : SSet.{u+1}) [D.Quasicategory] : TransportLaws D where
  all := by
    intro X Y _ _ e he f
    exact forall_congr' fun J => imp_congr_right fun _ => shapeEquiv (J := J) he f
  filtered := by
    intro X Y _ _ e he f
    exact forall_congr' fun J => imp_congr_right fun _ => imp_congr_right fun _ =>
      shapeEquiv (J := J) he f
  finite := by
    intro X Y _ _ e he f
    exact forall_congr' fun J => imp_congr_right fun _ => shapeEquiv (J := J) he f
  natural := by
    intro X f g h
    exact forall_congr' fun J => imp_congr_right fun _ => shapeNat (J := J) h

lemma matchingComponent [C.Quasicategory] (laws : TransportLaws (base G)) (hd : Presentable.{u+1,u} (base G))
    (hc : Criterion C) (e : base F ⟶ C) (he : CategoricalEquivalence e)
    (i : Vertex (strong B F)) (a : base B ⟶ base F) (b : base B ⟶ (compacts C : SSet))
    (hi : CompactInclusion.Realizes (B := B) (F := F) e i a b)
    (f : Vertex (strong F G)) (g : Vertex (strong B G))
    (hf : Mark F G CompactGeneration.PreservesFiltered f)
    (h : NaturallyEquivalent (atArity g 1) (atArity i 1 ≫ atArity f 1)) :
    Mark F G (Relations.Preserves.{u+1,u}) f ↔ Mark B G FinitePreserving g := by
  have : (base F).Quasicategory := MotStrongSegal.quasi F 1
  have : (base B).Quasicategory := MotStrongSegal.quasi B 1
  have : (compacts C : SSet).Quasicategory := fullQuasi _
  obtain ⟨ha,hb,hj⟩ := hi
  obtain ⟨d,l,r⟩ := he
  have hd' : CategoricalEquivalence d := ⟨e,r,l⟩
  have hp := (laws.filtered d hd' _).mpr ((mark_iff _ _).mp hf)
  have q := whisker hj (𝟙 _) (d ≫ atArity f 1)
  rw [Category.id_comp,Category.id_comp] at q
  rw [Category.assoc,Category.assoc b] at q
  have w := whisker l a (atArity f 1)
  rw [Category.assoc e,Category.id_comp] at w
  rw [(underlying_iff i a).mp ha] at h
  rw [mark_iff,mark_iff,← laws.all d hd',hc _ hd,and_iff_right hp,
    ← laws.finite b hb,← laws.natural q,laws.natural w,← laws.natural h]

end Transfer

namespace Triangles
open MotMappingCore Pointwise Comparison MappingUniversal
variable {C X T : SSet.{v}} {x y z : Vertex C}
    (i : Vertex (mappingSpace x y)) (f : X ⟶ mappingSpace y z)

abbrev total := fiberProduct
  (lift (SSet.const i.val.2) (f ≫ forgetEndpoints y z))
  (lift (edgeRestriction C 2) (edgeRestriction C 0))

abbrev forget : total i f ⟶ X := first _ _
abbrev tri : total i f ⟶ Mapping Δ[2] C := second _ _

lemma short (a : T ⟶ total i f) :
    (a ≫ tri i f) ≫ edgeRestriction C 2 = SSet.const i.val.2 ∧
    (a ≫ tri i f) ≫ edgeRestriction C 0 = (a ≫ forget i f) ≫ f ≫ forgetEndpoints y z := by
  constructor
  · ext n t
    exact (congrArg Prod.fst (a.app n t).property).symm
  · ext n t
    exact (congrArg Prod.snd (a.app n t).property).symm

def bundle (a : T ⟶ X) (t : T ⟶ Mapping Δ[2] C)
    (l : t ≫ edgeRestriction C 2 = SSet.const i.val.2)
    (r : t ≫ edgeRestriction C 0 = a ≫ f ≫ forgetEndpoints y z) :
    T ⟶ total i f :=
  pairOver a t (CartesianMonoidalCategory.hom_ext _ _
    (by rw [Category.assoc,Category.assoc,lift_fst,lift_fst,comp_const,l])
    (by rw [Category.assoc,Category.assoc,lift_snd,lift_snd,r]))

lemma constEnds (T : SSet.{v}) :
    SSet.const (X := T) i.val.2 ≫ src C = SSet.const x ∧
    SSet.const (X := T) i.val.2 ≫ tgt C = SSet.const y :=
  mem (SSet.const i)

lemma spineTrivial [C.Quasicategory] : Kan.Trivial (forget i f) := by
  intro U V j hj
  refine ⟨fun {a b} h => ?_⟩
  obtain ⟨l,r⟩ := short i f a
  rw [h.w,Category.assoc] at r
  obtain ⟨w,u,v,e⟩ := liftSpine j (SSet.const i.val.2) (b ≫ f ≫ forgetEndpoints y z)
    (a ≫ tri i f) (by rw [(constEnds i V).2,← Category.assoc b,(mem (b ≫ f)).1])
    (by rw [comp_const,l]) r
  refine ⟨⟨bundle i f b w u v,over_ext ?_ ?_,rfl⟩⟩
  · exact h.w.symm
  · exact e

def long : total i f ⟶ mappingSpace x z :=
  restrictTo (tri i f ≫ edgeRestriction C 1)
    (by
      have h := (short i f (𝟙 _)).1
      rw [Category.id_comp] at h
      rw [(faceEnds _).1,h,(constEnds i _).1])
    (by
      have h := (short i f (𝟙 _)).2
      rw [Category.id_comp,Category.id_comp] at h
      rw [(faceEnds _).2.1,h,← Category.assoc,(mem _).2])

/-- Relative extension of a triangle with fixed first and composite edges.
Only the second edge and the triangle itself must be extended. -/
def Extends : Prop :=
  ∀ (n : ℕ) (a : (∂Δ[n] : SSet) ⟶ X)
    (t : (∂Δ[n] : SSet) ⟶ Mapping Δ[2] C) (b : Δ[n] ⟶ mappingSpace x z),
    t ≫ edgeRestriction C 2 = SSet.const i.val.2 →
    t ≫ edgeRestriction C 0 = a ≫ f ≫ forgetEndpoints y z →
    t ≫ edgeRestriction C 1 = ∂Δ[n].ι ≫ b ≫ forgetEndpoints x z →
    ∃ (d : Δ[n] ⟶ X) (w : Δ[n] ⟶ Mapping Δ[2] C),
      ∂Δ[n].ι ≫ d = a ∧ ∂Δ[n].ι ≫ w = t ∧
      w ≫ edgeRestriction C 2 = SSet.const i.val.2 ∧
      w ≫ edgeRestriction C 0 = d ≫ f ≫ forgetEndpoints y z ∧
      w ≫ edgeRestriction C 1 = b ≫ forgetEndpoints x z

lemma longTrivial (h : Extends i f) : Kan.Trivial (long i f) := by
  apply (MotKan.boundary _).mp
  intro n
  refine ⟨fun {a b} sq => ?_⟩
  obtain ⟨l,r⟩ := short i f a
  obtain ⟨d,w,u,v,k,m,p⟩ := h n _ _ b l r (by rw [← Category.assoc,← sq.w]; rfl)
  refine ⟨⟨bundle i f d w k m,over_ext ?_ ?_,MappingUniversal.mapExt ?_⟩⟩
  · exact u
  · exact v
  · exact p

end Triangles

section Reduction
open MotMappingCore Pointwise Motivic Pointed CompactSmash

abbrev filteredEdge (F G : SM.{u}) :=
  (selected F G CompactGeneration.PreservesFiltered).ι

/-- On the space of triangles, the two colimit conditions cut out the
same full subcomplex. Both projections remain trivial fibrations, so a
section over the first projection gives the desired weak equivalence. -/
theorem fromTriangles [Cq : Quasicategory Categories.{u+1}]
    {C : SSet.{u+1}} [C.Quasicategory] {B F G : SM.{u}}
    (hd : Presentable.{u+1,u} (base G))
    (hc : Criterion C) (e : base F ⟶ C) (he : CategoricalEquivalence e)
    (i : Vertex (strong B F)) (a : base B ⟶ base F) (b : base B ⟶ (compacts C : SSet))
    (hi : CompactInclusion.Realizes (B := B) (F := F) e i a b)
    (ht : Kan.Trivial (Triangles.long i (filteredEdge F G))) :
    Restricts i G := by
  have : diagrams.{u}.Quasicategory := MotMappingCore.exponentials.2 _ _
  have : KanComplex (strong F G) := mappingKan _ _
  have : KanComplex (strong B G) := mappingKan _ _
  have : (base G).Quasicategory := hd.1.choose_spec.1
  let L := Mark F G CompactGeneration.PreservesFiltered
  let P := Mark F G (Relations.Preserves.{u+1,u})
  let Q := Mark B G FinitePreserving
  let X := fullPart (strong F G) P
  let Y := fullPart (strong B G) Q
  let f := filteredEdge F G
  let p := Triangles.forget i f
  let q := Triangles.long i f
  let M := fun z : Vertex (Triangles.total i f) => P (p.app _ z).val
  let U := fullPart (Triangles.total i f) M
  have sub : ∀ x, P x → L x := by
    rintro x ⟨g,h,k⟩
    exact ⟨g,h,fun J sm _ => k J sm⟩
  let j := intoPart (P := L) X.ι (fun x => sub _ (onPart x))
  obtain ⟨s,hs,ps⟩ := trivialOnParts p (Triangles.spineTrivial i f) f M P j rfl (fun _ => Iff.rfl)
  have marks : ∀ z, M z ↔ Q (q.app _ z) := by
    obtain ⟨l,r⟩ := Triangles.short i f (𝟙 _)
    rw [Category.id_comp] at l
    rw [Category.id_comp,Category.id_comp] at r
    intro z
    have t := triangleComponents i (p ≫ f) q (Triangles.tri i f) l
      (by rw [Category.assoc]; exact r) rfl z 1
    exact matchingComponent (transportLaws _) hd hc e he i a b hi (p.app _ z).val (q.app _ z)
      (onPart (p.app _ z)) (componentComposition i _ _ 1 (triangleAt ((Triangles.tri i f).app _ z) 1)
        t.1 t.2.1 t.2.2)
  obtain ⟨d,hd',pd⟩ := trivialOnParts q ht (𝟙 _) M Q Y.ι (Category.comp_id _) marks
  rw [Category.comp_id] at pd
  change s ≫ X.ι = U.ι ≫ p ≫ f at ps
  change d ≫ Y.ι = U.ι ≫ q at pd
  have := fullKan P
  have := fullKan Q
  have : HasLiftingProperty (Limits.initial.to (X : SSet)) s := hs _ (by infer_instance)
  let sq : CommSq (Limits.initial.to (U : SSet)) (Limits.initial.to (X : SSet)) s (𝟙 _) :=
    ⟨by subsingleton⟩
  obtain ⟨l,r⟩ := Triangles.short i f (sq.lift ≫ U.ι)
  have shr : ((sq.lift ≫ U.ι) ≫ p) ≫ f = X.ι := by
    rw [Category.assoc,Category.assoc,← ps,← Category.assoc,sq.fac_right,Category.id_comp]
  refine ⟨sq.lift ≫ d,(sq.lift ≫ U.ι) ≫ Triangles.tri i f,(MotKan.weakIso _).mpr ?_,l,?_,?_⟩
  · exact (MotKan.sectionIso s hs _ sq.fac_right).comp (MotKan.trivialIso d hd')
  · exact r.trans ((Category.assoc _ f _).symm.trans (congrArg (· ≫ forgetEndpoints _ _) shr))
  · rw [Category.assoc sq.lift d,← Category.assoc d,pd]; rfl

/-- Restriction along the compact inclusion on spaces of strong symmetric
monoidal functors. The local marking gives the filtered condition, and the
diagram extension theorem provides lifts on every parameter boundary. -/
theorem restriction : Mot.StrongRestriction.Expected.restriction.{u} := by
  intro k _ M p hp hr hc F e he B i a b hi G hg
  have : Quasicategory Categories.{u+1} := CategoryHorn.categoriesQuasi
  have : (category p).Quasicategory := p.presentable.1.choose_spec.1
  apply fromTriangles hg.1 hc e he.1 i a b hi
  obtain ⟨R, hR⟩ := MotStrongSegal.localMarking k M p hp hr F e he B i a b hi G hg
  exact Triangles.longTrivial i (filteredEdge F G)
    (DiagramHorns.extension CategoryHorn.categoriesQuasi i (StrongSegal.filtered F G) R hR)

end Reduction

end GeoVolumeTwo.MotExtensionStrongRestriction
