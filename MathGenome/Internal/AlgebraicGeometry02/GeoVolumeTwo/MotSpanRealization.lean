import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSpanRealization
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotFiltered
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.CategoryTheory.Limits.Types.Pushouts

open CategoryTheory MonoidalCategory Opposite SSet CartesianMonoidalCategory
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotSpanRealization
open Mot Mot.Motivic MotFiltered.Pieces MotMappingExistence Crossing Coend
open MotMappingEnriched (edgeFlag)
abbrev left : Δ[1] ⟶ Span.{u} := branch 2 (by decide)
abbrev right : Δ[1] ⟶ Span.{u} := branch 1 (by decide)
lemma same : left.{u}.app _ start = right.app _ start := by rfl

variable {K J : SSet.{u+1}} {F : K ⟶ Spaces.{u}} {h : Small.{u} K.N}
  {X : Vertex Spaces.{u}}

lemma encInj : Function.Injective (encoded (F := F) (h := h) (X := X)) := by
  intro p q e
  apply (coconeEquiv F h (X.ob 0)).injective
  exact (Function.LeftInverse.injective (g := decode) (f := encode) decode_encode)
    (Subtype.ext e)

lemma moveStart (G : J ⟶ K) (l : Small.{u} J.N) (j : Vertex J) :
    insert (G ≫ F) l j ≫ move F h G l = insert F h (G.app _ j) := by
  have t : push G (vertical j) = vertical (G.app _ j) :=
    by refine Prod.ext ?_ rfl; exact NatTrans.naturality_apply G (SimplexCategory.σ (0 : Fin 1)).op j
  have w : ∀ (z : At K pt ⦋1⦌) (i : time z 0 = 0) (k : time z 1 = 1)
      (e : (obj F z 0).val = Filtered.Obj (F.app _ (G.app _ j))),
      z = vertical (G.app _ j) → ∀ m (x : (Filtered.Obj (F.app _ (G.app _ j))).obj m),
      token F h z (edgeFlag m.unop) i k ((eqToHom e.symm).app _ x) =
        (insert F h (G.app _ j)).app m x := by
    rintro _ _ _ _ rfl m x
    rfl
  ext m x
  exact (move_token (F := F) h G l (vertical j) (edgeFlag m.unop) rfl rfl
    ((eqToHom (source_eq (G ≫ F) j).symm).app _ x)).trans
      (w (push G (vertical j)) rfl rfl (source_eq (G ≫ F) j) t m x)

lemma realizesRaw (H : Δ[1] ⟶ Spaces.{u}) (l : Small.{u} (Δ[1] : SSet.{u+1}).N) :
    Realizes H _ (insert H l start) := by
  intro Y p hp
  obtain ⟨c,hc,a,w⟩ := canonical H l Y p hp
  obtain ⟨e,v,r⟩ := w start
  refine ⟨c,hc,congrArg Filtered.Obj a,e.ofEq rfl a.symm,v,?_⟩
  rw [← r]
  have transport {x y z : Vertex Spaces.{u}} (b : z = y) (g : Edge x y) :
      Filtered.action (g.ofEq rfl b.symm) ≫ eqToHom (congrArg Filtered.Obj b) = Filtered.action g := by
    subst z
    exact Category.comp_id _
  exact transport a e

lemma monoInsert (j : Vertex K) (c : Vertex (cocones F))
    (e : Edge (F.app _ j) (apex F c)) (v : Filtered.Leg c j e)
    (m : Mono (Filtered.action e)) : Mono (insert F h j) := by
  obtain ⟨p,w⟩ := coconeMap h c
  have r := encoded_action p j e (v.trans (congrArg
    (fun y => y.app (op ⦋1⦌) (vertical j)) w.symm))
  rw [r] at m
  exact mono_of_mono (insert F h j) p

open MotMappingEnriched in
lemma edgeFormula (A B : Space.{u}) (E : CoherentSimplex KanComplex.{u} false ⦋1⦌)
    (a : (E.ob 0) = A) (b : (E.ob 1) = B) :
    E = coherent (𝟙 ⦋1⦌) A B (snd _ _ ≫ eqToHom (congrArg Subtype.val a).symm ≫
      MotFiltered.Pieces.arrow E ≫ eqToHom (congrArg Subtype.val b)) := by
  obtain ⟨z,rfl⟩ := edge_form A B E a b
  rw [family_natural]
  apply congrArg (coherent (𝟙 ⦋1⦌) A B)
  let d := lastLower (𝟙 ⦋1⦌) (edgeFlag ⦋0⦌) rfl
  let t := ⦋1⦌.const ⦋0⦌ 0
  let s : A.val ⟶ Δ[0] ⊗ A.val :=
    lift (SSet.const (stdSimplex.const 0 0 _)) (𝟙 _)
  change _ = snd _ _ ≫ s ≫ (stdSimplex.map d ▷ A.val) ≫
    (stdSimplex.map t ▷ A.val) ≫ family A B z
  simp only [← Category.assoc]
  apply congrArg (· ≫ family A B z)
  apply CartesianMonoidalCategory.hom_ext
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · rfl

lemma edgeByAction {x y : Vertex Spaces.{u}} (e f : Edge x y)
    (h : Filtered.action e = Filtered.action f) : e.edge = f.edge := by
  have form (g : Edge x y) : g.edge = MotMappingEnriched.coherent (𝟙 ⦋1⦌)
      (x.ob 0) (y.ob 0) (snd _ _ ≫ Filtered.action g) :=
    edgeFormula _ _ g.edge (congrArg (fun z : Vertex Spaces.{u} => z.ob 0) g.src_eq)
      (congrArg (fun z : Vertex Spaces.{u} => z.ob 0) g.tgt_eq)
  rw [form e,form f,h]

lemma smallIndex (K : SSet.{u+1}) (l : ∀ m, Small.{u} (K.obj m)) : Small.{u} K.N := by
  have small (n : ℕ) : Small.{u} (K.nonDegenerate n) := by
    have := l (op ⦋n⦌)
    infer_instance
  apply small_of_surjective (f := fun z : Σ n, K.nonDegenerate n => N.mk z.2.val z.2.property)
  intro z
  exact ⟨⟨z.dim,z.simplex,z.nonDegenerate⟩,rfl⟩

lemma smallI : Small.{u} (Δ[1] : SSet.{u+1}).N :=
  smallIndex _ fun _ => small_of_injective stdSimplex.objEquiv.injective

lemma smallS : Small.{u} Span.{u}.N := by
  apply smallIndex
  intro m
  have : Small.{u} ((Δ[2] : SSet.{u+1}).obj m) := small_of_injective stdSimplex.objEquiv.injective
  exact small_of_injective (f := fun z : Span.{u}.obj m => z.val) Subtype.val_injective

abbrev base : Δ[0] ⟶ (Δ[1] : SSet.{u+1}) := stdSimplex.δ 1
abbrev times := (Δ[1] : SSet.{u+1}) ⊗ pt

/-- Restricting the two prisms to the intersection amounts to evaluating one edge. -/
lemma shared (H G : FilteredTriangle.Cell (Δ[1] : SSet.{u+1}) ⟶ Spaces.{u})
    (e : H.app _ (vertical start) = G.app _ (vertical start)) :
    (base ▷ times) ≫ H = (base ▷ times) ≫ G := by
  let p : Δ[1] ⟶ Δ[0] ⊗ times.{u} :=
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (lift (𝟙 _) (SSet.const PUnit.unit))
  let q : Δ[0] ⊗ times.{u} ⟶ Δ[1] := snd _ _ ≫ fst _ _
  have a : q ≫ p = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · apply CartesianMonoidalCategory.hom_ext
      · rfl
      · exact SemiCartesianMonoidalCategory.toUnit_unique _ _
  have b : p ≫ (base ▷ times) ≫ H = p ≫ (base ▷ times) ≫ G := by
    apply SSet.yonedaEquiv.injective
    exact e
  simpa only [← Category.assoc,a,Category.id_comp] using congrArg (q ≫ ·) b

lemma glue {D : Span ⟶ Spaces.{u}} {X : Vertex Spaces.{u}}
    (H : FilteredTriangle.Leg (left ≫ D) X) (G : FilteredTriangle.Leg (right ≫ D) X)
    (e : H.val.app _ (vertical start) = G.val.app _ (vertical start)) :
    ∃ U : FilteredTriangle.Leg D X,
      (left ▷ times) ≫ U.val = H.val ∧ (right ▷ times) ≫ U.val = G.val := by
  have sq : IsPushout base base left.{u} right := horn₂₀.isPushout
  have w := (tensorRight times).map_isPushout sq
  let f := w.desc H.val G.val (shared _ _ e)
  have l : (left ▷ times) ≫ f = H.val := w.inl_desc _ _ _
  have r : (right ▷ times) ≫ f = G.val := w.inr_desc _ _ _
  refine ⟨⟨f,?_,?_⟩,l,r⟩
  · apply ((tensorRight pt).map_isPushout sq).hom_ext
    · exact (congrArg ((Δ[1] ◁ MappingCore.atEnd 0 pt) ≫ ·) l).trans H.property.1
    · exact (congrArg ((Δ[1] ◁ MappingCore.atEnd 0 pt) ≫ ·) r).trans G.property.1
  · apply ((tensorRight pt).map_isPushout sq).hom_ext
    · exact (congrArg ((Δ[1] ◁ MappingCore.atEnd 1 pt) ≫ ·) l).trans H.property.2
    · exact (congrArg ((Δ[1] ◁ MappingCore.atEnd 1 pt) ≫ ·) r).trans G.property.2

variable (D : Span ⟶ Spaces.{u})
abbrev legL := insert (left ≫ D) smallI start
abbrev legR := insert (right ≫ D) smallI start
abbrev incL := move D smallS left smallI
abbrev incR := move D smallS right smallI

lemma extendKan (Y : Space.{u})
    (p : rawColimit (left ≫ D) smallI ⟶ Y.val)
    (q : rawColimit (right ≫ D) smallI ⟶ Y.val)
    (e : legL D ≫ p = legR D ≫ q) :
    ∃ f : rawColimit D smallS ⟶ Y.val, incL D ≫ f = p ∧ incR D ≫ f = q := by
  obtain ⟨H,l⟩ := legEncoded (X := vertex Y) p
  obtain ⟨G,r⟩ := legEncoded (X := vertex Y) q
  obtain ⟨a,ha⟩ := MotFilteredTriangle.Square.verticalEdge H start
  obtain ⟨b,hb⟩ := MotFilteredTriangle.Square.verticalEdge G start
  have u := encoded_action (X := vertex Y) p start a
    (ha.trans (congrArg (fun g => g.app (op ⦋1⦌) (vertical start)) l.symm))
  have v := encoded_action (X := vertex Y) q start b
    (hb.trans (congrArg (fun g => g.app (op ⦋1⦌) (vertical start)) r.symm))
  obtain ⟨U,h₁,h₂⟩ := glue (D := D) H G
    (ha.symm.trans ((edgeByAction a b (u.trans (e.trans v.symm))).trans hb))
  obtain ⟨f,w⟩ := classifyLeg smallS U
  refine ⟨f,encInj (X := vertex Y) ?_,encInj (X := vertex Y) ?_⟩
  · exact (restrict_encoded (X := vertex Y) f left smallI).trans
      ((congrArg ((left ▷ times) ≫ ·) w).trans (h₁.trans l.symm))
  · exact (restrict_encoded (X := vertex Y) f right smallI).trans
      ((congrArg ((right ▷ times) ≫ ·) w).trans (h₂.trans r.symm))

/-- Every generator of the coend comes from a simplex in one branch. -/
lemma joint (m : SimplexCategoryᵒᵖ) (y : (rawColimit D smallS).obj m) :
    (∃ x, (incL D).app m x = y) ∨ ∃ x, (incR D).app m x = y := by
  obtain ⟨n,⟨z,t⟩,a,b,s,w,i,j,x,rfl⟩ := tokens (F := D) (m := m.unop) smallS y
  have sq : IsPushout base base left.{u} right := horn₂₀.isPushout
  have po := ((evaluation _ (Type (u+1))).obj (op n)).map_isPushout sq
  rcases Limits.Types.eq_or_eq_of_isPushout po z with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · exact Or.inl ⟨_,move_token (F := D) smallS left smallI (v,t) w i j x⟩
  · exact Or.inr ⟨_,move_token (F := D) smallS right smallI (v,t) w i j x⟩

/-- Glue first into a Kan replacement, then descend using joint surjectivity. -/
lemma rawSquare : IsPushout (legL D) (legR D) (incL D) (incR D) := by
  refine IsPushout.mk' ?_ ?_ ?_
  · exact (moveStart (F := D) (h := smallS) left smallI start).trans
      (moveStart (F := D) (h := smallS) right smallI start).symm
  · intro T p q l r
    ext m x
    rcases joint D m x with ⟨z,rfl⟩ | ⟨z,rfl⟩
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app l m) z
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app r m) z
  · intro T p q e
    obtain ⟨R,η,s⟩ := MotKan.replacement.{u}
    let i : T ⟶ R.obj T := η.app T
    have mi : Mono i := MotMappingColimits.anodyneMono _ (s T).1
    obtain ⟨f,l,r⟩ := extendKan D ⟨R.obj T,(s T).2.1⟩ (p ≫ i) (q ≫ i)
      (by rw [← Category.assoc,e]; exact Category.assoc _ _ _)
    have lift (m) (x : (rawColimit D smallS).obj m) : ∃ y, i.app m y = f.app m x := by
      rcases joint D m x with ⟨z,rfl⟩ | ⟨z,rfl⟩
      · exact ⟨p.app _ z,(ConcreteCategory.congr_hom (NatTrans.congr_app l m) z).symm⟩
      · exact ⟨q.app _ z,(ConcreteCategory.congr_hom (NatTrans.congr_app r m) z).symm⟩
    choose g hg using lift
    let G : rawColimit D smallS ⟶ T :=
      { app := fun m => ↾(g m)
        naturality := by
          intro m n a
          ext x
          apply (mono_iff_injective (i.app n)).mp inferInstance
          change i.app n (g n ((rawColimit D smallS).map a x)) = i.app n (T.map a (g m x))
          rw [hg,NatTrans.naturality_apply,NatTrans.naturality_apply,hg] }
    have w : G ≫ i = f := by ext m x; exact hg m x
    exact ⟨G,(cancel_mono i).mp (by rw [Category.assoc,w]; exact l),
      (cancel_mono i).mp (by rw [Category.assoc,w]; exact r)⟩

theorem realization : Expected.{u} := by
  intro F
  refine ⟨rfl,_,_,_,legL F,legR F,incL F,incR F,rawSquare F,realizesRaw _ smallI,?_,?_,?_⟩
  · erw [eqToHom_refl,Category.id_comp]
    exact realizesRaw _ smallI
  · rintro ⟨c,e,v,m⟩
    exact monoInsert start c e v m
  · intro Z p hp
    obtain ⟨c,hc,a,_⟩ := canonical F smallS Z p hp
    exact ⟨c,hc,congrArg Filtered.Obj a⟩

end GeoVolumeTwo.MotSpanRealization
