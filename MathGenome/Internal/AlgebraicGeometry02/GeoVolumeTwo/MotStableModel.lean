import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotStableModel
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotRelations
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaEmbedding

open CategoryTheory MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.MotStableModel
open Mot Mot.Motivic Mot.Relations MOT03 Mot.MappingUniversal
open MotMappingCore MotMappingCore.Pointwise MotMappingCore.Pointwise.Comparison
open SSet SSet.HomotopyCategory CartesianMonoidalCategory
set_option maxHeartbeats 150000
variable {A C D J : SSet.{v}}

def horizontal {a b : Vertex A} (e : Edge a b) (x : Vertex C) :
    Edge (X := A ⊗ C) (a,x) (b,x) :=
  ⟨(e.edge,C.σ 0 x), Prod.ext e.src_eq (δ_comp_σ_succ_apply 0 x),
    Prod.ext e.tgt_eq (δ_comp_σ_self_apply 0 x)⟩

def vertical (a : Vertex A) {x y : Vertex C} (d : Edge x y) :
    Edge (X := A ⊗ C) (a,x) (a,y) :=
  ⟨(A.σ 0 a,d.edge), Prod.ext (δ_comp_σ_succ_apply 0 a) d.src_eq,
    Prod.ext (δ_comp_σ_self_apply 0 a) d.tgt_eq⟩

lemma interchange {a b : Vertex A} {x y : Vertex C} (e : Edge a b) (d : Edge x y) :
    homMk (horizontal e x) ≫ homMk (vertical b d) =
    homMk (vertical a d) ≫ homMk (horizontal e y) := by
  let g : Edge (X := A ⊗ C) (a,x) (b,y) := ⟨(e.edge,d.edge),
    Prod.ext e.src_eq d.src_eq,Prod.ext e.tgt_eq d.tgt_eq⟩
  have s {Z : SSet.{v}} {i j : Vertex Z} (f : Edge i j) :
      Z.δ 2 (Z.σ 0 f.edge) = Z.σ 0 i :=
    (δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) f.edge).trans
      (congrArg (Z.σ 0) f.src_eq)
  have t {Z : SSet.{v}} {i j : Vertex Z} (f : Edge i j) :
      Z.δ 0 (Z.σ 1 f.edge) = Z.σ 0 j :=
    (δ_comp_σ_of_le_apply (i := 0) (j := 0) (by decide) f.edge).trans
      (congrArg (Z.σ 0) f.tgt_eq)
  refine (homMk_comp_homMk (Edge.CompStruct.mk (e₀₂ := g)
    (A.σ 1 e.edge,C.σ 0 d.edge) ?_ ?_ ?_)).trans
    (homMk_comp_homMk (Edge.CompStruct.mk (e₀₂ := g)
    (A.σ 0 e.edge,C.σ 1 d.edge) ?_ ?_ ?_)).symm
  · exact Prod.ext (δ_comp_σ_succ_apply 1 e.edge) (s d)
  · exact Prod.ext (t e) (δ_comp_σ_self_apply 0 d.edge)
  · exact Prod.ext (δ_comp_σ_self_apply 1 e.edge) (δ_comp_σ_succ_apply 0 d.edge)
  · exact Prod.ext (s e) (δ_comp_σ_succ_apply 1 d.edge)
  · exact Prod.ext (δ_comp_σ_self_apply 0 e.edge) (t d)
  · exact Prod.ext (δ_comp_σ_succ_apply 0 e.edge) (δ_comp_σ_self_apply 1 d.edge)

lemma const_one (x : Vertex C) (a : A _⦋1⦌) : (SSet.const x).app _ a = C.σ 0 x := by
  have p := NatTrans.naturality_apply (SSet.const (X := 𝟙_ SSet) x)
    (SimplexCategory.σ (0 : Fin 1)).op PUnit.unit
  rw [constVertex] at p
  exact p

lemma ev_first (F : C ⟶ D) (a : C _⦋1⦌) :
    (uncurry (𝟙 (Mapping C D))).app _ (a,(Mapping C D).σ 0 (Named F)) = F.app _ a := by
  have h := NatTrans.naturality_apply (name F) (SimplexCategory.σ (0 : Fin 1)).op PUnit.unit
  have k := uncurry_natural_left (name F) (𝟙 (Mapping C D))
  rw [Category.comp_id] at k
  rw [show (Mapping C D).σ 0 (Named F) = (name F).app _ PUnit.unit from h.symm]
  have z := ConcreteCategory.congr_hom (NatTrans.congr_app k.symm (Opposite.op ⦋1⦌)) ((a,PUnit.unit) : (C ⊗ 𝟙_ SSet) _⦋1⦌)
  rw [name,uncurry_curry] at z
  exact z

lemma inverts_of_equiv [D.Quasicategory] {F G : C ⟶ D} (h : NaturallyEquivalent F G)
    (a : Relations.Arrow C) (ha : Good (F.app _ a)) : Good (G.app _ a) := by
  have := exponentials.2 C D
  obtain ⟨i⟩ := h
  obtain ⟨e,he⟩ := representative i.hom
  have w := (good_iff e).mpr (by rw [he]; exact ⟨i.inv,i.hom_inv_id,i.inv_hom_id⟩)
  let p := uncurry (𝟙 (Mapping C D))
  let d := Edge.mk' a
  have iso (x : Vertex C) : IsIso (homMk ((vertical x e).map p)) := by
    apply (good_iff _).mp
    change Good (p.app _ (C.σ 0 x,e.edge))
    rw [← const_one x e.edge]
    exact good_map (MappingCore.evaluate D x) w
  have k := congrArg (mapHomotopyCategory p).map (interchange d e)
  simp only [CategoryTheory.Functor.map_comp] at k
  have u : IsIso (homMk ((horizontal d (Named F)).map p)) := by
    apply (good_iff _).mp
    rw [← ev_first F a] at ha
    exact ha
  have v := iso (C.δ 0 a)
  have b := iso (C.δ 1 a)
  rw [← ev_first G a]
  apply (good_iff ((horizontal d (Named G)).map p)).mpr
  have aux {W X Y Z : D.HomotopyCategory} (l : W ⟶ X) (r : X ⟶ Z) (s : W ⟶ Y) (t : Y ⟶ Z)
      [IsIso l] [IsIso r] [IsIso s] (w : l ≫ r = s ≫ t) : IsIso t := by
    rw [← (IsIso.inv_comp_eq _).mpr w]
    infer_instance
  exact @aux _ _ _ _ _ _ _ _ u v b k

lemma post {F G : C ⟶ D} (h : NaturallyEquivalent F G) (p : D ⟶ A) :
    NaturallyEquivalent (F ≫ p) (G ≫ p) := by
  have eq (f : C ⟶ D) : ((ihom C).map p).app _ (Named f) = Named (f ≫ p) := by
    have e : name f ≫ (ihom C).map p = name (f ≫ p) := by
      rw [name,name,← curry_natural_right,Category.assoc]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e (Opposite.op ⦋0⦌)) PUnit.unit
  unfold NaturallyEquivalent
  rw [← eq F,← eq G]
  exact ⟨(mapHomotopyCategory ((ihom C).map p)).mapIso h.some⟩

lemma mapIso {x y : Vertex A} (p : A ⟶ C) (h : Nonempty (mk x ≅ mk y)) :
    Nonempty (mk (p.app _ x) ≅ mk (p.app _ y)) :=
  ⟨(mapHomotopyCategory p).mapIso h.some⟩

lemma precompose {F G : C ⟶ D} (h : NaturallyEquivalent F G) (p : A ⟶ C) :
    NaturallyEquivalent (p ≫ F) (p ≫ G) := by
  have eq (f : C ⟶ D) : ((pre p).app D).app _ (Named f) = Named (p ≫ f) := by
    have e : name f ≫ (pre p).app D = name (p ≫ f) := by
      apply uncurry_injective
      rw [uncurry_pre_app,name,name,uncurry_curry,uncurry_curry]
      rfl
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e (Opposite.op ⦋0⦌)) PUnit.unit
  unfold NaturallyEquivalent
  rw [← eq F,← eq G]
  exact mapIso ((pre p).app D) (x := Named F) (y := Named G) h

lemma trans {F G L : C ⟶ D} (h : NaturallyEquivalent F G) (g : NaturallyEquivalent G L) :
    NaturallyEquivalent F L := ⟨h.some ≪≫ g.some⟩

lemma symm {F G : C ⟶ D} (h : NaturallyEquivalent F G) : NaturallyEquivalent G F :=
  ⟨h.some.symm⟩

lemma sends {F : C ⟶ D} {G : D ⟶ A} {a : Relations.Arrow C}
    (h : Good (F.app _ a)) : Good ((F ≫ G).app _ a) := good_map G h

lemma quasi (h : Presentable.{v,u} C) : C.Quasicategory := by
  obtain ⟨⟨_,q,_⟩,_⟩ := h
  exact q

section Models
variable {k : Type u} [Field k] (M N : Motivic.Model k)

abbrev tests := maps M.empty ∪ maps M.squares

lemma nisDescend (h : Inverts (tests M) N.nis.L) :
    ∃ L : M.nis.D ⟶ N.nis.D, Preserves.{u+1,u} L ∧
      NaturallyEquivalent (M.nis.L ≫ L) N.nis.L := by
  have := quasi N.nis.generated.1
  exact (M.nis.universal _).2.1 _ N.nis.preserves h

lemma reflectsInversion (h : Inverts (tests M) N.nis.L) (a : Relations.Arrow (P k))
    (ha : Good (M.nis.L.app _ a)) : Good (N.nis.L.app _ a) := by
  have := quasi N.nis.generated.1
  obtain ⟨L,_,e⟩ := nisDescend M N h
  exact inverts_of_equiv e a (good_map L ha)

lemma compareRepresented (h : Inverts (tests M) N.nis.L)
    (j : NaturallyEquivalent M.j N.j) :
    ∃ L : H M ⟶ H N, Preserves.{u+1,u} L ∧
      NaturallyEquivalent (localization M ≫ L) (localization N) ∧
      NaturallyEquivalent (represented M ≫ L) (represented N) := by
  have := quasi N.nis.generated.1
  have := quasi N.line.generated.1
  obtain ⟨L,hL,e⟩ := nisDescend M N h
  have g := trans (precompose e M.j) (post j N.nis.L)
  have inv : Inverts (projections (M.j ≫ M.nis.L)) (L ≫ N.line.L) := by
    rintro _ ⟨a,ha,rfl⟩
    exact inverts_of_equiv (symm (post g N.line.L)) a
      (N.line.inverts _ ⟨a,ha,rfl⟩)
  have hp : Preserves.{u+1,u} (L ≫ N.line.L) := by
    intro J s f c hc
    obtain ⟨d,hd,cd⟩ := hL J s f c hc
    obtain ⟨b,hb,cb⟩ := N.line.preserves J s _ d cd
    refine ⟨b,⟨?_,?_⟩,cb⟩
    · rw [hb.1,hd.1]; rfl
    · rw [hb.2,hd.2,CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp]; rfl
  obtain ⟨K,hK,w⟩ := (M.line.universal _).2.1 _ hp inv
  have z : NaturallyEquivalent (localization M ≫ K) (localization N) :=
    trans (precompose w M.nis.L) (post e N.line.L)
  exact ⟨K,hK,z,trans (precompose z M.j) (post j (localization N))⟩
end Models

open MotMappingPointwise

lemma writeEdge {x y : Vertex C} (e : Edge x y) :
    ∃ a : pt ⟶ Arr C, a ≫ src C = SSet.const x ∧ a ≫ tgt C = SSet.const y ∧
      readSimplex a = e.edge := by
  let p := name (SSet.yonedaEquiv.symm e.edge)
  have r : readSimplex p = e.edge := by
    unfold p; rw [readSimplex,name,uncurry_curry,Iso.inv_hom_id_assoc,Equiv.apply_symm_apply]
  have ends (i : Fin 2) : p ≫ evalAt C 1 i = SSet.const (C.δ i.rev e.edge) := by
    let z := (p ≫ evalAt C 1 i).app (Opposite.op ⦋0⦌) PUnit.unit
    have h : p ≫ evalAt C 1 i = SSet.const z := by
      unfold z
      rw [← SSet.const_comp,show SSet.const (X := pt) PUnit.unit = 𝟙 pt from
        SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp]
    rw [← r,readEnd p z i h]
    exact h
  exact ⟨p, (ends 0).trans (congrArg SSet.const e.src_eq),
    (ends 1).trans (congrArg SSet.const e.tgt_eq),r⟩

lemma initial_iff [C.Quasicategory] {x y : Vertex C} (e : Edge x y) (h : Universal 0 x) :
    Good e.edge ↔ Universal 0 y := by
  obtain ⟨a,s,t,r⟩ := writeEdge e
  rw [← r]
  exact ⟨fun he => moveInitial _ s t he h,fun hy => goodBetween 0 (x := x) (y := y) h hy _ s t⟩

lemma factor_iff [C.Quasicategory] {f : J ⟶ C} {a b : Vertex (cocones f)} (e : Edge a b)
    (h : IsColimit f a) :
    Good (e.map (first _ _)).edge ↔ IsColimit f b := by
  have := exponentials.2 J C
  have : (cocones f).Quasicategory := pathsQuasi _ _
  exact (show Good (e.map (first _ _)).edge ↔ Good e.edge from
    ⟨fun w => pathsGood e.edge w, fun w => good_map (first _ _) w⟩).trans (initial_iff e h)

lemma comparison_iff {k : Type u} [Field k] {J : SSet.{u+1}} [Small.{u} J.N]
    {D : SSet.{u+1}} [D.Quasicategory] {j : B k ⟶ P k}
    {f : J ⟶ B k} {d : Vertex (cocones f)} (c : Motivic.Comparison j f d)
    {F : P k ⟶ D} (hF : Preserves.{u+1,u} F) :
    Good (F.app _ c.map) ↔ IsColimit _ ((mapCocone f (j ≫ F)).app _ d) := by
  have h := (imageCocone_iff _ _ _).mp (hF J inferInstance _ _ c.colimit)
  have r := factor_iff (c.factor.map (mapCocone _ F)) h
  have e : (mapCocone (f ≫ j) F).app _ c.target = (mapCocone f (j ≫ F)).app _ d := by
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (F.app _) c.image.1
    · change ((ihom Δ[1]).map ((ihom J).map F)).app _ c.target.val.2 =
        ((ihom Δ[1]).map ((ihom J).map (j ≫ F))).app _ d.val.2
      rw [c.image.2,CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp]
      rfl
  rw [← e]
  exact r

section
variable {k : Type u} [Field k] (M N : Motivic.Model k)

lemma inverts_tests_iff :
    Inverts (tests M) N.nis.L ↔
    (∀ (f : Motivic.Void ⟶ B k) (d : Vertex (cocones f)), EmptyValue d →
      IsColimit _ ((mapCocone f (M.j ≫ N.nis.L)).app _ d)) ∧
    (∀ (f : Motivic.Span ⟶ B k) (d : Vertex (cocones f)), Motivic.Square d →
      IsColimit _ ((mapCocone f (M.j ≫ N.nis.L)).app _ d)) := by
  have := quasi N.nis.generated.1
  constructor
  · intro h
    exact ⟨fun f d t => (comparison_iff (M.empty f d t) N.nis.preserves).mp
      (h _ (.inl ⟨f,d,t,rfl⟩)),fun f d t =>
      (comparison_iff (M.squares f d t) N.nis.preserves).mp (h _ (.inr ⟨f,d,t,rfl⟩))⟩
  · rintro ⟨e,s⟩ _ (⟨f,d,t,rfl⟩|⟨f,d,t,rfl⟩)
    · exact (comparison_iff (M.empty f d t) N.nis.preserves).mpr (e f d t)
    · exact (comparison_iff (M.squares f d t) N.nis.preserves).mpr (s f d t)

lemma sameEmbedding (j : M.j = N.j) : Inverts (tests M) N.nis.L := by
  rw [inverts_tests_iff,j]
  exact (inverts_tests_iff N N).mp N.nis.inverts

end

lemma flipVertex (f : C ⟶ D) : Pointwise.flip C D 0 (Named f) = f ≫ diagonal Δ[0] D := by
  rw [flip_def,yonedaEquiv_symm_zero,constName,uncurry_natural_left,name,uncurry_curry]
  apply uncurry_injective
  rw [uncurry_curry,uncurry_natural_left,diagonal,uncurry_curry]
  rfl

lemma transformation [D.Quasicategory] {F G : C ⟶ D} (h : NaturallyEquivalent F G) :
    ∃ H : C ⟶ Arr D, H ≫ src D = F ∧ H ≫ tgt D = G ∧
      ∀ x, Good (component H x) := by
  have := exponentials.2 C D
  obtain ⟨i⟩ := h
  obtain ⟨e,he⟩ := representative i.hom
  have w := (good_iff e).mpr (by rw [he]; exact ⟨i.inv,i.hom_inv_id,i.inv_hom_id⟩)
  let H := Pointwise.flip C D 1 e.edge
  have := diagZeroMono D
  have eq : (Pointwise.flip C D 1).symm H = e.edge := Equiv.symm_apply_apply _ _
  refine ⟨H,?_,?_,fun x => ?_⟩
  · apply (cancel_mono (diagonal Δ[0] D)).mp
    have z := flip_ends H 1
    rw [eq,e.src_eq] at z
    exact (Category.assoc _ _ _).trans (z.symm.trans (flipVertex F))
  · apply (cancel_mono (diagonal Δ[0] D)).mp
    have z := flip_ends H 0
    rw [eq,e.tgt_eq] at z
    exact (Category.assoc _ _ _).trans (z.symm.trans (flipVertex G))
  · have z := eval_flip H x
    rw [eq] at z
    have q := good_map (MappingCore.evaluate D x) w
    rw [z] at q
    exact q

open MotMappingPointwise.Border (swap swapEnd swapInj swapLeft swapSurj)
lemma diagramTransformation [D.Quasicategory] {F G : C ⟶ D} (h : NaturallyEquivalent F G)
    (J : SSet.{v}) :
    ∃ (H : C ⟶ Arr D) (K : Mapping J C ⟶ Arr (Mapping J D)),
      H ≫ src D = F ∧ H ≫ tgt D = G ∧
      K ≫ src _ = (ihom J).map F ∧ K ≫ tgt _ = (ihom J).map G ∧
      diagonal J C ≫ K = H ≫ act (diagonal J D) ∧
      (∀ x, Good (component H x)) ∧ ∀ x, Good (component K x) := by
  obtain ⟨H,s,t,k⟩ := transformation h
  obtain ⟨K,b⟩ := swapSurj (uncurry (𝟙 (Mapping J C)) ≫ H)
  refine ⟨H,K,s,t,?_,?_,?_,k,?_⟩
  · apply uncurry_injective
    rw [src,← swapEnd,b,Category.assoc,s,uncurry_id_eq_ev,uncurry_ihom_map]
  · apply uncurry_injective
    rw [tgt,← swapEnd,b,Category.assoc,t,uncurry_id_eq_ev,uncurry_ihom_map]
  · apply swapInj
    rw [swapLeft,b,← Category.assoc,← uncurry_natural_left,Category.comp_id,
      diagonal,uncurry_curry]
    apply uncurry_injective
    rw [uncurry_natural_left,Border.swap,uncurry_curry,
      act,uncurry_natural_right,uncurry_natural_left,diagonal,uncurry_curry]
    rfl
  · intro x
    apply Pointwise.detect
    intro j
    have r : K ≫ act (MappingCore.evaluate D j) = MappingCore.evaluate C j ≫ H := by
      unfold Border.swap at b
      have u := congrArg uncurry b
      rw [uncurry_curry,uncurry_natural_left] at u
      apply uncurry_injective
      rw [act,uncurry_natural_right,uncurry_natural_left]
      let X := Mapping J C
      let m : Δ[1] ⊗ X ⟶ Δ[1] ⊗ (J ⊗ X) :=
        Δ[1] ◁ ((λ_ X).inv ≫ (SSet.const j ▷ X))
      exact congrArg (m ≫ ·) u
    have q := readAct (SSet.const (X := pt) (K.app _ x)) (MappingCore.evaluate D j)
    change Good ((MappingCore.evaluate D j).app _ (readSimplex (SSet.const (K.app _ x))))
    rw [← q,← const_comp,Category.assoc,r,const_comp]
    exact k _

open MotRelations.Param
open MotRelationsCells.Param (leg_src leg_tgt)
open MotRelationsCells.Transport (equiv_of_good)

/-- Both the diagram and the apex vary. The square is the image of the
original cocone leg under the transformation on functor categories. -/
lemma changePresentation [D.Quasicategory] {F G : C ⟶ D} (h : NaturallyEquivalent F G)
    (f : J ⟶ C) (c : Vertex (cocones f)) :
    IsColimit _ ((mapCocone f G).app _ c) ↔ IsColimit _ ((mapCocone f F).app _ c) := by
  obtain ⟨H,K,s,t,l,r,b,u,v⟩ := diagramTransformation h J
  have := exponentials.2 J D
  apply change_colimit
  intro T
  let x := apex f c
  let a := SSet.const (X := T) (H.app _ x)
  let d := SSet.const (X := T) (K.app _ (Named f))
  have a₀ : a ≫ src _ = SSet.const (F.app _ x) := by
    unfold a; rw [← const_comp,Category.assoc,s,const_comp]
  have a₁ : a ≫ tgt _ = SSet.const (G.app _ x) := by
    unfold a; rw [← const_comp,Category.assoc,t,const_comp]
  have d₀ : d ≫ src _ = SSet.const (Named (f ≫ F)) := by
    unfold d; rw [← const_comp,Category.assoc,l,const_comp,named_map]
  have d₁ : d ≫ tgt _ = SSet.const (Named (f ≫ G)) := by
    unfold d; rw [← const_comp,Category.assoc,r,const_comp,named_map]
  refine ⟨read a a₀ a₁,read d d₀ d₁,?_,?_,?_⟩
  · apply (good_iff _).mp
    exact equiv_of_good _ (u x) T
  · apply (good_iff _).mp
    exact equiv_of_good _ (v (Named f)) T
  · have p : (a ≫ act (diagonal J D)) ≫ src _ = SSet.const ((diagonal J D).app _ (F.app _ x)) := by
      rw [src,ev,a₀,const_comp]
    have q : (a ≫ act (diagonal J D)) ≫ tgt _ = SSet.const ((diagonal J D).app _ (G.app _ x)) := by
      rw [tgt,ev,a₁,const_comp]
    erw [push_read _ _ _ (p := p) (q := q) rfl]
    unfold legClass
    apply read_square (SSet.const c.val.2 ≫ act K)
    · rw [src,ev,leg_src,const_comp]
    · unfold act
      rw [Category.assoc,← CategoryTheory.Functor.map_comp,r,const_comp]
      rfl
    · unfold act
      rw [Category.assoc,← CategoryTheory.Functor.map_comp,l,const_comp]
      rfl
    · rw [tgt,ev,leg_tgt,← const_comp (X := T) (apex f c) (diagonal J C),Category.assoc,b,
        ← Category.assoc,const_comp]

section
variable {k : Type u} [Field k] (M N : Motivic.Model k)

lemma transferTests (j : NaturallyEquivalent M.j N.j) : Inverts (tests M) N.nis.L := by
  have := quasi N.nis.generated.1
  have w := post j N.nis.L
  obtain ⟨e,s⟩ := (inverts_tests_iff N N).mp N.nis.inverts
  exact (inverts_tests_iff M N).mpr
    ⟨fun f d t => (changePresentation w f d).mp (e f d t),
      fun f d t => (changePresentation w f d).mp (s f d t)⟩

lemma transferNisnevich (j : NaturallyEquivalent M.j N.j) (h : Nisnevich M) : Nisnevich N := by
  have := quasi N.ambient.1
  have := quasi N.nis.generated.1
  obtain ⟨G,g,w,_⟩ := h
  have eq (a : Relations.Arrow (P k)) :
      Inverts {a} N.nis.L ↔ ∀ X x, Inverts {a} (G X x) := by
    rw [← w]
    constructor
    · rintro z b hb; obtain rfl : b = a := hb
      exact reflectsInversion N M (transferTests N M (symm j)) b (z b rfl)
    · rintro z b hb; obtain rfl : b = a := hb
      exact reflectsInversion M N (transferTests M N j) b (z b rfl)
  obtain ⟨η,s,t,p⟩ := N.nis.unit
  refine ⟨G,g,eq,η,s,t,fun z => ⟨p z,(eq _).mp ?_⟩⟩
  rintro _ rfl
  exact MotRelations.Classes.unit_inversion N.nis.L N.nis.full N.nis.unit _ (p z)
end

section Marked
open MotSite
variable {k : Type u} [Field k] {C D : SSet.{u+1}}

def quotient (j : B k ⟶ C) (d : Coordinates k) : Prop :=
  let t := j.app (Opposite.op ⦋0⦌) (nerveEquiv.symm d.T)
  ∃ (p q : Vertex (Mot.Pointed.Under t)) (f : Motivic.Span ⟶ C) (c : Vertex (cocones f)),
    p.val.1 = j.app (Opposite.op ⦋0⦌) (nerveEquiv.symm d.X) ∧
    component (Mot.Pointed.sectionMap t) p = j.app _ (nerve.edgeMk d.infinity).edge ∧
    SSet.yonedaEquiv (branch 2 (by decide) ≫ f) = j.app _ (nerve.edgeMk d.puncture).edge ∧
    C.δ 0 (SSet.yonedaEquiv (branch 1 (by decide) ≫ f)) = t ∧
    IsColimit f c ∧ q.val.1 = apex f c ∧
    component (Mot.Pointed.sectionMap t) q =
      component (legs f c) ((branch 1 (by decide)).app _ (SSet.stdSimplex.obj₀Equiv.symm 1)) ∧
    Nonempty (mk p ≅ mk q)

lemma cofiber_iff (M : Motivic.Model k) (d : Coordinates k) :
    Cofiber M d ↔ Mot.Pointed.Terminal (image M d.T) ∧ quotient (represented M) d := Iff.rfl

def underMap (p : C ⟶ D) (x : Vertex C) : Mot.Pointed.Under x ⟶ Mot.Pointed.Under (p.app _ x) :=
  mapPaths p p (by rw [comp_const,const_comp]) (by rw [Category.comp_id,Category.id_comp])

lemma underSection (p : C ⟶ D) (x : Vertex C) (z : Vertex (Mot.Pointed.Under x)) :
    component (Mot.Pointed.sectionMap (p.app _ x)) ((underMap p x).app _ z) =
      p.app _ (component (Mot.Pointed.sectionMap x) z) :=
  MotRelations.Transport.raw_post (Mot.Pointed.sectionMap x) p z

lemma quotient_map {j : B k ⟶ C} {d : Coordinates k} (h : quotient j d)
    (p : C ⟶ D) (hp : Preserves.{u+1,u} p) : quotient (j ≫ p) d := by
  obtain ⟨x,y,f,c,l,s,m,r,hc,q,b,i⟩ := h
  obtain ⟨a,v,w⟩ := hp Motivic.Span inferInstance f c hc
  let u := underMap p (j.app (Opposite.op ⦋0⦌) (nerveEquiv.symm d.T))
  refine ⟨u.app _ x,u.app _ y,f ≫ p,a,congrArg (p.app _) l,?_,?_,?_,w,?_,?_,mapIso u i⟩
  · exact (underSection p _ x).trans (congrArg (p.app _) s)
  · rw [← Category.assoc,SSet.yonedaEquiv_comp,m]; rfl
  · rw [← Category.assoc,SSet.yonedaEquiv_comp,← SSet.δ_naturality_apply,r]; rfl
  · exact (congrArg (p.app _) q).trans v.1.symm
  · rw [MotRelationsTransfer.imageLegs f c a v,MotRelations.Transport.raw_post,← b]
    exact underSection p _ y

end Marked

open MotRelations.Transport
open MotRelationsCells.Transport (onMaps)
open scoped SSet.modelCategoryQuillen
open CategoryTheory.Limits

lemma induced [D.Quasicategory] {F G : C ⟶ D} (h : NaturallyEquivalent F G) (x : Vertex C) :
    Nonempty (mk (F.app _ x) ≅ mk (G.app _ x)) := by
  obtain ⟨H,s,t,u⟩ := transformation h
  let e : Edge (F.app _ x) (G.app _ x) := edgeOf (SSet.const x ≫ H)
    (by rw [Category.assoc,s,const_comp]) (by rw [Category.assoc,t,const_comp])
  have g : Good e.edge := by
    change Good (readSimplex (SSet.const x ≫ H))
    rw [const_comp]
    exact u x
  have := (good_iff e).mp g
  exact ⟨asIso (homMk e)⟩

lemma terminalIso {C : SSet.{u+1}} [C.Quasicategory] {x y : Vertex C} (h : Nonempty (mk x ≅ mk y))
    (t : Mot.Pointed.Terminal y) : Mot.Pointed.Terminal x := by
  obtain ⟨i⟩ := h
  obtain ⟨e,he⟩ := representative i.hom
  obtain ⟨a,s,r,q⟩ := writeEdge e
  have w := (good_iff e).mpr (by rw [he]; exact ⟨i.inv,i.hom_inv_id,i.inv_hom_id⟩)
  rw [← q] at w
  exact moveTerminal (x := y) (y := x) a s r w t

lemma endoMaps [C.Quasicategory] {F : C ⟶ C} (h : NaturallyEquivalent F (𝟙 C))
    (x y : Vertex C) : MotKan.SphereIso (onMaps F x y) := by
  obtain ⟨H,s,t,u⟩ := transformation (symm h)
  rw [← t]
  exact via_unit H s x y (equiv_of_good _ (u x)) (equiv_of_good _ (u y))

lemma terminalPull [A.KanComplex] [C.KanComplex] (p : A ⟶ C) (h : MotKan.SphereIso p)
    (t : Contractible C) : Contractible A := by
  have r : Kan.Trivial (terminal.from C) := by
    apply (MotKan.boundary _).mp
    intro n
    constructor
    intro a b sq
    obtain ⟨d,e⟩ := t n a
    exact ⟨⟨d,e,by subsingleton⟩⟩
  have w : MotKan.SphereIso (terminal.from A) := by
    rw [show terminal.from A = p ≫ terminal.from C from terminal.hom_ext _ _]
    exact h.comp (MotKan.trivialIso _ r)
  have : (⊤_ SSet.{v}).KanComplex := by
    apply (HomotopicalAlgebra.isFibrant_iff _).mpr
    apply MotKan.trivialFib
    intro X Y j m
    constructor
    intro a b sq
    exact ⟨⟨terminal.from _,by subsingleton,by subsingleton⟩⟩
  have z := (MotKan.equivalence (terminal.from A)).mpr
    ⟨inferInstance,(MotKan.weakIso _).mpr w⟩
  intro n d
  have : HasLiftingProperty ∂Δ[n].ι (terminal.from A) := z _ (by change Mono _; infer_instance)
  let sq : CommSq d ∂Δ[n].ι (terminal.from A) (terminal.from _) := ⟨by subsingleton⟩
  exact ⟨sq.lift,sq.fac_left⟩

lemma terminalMap {C D : SSet.{u+1}} [C.Quasicategory] [D.Quasicategory] {F : C ⟶ D} (h : CategoricalEquivalence F)
    (x : Vertex C) (t : Mot.Pointed.Terminal x) : Mot.Pointed.Terminal (F.app _ x) := by
  obtain ⟨G,l,r⟩ := h
  have q : Mot.Pointed.Terminal (G.app _ (F.app _ x)) := terminalIso (induced l x) t
  intro y
  have := mappingKan y (F.app _ x)
  have := mappingKan (G.app _ y) (G.app _ (F.app _ x))
  apply terminalPull (onMaps G y (F.app _ x)) _ (q _)
  apply cancel_middle _ (onMaps F _ _) (onMaps G _ _)
  · rw [← onMaps_comp]
    exact endoMaps r _ _
  · rw [← onMaps_comp]
    exact endoMaps l _ _

lemma cancelStage {C : SSet.{u+1}} [C.Quasicategory] {S : Set (Relations.Arrow C)}
    {W : Vertex C → Prop} (s : Stage C S W) {D : SSet.{u+1}} [D.Quasicategory]
    {F G : s.D ⟶ D} (w : NaturallyEquivalent (s.L ≫ F) (s.L ≫ G)) :
    NaturallyEquivalent F G := by
  have := quasi s.generated.1
  obtain ⟨K,p,q,h⟩ := MotRelations.Classes.unit_on_image s.L s.full s.unit
  have e (L : s.D ⟶ D) : NaturallyEquivalent ((s.R ≫ s.L) ≫ L) L :=
    descent_iso K p _ q L (fun x => good_map L (h x))
  exact trans (symm (e F)) (trans (precompose w s.R) (e G))

section Compare
variable {k : Type u} [Field k] (M N : Motivic.Model k)

lemma cancelLocalization {F : H M ⟶ H N} {G : H N ⟶ H M}
    (h : NaturallyEquivalent (localization M ≫ F) (localization N))
    (g : NaturallyEquivalent (localization N ≫ G) (localization M)) :
    NaturallyEquivalent (F ≫ G) (𝟙 (H M)) := by
  have := quasi M.ambient.1
  have := quasi M.nis.generated.1
  have := quasi M.line.generated.1
  have w := trans (post h G) g
  have r : NaturallyEquivalent (localization M ≫ (F ≫ G)) (localization M ≫ 𝟙 (H M)) := by
    rw [Category.comp_id]
    exact w
  exact cancelStage M.line (cancelStage M.nis r)

theorem compareModels (j : NaturallyEquivalent M.j N.j) :
    ∃ F : H M ⟶ H N, CategoricalEquivalence F ∧ Preserves.{u+1,u} F ∧
      NaturallyEquivalent (represented M ≫ F) (represented N) := by
  obtain ⟨F,p,h,e⟩ := compareRepresented M N (transferTests M N j) j
  obtain ⟨G,_,g,_⟩ := compareRepresented N M (transferTests N M (symm j)) (symm j)
  exact ⟨F,⟨G,cancelLocalization M N h g,cancelLocalization N M g h⟩,p,e⟩

theorem compareMarked (j : NaturallyEquivalent M.j N.j) (d : Coordinates k) (h : Cofiber M d) :
    Mot.Pointed.Terminal (image N d.T) ∧
      ∃ f : B k ⟶ H N, NaturallyEquivalent f (represented N) ∧ quotient f d := by
  have := quasi M.line.generated.1
  have := quasi N.line.generated.1
  obtain ⟨F,e,p,w⟩ := compareModels M N j
  exact ⟨terminalIso (induced (symm w) (nerveEquiv.symm d.T)) (terminalMap e _ h.1),
    _,w,quotient_map (cofiber_iff M d |>.mp h).2 F p⟩

end Compare
end GeoVolumeTwo.MotStableModel
end

open CategoryTheory MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.MotStableModel
open Mot Mot.Motivic Mot.Relations MOT03 Mot.MappingUniversal
open MotMappingCore MotMappingCore.Pointwise MotMappingCore.Pointwise.Comparison
open SSet SSet.HomotopyCategory CartesianMonoidalCategory
set_option maxHeartbeats 150000
variable {A C D J : SSet.{v}}

open MotMappingPointwise MotRelationsCells.Transport
open MotRelationsCells (named_src named_tgt)
open MotRelationsCells.Classes (encode read_encode encode_end read_inj)
open MappingUniversal.Square
open scoped SSet.modelCategoryQuillen

lemma sideLift [C.Quasicategory] (a b : Vertex (Arr C)) (ha : Good (rawEdge a))
    (d : Relations.Arrow C) (s : (src C).app _ a = C.δ 1 d)
    (t : (src C).app _ b = C.δ 0 d) :
    ∃ e : Edge a b, (src C).app _ e.edge = d := by
  let i := sideMap 0 s t
  have h : Kan.Trivial i := side_source s t (equiv_of_good _ ha)
  let f := restrictTo (encode d) (encode_end (Edge.mk' d)).1 (encode_end (Edge.mk' d)).2
  have := h (⊥ : pt.Subcomplex).ι (by change Mono _;infer_instance)
  let sq : CommSq (Subcomplex.isInitialBot.to _) (⊥ : pt.Subcomplex).ι i f :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  let v := sq.lift ≫ forgetEndpoints _ _
  refine ⟨edgeOf v (mem sq.lift).1 (mem sq.lift).2,?_⟩
  change (src C).app _ (readSimplex v) = _
  rw [← readAct]
  have l : v ≫ act (src C) = encode d := by
    change sq.lift ≫ forgetEndpoints a b ≫ act (evalAt C 1 0) = _
    rw [← side_forget 0 s t,← Category.assoc]
    exact congrArg (· ≫ forgetEndpoints _ _) sq.fac_right
  rw [l]
  exact read_encode _

def markEdge {C : SSet.{u+1}} {t : Vertex C} (x : Vertex (Mot.Pointed.Under t)) :
    Edge t x.val.1 :=
  edgeOf (SSet.const x.val.2)
    ((barEnds x pt).1.trans (comp_const _ _))
    ((barEnds x pt).2.trans (Category.comp_id _))

lemma mark_commutes {C : SSet.{u+1}} {t : Vertex C} {x y : Vertex (Mot.Pointed.Under t)}
    (e : Edge x y) :
    homMk (markEdge x) ≫ homMk (e.map (Mot.Pointed.forget t)) = homMk (markEdge y) := by
  rw [← Category.id_comp (homMk (markEdge y)),← homMk_id]
  let v := encode e.edge
  apply MotRelationsCells.Classes.read_square (v ≫ act (Mot.Pointed.sectionMap t))
  · unfold v; rw [src,ev,(encode_end e).1,const_comp]; rfl
  · rw [(arrSides v).2]
    unfold act; rw [(ihom Δ[1]).map_id,Category.comp_id]
    exact (readAct v (Mot.Pointed.forget t)).trans (congrArg ((Mot.Pointed.forget t).app _) (read_encode e.edge))
  · rw [(arrSides v).1]
    have h : (v ≫ act (Mot.Pointed.forget t)) ≫ act (SSet.const t) = ident t := by
      apply uncurry_injective
      rw [act,act,uncurry_natural_right,comp_const,ident,uncurry_curry]
    rw [h]; exact readIdent _
  · unfold v; rw [tgt,ev,(encode_end e).2,const_comp]; rfl

lemma triangle_write {x y z : Vertex C} (a : Edge x y) (b : Edge y z) (c : Edge x z)
    [C.Quasicategory] (h : homMk a ≫ homMk b = homMk c) :
    ∃ t : pt ⟶ Tri C, t ≫ edgeRestriction _ 2 = encode a.edge ∧
      t ≫ edgeRestriction _ 0 = encode b.edge ∧ t ≫ edgeRestriction _ 1 = encode c.edge := by
  obtain ⟨v⟩ := triangle a b c h
  refine ⟨encode v.simplex,?_,?_,?_⟩
  all_goals apply read_inj; rw [← MotRelationsCells.Classes.readFace,read_encode,read_encode]
  · exact v.d₂
  · exact v.d₀
  · exact v.d₁

section
variable {C : SSet.{u+1}} {t : Vertex C}
lemma encode_mark (x : Vertex (Mot.Pointed.Under t)) :
    encode (markEdge x).edge = SSet.const x.val.2 :=
  read_inj (read_encode _)

lemma markedIso [C.Quasicategory] (x y : Vertex (Mot.Pointed.Under t))
    (i : mk x.val.1 ≅ mk y.val.1) (eq : homMk (markEdge x) ≫ i.hom = homMk (markEdge y)) :
    Nonempty (mk x ≅ mk y) := by
  obtain ⟨d,hd⟩ := representative i.hom
  obtain ⟨v,l,r,m⟩ := triangle_write (markEdge x) d (markEdge y) (by erw [hd]; exact eq)
  rw [encode_mark x] at l; erw [encode_mark y] at m
  let a := SSet.const (X := pt) y.val.2
  obtain ⟨w,k,b⟩ := MappingUniversal.Square.glue v (deg 0 a)
    (m.trans (degId 0 a 1 (.inr rfl)).symm)
  obtain ⟨p,hp,wp⟩ := bundle (f := SSet.const t) (g := 𝟙 C) (encode d.edge) w
    (by rw [← left,b]; exact degConst 0 a _ t 2 ((barEnds y pt).1.trans (comp_const _ _)) (.inl ⟨rfl,rfl⟩)) (by rw [← right,k,r];unfold act;rw [(ihom Δ[1]).map_id,Category.comp_id];rfl)
  have s : p ≫ src _ = SSet.const x := by
    apply over_ext
    · erw [src,← ev,hp,(encode_end d).1,const_comp];rfl
    · erw [src,← ev,wp,← bottom,k,l,const_comp];rfl
  have q : p ≫ tgt _ = SSet.const y := by
    apply over_ext
    · erw [tgt,← ev,hp,(encode_end d).2,const_comp];rfl
    · erw [tgt,← ev,wp,← top,b,degId 0 a 0 (.inl rfl),const_comp];rfl
  let e := edgeOf p s q
  have h : Good e.edge := by
    apply pathsGood
    change Good ((Mot.Pointed.forget t).app _ (readSimplex p))
    rw [← readAct,show p ≫ act (Mot.Pointed.forget t) = _ from hp,
      show readSimplex (encode d.edge) = _ from read_encode d.edge]
    exact (good_iff d).mpr (by rw [hd]; exact ⟨i.inv,i.hom_inv_id,i.inv_hom_id⟩)
  have := (good_iff e).mp h
  exact ⟨asIso (homMk e)⟩
end

open MotRelations.Param
open MotRelationsCells.Param (obj cls idMap cls_id leg_src leg_tgt)
lemma pushIdentity [C.Quasicategory] (F : C ⟶ D) (T : SSet.{v}) (x : Vertex C) :
    push (T := T) (x := x) (y := x) F rfl rfl (𝟙 _) = 𝟙 _ := by
  rw [← cls_id T x,← cls_id T (F.app _ x)]
  apply push_cls
  change curry (SSet.const _) = curry (SSet.const x) ≫ act F
  apply uncurry_injective
  rw [act,uncurry_natural_right,uncurry_curry,uncurry_curry,const_comp]

def coneEdge (f : J ⟶ C) (c : Vertex (cocones f)) :
    Edge (Named f) (obj J (apex f c)) :=
  edgeOf (SSet.const c.val.2) (leg_src pt f c) (leg_tgt pt f c)

lemma encodeCone (f : J ⟶ C) (c : Vertex (cocones f)) :
    encode (coneEdge f c).edge = SSet.const c.val.2 := read_inj (read_encode _)

lemma colimitTriangle [C.Quasicategory] (f g : J ⟶ C)
    (a : Vertex (cocones f)) (b : Vertex (cocones g)) (e : Edge (Named f) (Named g))
    (he : Good e.edge) (z : apex f a = apex g b)
    (t : (Mapping J C) _⦋2⦌) (l : (Mapping J C).δ 2 t = e.edge)
    (r : (Mapping J C).δ 0 t = (coneEdge g b).edge)
    (m : (Mapping J C).δ 1 t = (coneEdge f a).edge)
    (ha : IsColimit f a) : IsColimit g b := by
  have := exponentials.2 J C
  apply (change_colimit (f := f) (c := a) _).mpr ha
  intro T
  let h := toUnit T ≫ encode e.edge
  have s : h ≫ src _ = SSet.const (Named f) := by unfold h;rw [Category.assoc,(encode_end e).1,comp_const]
  have w : h ≫ tgt _ = SSet.const (Named g) := by unfold h;rw [Category.assoc,(encode_end e).2,comp_const]
  have k : IsIso (MotRelations.Param.read h s w) := by
    apply (good_iff _).mp
    exact readGood (encode e.edge) (by rw [show readSimplex (encode e.edge) = _ from read_encode e.edge];exact he) T
  refine ⟨eqToHom (congrArg (fun x => mk (obj T x)) z),_,inferInstance,k,?_⟩
  have aux {x y : Vertex C} (z : x = y) {a : T ⟶ Arr (Mapping J C)}
      (s : a ≫ src _ = SSet.const (Named f)) (q : a ≫ tgt _ = SSet.const (obj J x)) :
      ∃ p : a ≫ tgt _ = SSet.const (obj J y),
        MotRelations.Param.read a s q ≫ push (diagonal J C) rfl rfl
          (eqToHom (congrArg (fun x => mk (obj T x)) z)) = MotRelations.Param.read a s p := by
    subst y
    exact ⟨q,by rw [eqToHom_refl,pushIdentity,Category.comp_id]⟩
  obtain ⟨q,kq⟩ := aux z (leg_src T f a) (leg_tgt T f a)
  unfold legClass
  rw [kq]
  have face (i : Fin 3) : (toUnit T ≫ encode t) ≫ edgeRestriction _ i =
      toUnit T ≫ encode ((Mapping J C).δ i t) := by
    rw [Category.assoc]
    congr 1
  apply read_triangle (toUnit T ≫ encode t)
  · rw [face,l]
  · rw [face,r,encodeCone,comp_const]
  · rw [face,m,encodeCone,comp_const]

lemma moveCocone [C.Quasicategory] {f g : J ⟶ C} (c : Vertex (cocones f)) (h : IsColimit f c)
    (L : J ⟶ Arr C) (s : L ≫ src C = f) (t : L ≫ tgt C = g)
    (u : ∀ x, Good (rawEdge (L.app _ x))) (j : Vertex J) :
    ∃ b : Vertex (cocones g), IsColimit g b ∧ apex g b = apex f c ∧
      ∃ z : C _⦋2⦌, C.δ 2 z = rawEdge (L.app _ j) ∧
        C.δ 0 z = component (legs g b) j ∧ C.δ 1 z = component (legs f c) j := by
  have := exponentials.2 J C
  have := diagZeroMono C
  let e : Edge (Named f) (Named g) := ⟨(Pointwise.flip J C 1).symm L,
    by apply (Pointwise.flip J C 0).injective
       erw [flip_ends L 1,flipVertex,← Category.assoc]; exact congrArg (· ≫ _) s,
    by apply (Pointwise.flip J C 0).injective
       erw [flip_ends L 0,flipVertex,← Category.assoc]; exact congrArg (· ≫ _) t⟩
  have w : Good e.edge := by
    apply Pointwise.detect
    intro i
    exact (eval_flip L i).symm ▸ u i
  have := (good_iff e).mp w
  obtain ⟨d,hd⟩ := representative (inv (homMk e) ≫ homMk (coneEdge f c))
  obtain ⟨v⟩ := triangle e d (coneEdge f c) (by erw [hd,IsIso.hom_inv_id_assoc];rfl)
  let b : Vertex (cocones g) :=
    ⟨(apex f c,Named (SSet.yonedaEquiv.symm d.edge)),Prod.ext
      ((named_src d.edge).trans d.src_eq).symm ((named_tgt d.edge).trans d.tgt_eq).symm⟩
  have r : (Mapping J C).δ 0 v.simplex = (coneEdge g b).edge :=
    v.d₀.trans (raw_named d.edge).symm
  let ev := MappingCore.evaluate C j
  refine ⟨b,colimitTriangle f g c b e w rfl v.simplex v.d₂ r v.d₁ h,rfl,ev.app _ v.simplex,?_,?_,?_⟩
  · erw [← SSet.δ_naturality_apply,v.d₂]
    exact eval_flip L j
  · erw [← SSet.δ_naturality_apply,r]
    have eq := (MotRelationsCells.Families.leg_eq g b j).symm
    change ev.app _ (rawEdge b.val.2) = _
    refine eq.trans ?_
    change MotRelationsCells.Classes.readSimplex (SSet.const j ≫ legs g b) = _
    rw [const_comp];rfl
  · erw [← SSet.δ_naturality_apply,v.d₁]
    refine (MotRelationsCells.Families.leg_eq f c j).symm.trans ?_
    change MotRelationsCells.Classes.readSimplex (SSet.const j ≫ legs f c) = _
    rw [const_comp];rfl

abbrev tip : Vertex Motivic.Span.{u} :=
  (branch 1 (by decide)).app _ (SSet.stdSimplex.obj₀Equiv.symm 1)

lemma endOne (f : Δ[1] ⟶ C) (i : Fin 2) :
    f.app _ (SSet.stdSimplex.obj₀Equiv.symm i.rev) = C.δ i (SSet.yonedaEquiv f) := by
  rw [show SSet.stdSimplex.obj₀Equiv.symm i.rev =
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ i) by
      fin_cases i <;> apply SSet.stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl]
  conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply f]
  rfl

section Span
variable {C : SSet.{u+1}} [C.Quasicategory]

lemma spanLift (f : Motivic.Span ⟶ C) (a : Relations.Arrow (Arr C)) (b : Vertex (Arr C))
    (p : (src C).app _ a = SSet.yonedaEquiv (branch 2 (by decide) ≫ f))
    (q : (src C).app _ b = C.δ 0 (SSet.yonedaEquiv (branch 1 (by decide) ≫ f)))
    (k : ∀ i, Good (rawEdge ((Arr C).δ i a))) (h : Good (rawEdge b)) :
    ∃ L : Motivic.Span ⟶ Arr C, L ≫ src C = f ∧
      SSet.yonedaEquiv (branch 2 (by decide) ≫ L) = a ∧ L.app _ tip = b ∧
      ∀ x, Good (rawEdge (L.app _ x)) := by
  have s : (src C).app _ ((Arr C).δ 1 a) =
      C.δ 1 (SSet.yonedaEquiv (branch 1 (by decide) ≫ f)) := by
    rw [δ_naturality_apply,p]
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm,← stdSimplex.δ_comp_yonedaEquiv_symm,
      Equiv.symm_apply_apply,Equiv.symm_apply_apply,← Category.assoc,← Category.assoc]
    exact congrArg (· ≫ f) horn₂₀.isPushout.w
  obtain ⟨e,he⟩ := sideLift _ b (k 1) _ s q
  obtain ⟨L,l,r⟩ := horn₂₀.isPushout.exists_desc (SSet.yonedaEquiv.symm a)
    (SSet.yonedaEquiv.symm e.edge)
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm,stdSimplex.δ_comp_yonedaEquiv_symm,e.src_eq])
  have u : SSet.yonedaEquiv (branch 2 (by decide) ≫ L) = a := (congrArg SSet.yonedaEquiv l).trans (Equiv.apply_symm_apply _ _)
  have v : SSet.yonedaEquiv (branch 1 (by decide) ≫ L) = e.edge := (congrArg SSet.yonedaEquiv r).trans (Equiv.apply_symm_apply _ _)
  have w : L.app _ tip = b := (endOne (branch 1 (by decide) ≫ L) 0).trans
    ((congrArg ((Arr C).δ 0) v).trans e.tgt_eq)
  refine ⟨L,?_,u,w,?_⟩
  · apply horn₂₀.isPushout.hom_ext
    · apply SSet.yonedaEquiv.injective
      rw [← Category.assoc,l,SSet.yonedaEquiv_comp,Equiv.apply_symm_apply];exact p
    · apply SSet.yonedaEquiv.injective
      rw [← Category.assoc,r,SSet.yonedaEquiv_comp,Equiv.apply_symm_apply];exact he
  · intro x
    obtain ⟨i,hi⟩ := stdSimplex.obj₀Equiv.symm.surjective x.val
    have g (j : Fin 2) : Good (rawEdge (L.app _ ((branch 2 (by decide)).app _
        (stdSimplex.obj₀Equiv.symm j.rev)))) := by
      change Good (rawEdge ((branch 2 (by decide) ≫ L).app _ _))
      rw [endOne,u]; exact k j
    fin_cases i
    · rw [show x = (branch 2 (by decide)).app _ (stdSimplex.obj₀Equiv.symm (Fin.rev 1)) from Subtype.ext hi.symm]
      exact g 1
    · rw [show x = (branch 2 (by decide)).app _ (stdSimplex.obj₀Equiv.symm (Fin.rev 0)) from Subtype.ext hi.symm]
      exact g 0
    · rw [show x = tip from Subtype.ext hi.symm,w];exact h
end Span

section
variable {C : SSet.{u+1}} {t t' : Vertex C}

def pinEdge (x : Vertex C) (d : Relations.Arrow C) (s : C.δ 1 d = t) (r : C.δ 0 d = x) :
    Vertex (Mot.Pointed.Under t) :=
  ⟨(x,Named (SSet.yonedaEquiv.symm d)),Prod.ext
    ((constVertex t x).trans ((named_src d).trans s).symm) ((named_tgt d).trans r).symm⟩

lemma isoOfMarks [C.Quasicategory] (x y : Vertex (Mot.Pointed.Under t))
    (x' y' : Vertex (Mot.Pointed.Under t')) (i : Nonempty (mk x ≅ mk y))
    (u : Edge t t') (v : Edge x.val.1 x'.val.1) (w : Edge y.val.1 y'.val.1)
    (k : Good u.edge) (m : Good v.edge) (n : Good w.edge)
    (hx : homMk u ≫ homMk (markEdge x') = homMk (markEdge x) ≫ homMk v)
    (hy : homMk u ≫ homMk (markEdge y') = homMk (markEdge y) ≫ homMk w) :
    Nonempty (mk x' ≅ mk y') := by
  have := (good_iff u).mp k
  have := (good_iff v).mp m
  have := (good_iff w).mp n
  have : (Mot.Pointed.Under t).Quasicategory := pathsQuasi _ _
  obtain ⟨e,he⟩ := representative i.some.hom
  have z := (good_iff e).mpr (by rw [he]; exact ⟨i.some.inv,i.some.hom_inv_id,i.some.inv_hom_id⟩)
  let p : Edge x.val.1 y.val.1 := e.map (Mot.Pointed.forget t)
  have := (good_iff p).mp (good_map (Mot.Pointed.forget t) z)
  apply markedIso x' y' ((asIso (homMk v)).symm ≪≫ asIso (homMk p) ≪≫ asIso (homMk w))
  apply (cancel_epi (homMk u)).mp
  rw [← Category.assoc,hx,hy,Category.assoc]
  have hp : homMk (markEdge x) ≫ homMk p = homMk (markEdge y) := mark_commutes e
  change homMk (markEdge x) ≫ homMk v ≫ inv (homMk v) ≫ homMk p ≫ homMk w = _
  rw [IsIso.hom_inv_id_assoc,← Category.assoc,hp]

lemma transportMarks [C.Quasicategory]
    (x y : Vertex (Mot.Pointed.Under t)) (i : Nonempty (mk x ≅ mk y))
    (a : Relations.Arrow (Arr C)) (b : Vertex (Arr C)) (r : C _⦋2⦌)
    (s : (src C).app _ b = t) (s' : (tgt C).app _ b = t')
    (l : (Arr C).δ 1 a = b) (k : Good (rawEdge b)) (m : Good (rawEdge ((Arr C).δ 0 a)))
    (eq : (src C).app _ a = (markEdge x).edge) (p : C.δ 2 r = rawEdge b)
    (q : C.δ 1 r = (markEdge y).edge) :
    ∃ x' y' : Vertex (Mot.Pointed.Under t'), x'.val.1 = (tgt C).app _ ((Arr C).δ 0 a) ∧
      (markEdge x').edge = (tgt C).app _ a ∧ y'.val.1 = y.val.1 ∧
      (markEdge y').edge = C.δ 0 r ∧ Nonempty (mk x' ≅ mk y') := by
  let u : Edge t t' := ⟨rawEdge b,(raw_src b).trans s,(raw_tgt b).trans s'⟩
  let d := (Arr C).δ 0 a
  have h : (src C).app _ d = x.val.1 := by
    unfold d; rw [δ_naturality_apply,eq,(markEdge x).tgt_eq]
  let v : Edge x.val.1 ((tgt C).app _ d) := ⟨rawEdge d,(raw_src d).trans h,raw_tgt d⟩
  let x' := pinEdge ((tgt C).app _ d) ((tgt C).app _ a)
    (by rw [← δ_naturality_apply,l,s']) (δ_naturality_apply _ _ _).symm
  let y' := pinEdge y.val.1 (C.δ 0 r)
    (by rw [← show C.δ 0 (C.δ 2 r) = C.δ 1 (C.δ 0 r) from
          δ_comp_δ_apply (i := 0) (j := 1) (by decide) r,p,raw_tgt,s'])
    (by rw [← show C.δ 0 (C.δ 1 r) = C.δ 0 (C.δ 0 r) from
          δ_comp_δ_apply (i := 0) (j := 0) (by decide) r,q,(markEdge y).tgt_eq])
  have ex : (markEdge x').edge = (tgt C).app _ a := raw_named _
  have ey : (markEdge y').edge = C.δ 0 r := raw_named _
  refine ⟨x',y',rfl,ex,rfl,ey,?_⟩
  have hx : homMk u ≫ homMk (markEdge x') = homMk (markEdge x) ≫ homMk v := by
    apply MotRelationsCells.Classes.read_square (encode a)
    · have z := (encode_end (Edge.mk' a)).1
      change encode a ≫ src _ = SSet.const ((Arr C).δ 1 a) at z
      rw [z,l];rfl
    · exact (readAct (encode a) _).trans ((congrArg ((tgt C).app _) (read_encode a)).trans ex.symm)
    · exact (readAct (encode a) _).trans ((congrArg ((src C).app _) (read_encode a)).trans eq)
    · exact congrArg MotRelationsCells.Classes.readSimplex (encode_end (Edge.mk' a)).2
  have hy : homMk u ≫ homMk (markEdge y') = homMk (markEdge y) :=
    homMk_comp_homMk (Edge.CompStruct.mk r p ey.symm q)
  exact isoOfMarks x y x' y' i u v (Edge.id _) k m (goodConstant C _)
    hx (by erw [homMk_id,Category.comp_id];exact hy)
end

theorem quotient_equiv {k : Type u} [Field k] {C : SSet.{u+1}} [C.Quasicategory]
    {F G : B k ⟶ C} (h : NaturallyEquivalent F G) {d : Coordinates k} (q : quotient F d) :
    quotient G d := by
  obtain ⟨R,rfl,rfl,w⟩ := transformation h
  obtain ⟨x,y,f,c,_,s,p,r,hc,z,l,i⟩ := q
  let j : Vertex (B k) := nerveEquiv.symm d.T
  let e := nerve.edgeMk d.infinity
  let g := nerve.edgeMk d.puncture
  have good' (a : Relations.Arrow (B k)) (u : Fin 2) : Good (rawEdge ((Arr C).δ u (R.app _ a))) := by
    rw [← δ_naturality_apply];exact w _
  obtain ⟨L,ls,hg,ht,good⟩ := spanLift f (R.app _ g.edge) (R.app _ j) p.symm r.symm
    (good' g.edge) (w j)
  obtain ⟨c',hc',z',v,v₂,v₀,v₁⟩ := moveCocone c hc L ls rfl good tip
  rw [ht] at v₂
  obtain ⟨x',y',l',s',m',r',i'⟩ := transportMarks (t' := (tgt C).app _ (R.app _ j)) x y i
    (R.app _ e.edge) (R.app _ j) v rfl rfl (e.map R).src_eq (w j) (good' e.edge 0)
    s.symm v₂ (v₁.trans l.symm)
  refine ⟨x',y',L ≫ tgt C,c',l'.trans (congrArg ((tgt C).app _) (e.map R).tgt_eq),s',
    ?_,?_,hc',m'.trans (z.trans z'.symm),r'.trans v₀,i'⟩
  · rw [← Category.assoc,SSet.yonedaEquiv_comp,hg];rfl
  · exact (endOne (branch 1 (by decide) ≫ L ≫ tgt C) 0).symm.trans (congrArg ((tgt C).app _) ht)
theorem transferOfYoneda {k : Type u} [Field k] (M N : Motivic.Model k)
    (j : NaturallyEquivalent M.j N.j) (d : Coordinates k) (n : Nisnevich M) (c : Cofiber M d) :
    Nisnevich N ∧ Cofiber N d := by
  have := quasi N.line.generated.1
  obtain ⟨t,_,w,q⟩ := compareMarked M N j d c
  exact ⟨transferNisnevich M N j n,t,quotient_equiv w q⟩
end GeoVolumeTwo.MotStableModel
end
open CategoryTheory MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.MotStableModel
open Mot Mot.Motivic Mot.Relations MOT03 Mot.MappingUniversal
open MotMappingCore MotMappingCore.Pointwise MotMappingCore.Pointwise.Comparison
open SSet SSet.HomotopyCategory CartesianMonoidalCategory
open MotMappingPointwise MotYoneda Mot.Yoneda
set_option maxHeartbeats 300000
variable {X : SSet.{u+1}}

/-- Extract the twisted-arrow section and its full universal property from the chosen presentation. -/
lemma universalKernel (j : X ⟶ presheaves X) (h : represents j) :
    ∃ K : Twisted.Kernel X, K.embed = j ∧ K.IsUniversal := by
  obtain ⟨p,hp,s,n,l,r,w⟩ := h
  obtain ⟨K,hj,hp',hk⟩ := MotYoneda.Pointed.makeKernel j p s ⟨hp,n,l,r⟩
  subst j p
  have := MotMappingCore.spaces.{u}.1
  have := MotMappingCore.exponentials.{u+1}.2 X.op Spaces.{u}
  refine ⟨K,rfl,fun x => (initial_iff_pointAction _ _ _).mpr ?_⟩
  intro y
  obtain ⟨a,t,_,ha,_,_,b,c,d⟩ := w x y
  rw [← hk] at b
  exact ⟨a,t,ha,b,c,d⟩
lemma compareInitial {C : SSet.{v}} [C.Quasicategory] {x y : Vertex C}
    (a : ∀ z, Contractible (mappingSpace x z)) (b : ∀ z, Contractible (mappingSpace y z)) :
    ∃ e : Edge x y, Good e.edge := by
  obtain ⟨d,_⟩ := obtainArrow (a y)
  obtain ⟨p,q⟩ := endPair 0 x y d
  exact ⟨edgeOf _ p q,goodBetween 0 (x := x) (y := y) a b _ p q⟩

open MotRelationsCells.Classes (encode read_encode encode_end asEdge toHom toHom_surj toHom_inj)
open MotYoneda.Pointed (evAt readDiagram readValue readNamed)
open MappingUniversal.Square

section
variable {A C : SSet.{v}} {p : Vertex C} {q : A ⟶ C}

def unitArrow (x : Vertex (paths (SSet.const p) q)) : Edge p (q.app _ x.val.1) :=
  edgeOf (SSet.const x.val.2)
    ((barEnds x pt).1.trans (comp_const _ _))
    ((barEnds x pt).2.trans (const_comp _ _))

lemma unitArrow_commutes {x y : Vertex (paths (SSet.const p) q)} (e : Edge x y) :
    homMk (unitArrow x) ≫ homMk ((e.map (first _ _)).map q) = homMk (unitArrow y) := by
  rw [← Category.id_comp (homMk (unitArrow y)),← homMk_id]
  let v := encode e.edge
  apply MotRelationsCells.Classes.read_square (v ≫ act (leg (SSet.const p) q))
  · unfold v; erw [src,ev,(encode_end e).1,const_comp]; rfl
  · rw [(arrSides v).2]; exact (readAct _ q).trans (congrArg (q.app _) ((readAct v (MappingUniversal.base (SSet.const p) q)).trans (congrArg ((MappingUniversal.base (SSet.const p) q).app _) (read_encode e.edge))))
  · erw [(arrSides v).1]
    have h : (v ≫ act (MappingUniversal.base (SSet.const p) q)) ≫ act (SSet.const p) = ident p := by
      apply uncurry_injective
      rw [act,act,uncurry_natural_right,comp_const,ident,uncurry_curry]
    erw [h]; exact readIdent _
  · unfold v; erw [tgt,ev,(encode_end e).2,const_comp]; rfl

lemma eval_injective [A.Quasicategory] [C.Quasicategory]
    (x : Vertex (paths (SSet.const p) q)) (hx : ∀ d, Contractible (mappingSpace x d))
    (y : Vertex A) : Function.Injective (fun f : mk x.val.1 ⟶ mk y =>
      homMk (unitArrow x) ≫ (mapHomotopyCategory q).map f) := by
  obtain ⟨a,t,w,b,c,d⟩ := (initial_iff_pointAction p q x).mp hx y
  have := mappingKan x.val.1 y
  have := mappingKan p (q.app _ y)
  have key (z : π₀ (mappingSpace x.val.1 y)) :
      homMk (unitArrow x) ≫ (mapHomotopyCategory q).map (toHom z) = toHom (mapπ₀ a z) := by
    obtain ⟨z,rfl⟩ := π₀.mk_surjective z
    let v := SSet.const (X := pt) z ≫ t
    change homMk (unitArrow x) ≫ homMk ((asEdge z).map q) = homMk (asEdge (a.app _ z))
    apply homMk_comp_homMk (Edge.CompStruct.mk (readSimplex v) ?_ ?_ ?_)
    · rw [readFace,Category.assoc,b,comp_const];rfl
    · rw [readFace,Category.assoc,c,← Category.assoc,readAct];rfl
    · rw [readFace,Category.assoc,d,← Category.assoc,const_comp];rfl
  intro f g h
  obtain ⟨i,rfl⟩ := toHom_surj f
  obtain ⟨j,rfl⟩ := toHom_surj g
  exact congrArg toHom (((MotKan.weakIso a).mp w).1.1 (toHom_inj
    ((key i).symm.trans (h.trans (key j)))))
end

section
variable {A C : SSet.{v}}
def evalHorizontal {x y : Vertex A} (f : Edge x y) (F : Vertex (Mapping A C)) :
    Edge ((MappingCore.evaluate C x).app _ F) ((MappingCore.evaluate C y).app _ F) :=
  ⟨(readDiagram F).app _ f.edge,by erw [← δ_naturality_apply,f.src_eq,readValue],
    by erw [← δ_naturality_apply,f.tgt_eq,readValue]⟩

lemma eval_square {x y : Vertex A} (f : Edge x y) {F G : Vertex (Mapping A C)}
    (e : Edge F G) :
    homMk (evalHorizontal f F) ≫ homMk (e.map (MappingCore.evaluate C y)) =
    homMk (e.map (MappingCore.evaluate C x)) ≫ homMk (evalHorizontal f G) := by
  let p := uncurry (𝟙 (Mapping A C))
  have aux {a b c d a' b' c' d' : Vertex C} (u : Edge a b) (v : Edge b d)
      (w : Edge a c) (z : Edge c d) (u' : Edge a' b') (v' : Edge b' d')
      (w' : Edge a' c') (z' : Edge c' d') (h : homMk u ≫ homMk v = homMk w ≫ homMk z)
      (i : u.edge = u'.edge) (j : v.edge = v'.edge) (k : w.edge = w'.edge) (l : z.edge = z'.edge) :
      homMk u' ≫ homMk v' = homMk w' ≫ homMk z' := by
    have := u.src_eq.symm.trans ((congrArg _ i).trans u'.src_eq)
    have := u.tgt_eq.symm.trans ((congrArg _ i).trans u'.tgt_eq)
    have := w.tgt_eq.symm.trans ((congrArg _ k).trans w'.tgt_eq)
    have := z.tgt_eq.symm.trans ((congrArg _ l).trans z'.tgt_eq)
    subst a' b' c' d'
    rwa [show u' = u by ext;exact i.symm,show v' = v by ext;exact j.symm,
      show w' = w by ext;exact k.symm,show z' = z by ext;exact l.symm]
  have a (H : Vertex (Mapping A C)) : ((horizontal f H).map p).edge = (evalHorizontal f H).edge :=
    (congrArg (fun z => p.app _ (f.edge,(Mapping A C).σ 0 z)) (readNamed H).symm).trans
      (ev_first (readDiagram H) f.edge)
  have b (z : Vertex A) : ((vertical z e).map p).edge = (e.map (MappingCore.evaluate C z)).edge :=
    congrArg (fun t => p.app _ (t,e.edge)) (const_one z e.edge).symm
  have h := congrArg (mapHomotopyCategory p).map (interchange f e)
  simp only [CategoryTheory.Functor.map_comp] at h
  exact aux ((horizontal f F).map p) ((vertical y e).map p)
    ((vertical x e).map p) ((horizontal f G).map p) _ _ _ _ h (a F) (b y) (b x) (a G)
end

set_option maxHeartbeats 75000 in
lemma readTop {C : SSet.{v}} {x y z : Vertex C} (v : pt ⟶ Arr (Arr C))
    (a : Edge x y) (b : Edge y z)
    (ha : readSimplex (v ≫ src _) = a.edge)
    (hb : readSimplex (v ≫ act (tgt C)) = b.edge)
    (hc : uncurry (v ≫ act (src C)) = SSet.const x) :
    ∃ t : Edge x z, t.edge = readSimplex (v ≫ tgt _) ∧ homMk a ≫ homMk b = homMk t := by
  have l : readSimplex (v ≫ act (src C)) = C.σ 0 x := by
    rw [← readIdent x,show v ≫ act (src C) = ident x by
      apply uncurry_injective;rw [hc,ident,uncurry_curry]]
  let d := readSimplex (v ≫ tgt _)
  have s : C.δ 1 d = x := by
    have h := δ_comp_δ_apply (i := 0) (j := 1) (by decide) (readSimplex (tri v 1))
    change C.δ 0 (C.δ 2 (readSimplex (tri v 1))) = C.δ 1 (C.δ 0 (readSimplex (tri v 1))) at h
    rw [readFace,readFace,top,left,l,show C.δ 0 (C.σ 0 x) = x from δ_comp_σ_self_apply 0 x] at h
    exact h.symm
  have t : C.δ 0 d = z := by
    have h (j : Fin 2) : C.δ 0 (readSimplex (tri v j ≫ edgeRestriction C 1)) = C.δ 0 (readSimplex (tri v j ≫ edgeRestriction C 0)) := by
      rw [← readFace,← readFace];exact δ_comp_δ_apply (i := 0) (j := 0) (by decide) _
    have w := (h 1).symm.trans ((congrArg (fun t => C.δ 0 (readSimplex t)) (seam v).symm).trans (h 0))
    rw [top,right,hb,b.tgt_eq] at w; exact w
  let e := Edge.mk d s t
  exact ⟨e,rfl,(MotRelationsCells.Classes.read_square v a b (Edge.id x) e ha hb l rfl).trans
    (by rw [homMk_id,Category.id_comp])⟩

open MotYoneda.Twisted
namespace Ho
open MotYoneda.Pointed
variable {x y : Vertex X}
def opposite (z : Vertex (mappingSpace x y)) :
    Edge (opObjEquiv.symm y) (opObjEquiv.symm x) :=
  asEdge ((reversed x y).app _ (opObjEquiv.symm z))

lemma dinatural (K : Twisted.Kernel X) (z : Vertex (mappingSpace x y)) :
    homMk (unitArrow (K.pointed x)) ≫ homMk ((asEdge z).map (row K x)) =
    homMk (unitArrow (K.pointed y)) ≫
      homMk (evalHorizontal (opposite z) (K.embed.app _ y)) := by
  let i := SSet.const (X := pt) (identityAt z)
  have l (j : Fin 2) : uncurry ((i ≫ square K x y j) ≫ act (src _)) = SSet.const K.pt := by
    rw [Category.assoc,uncurry_natural_left,squareLeft,comp_const]
  obtain ⟨a,p,h⟩ := readTop (i ≫ square K x y 0) (unitArrow (K.pointed x))
    ((asEdge z).map (row K x))
    (by rw [Category.assoc,squareBottom K x y 0 x (edgeSrc _ _),comp_const]; rfl)
    (by rw [Category.assoc,squareRight₀,← Category.assoc,← Category.assoc,readAct]
        unfold i;rw [const_comp,target_identityAt];rfl) (l 0)
  obtain ⟨b,q,g⟩ := readTop (i ≫ square K x y 1) (unitArrow (K.pointed y))
    (evalHorizontal (opposite z) (K.embed.app _ y))
    (by rw [Category.assoc,squareBottom K x y 1 y (edgeTgt _ _),comp_const]; rfl)
    (by rw [Category.assoc,squareRight₁,← Category.assoc,← Category.assoc,readAct]
        unfold i;rw [← Category.assoc,const_comp,source_identityAt,const_comp];rfl) (l 1)
  rw [h,g]
  congr 1
  ext
  rw [p,q,Category.assoc,Category.assoc,squareTop]
end Ho

namespace Ho
def applied {A C : SSet.{v}} (q : A ⟶ C) {p : Vertex C} {x : Vertex A} (a : Edge p (q.app _ x)) (y : Vertex A) (f : mk x ⟶ mk y) : mk p ⟶ mk (q.app _ y) := homMk a ≫ (mapHomotopyCategory q).map f
set_option maxHeartbeats 90000
def HasUnits (p : Vertex Spaces.{u}) (j : X ⟶ presheaves X)
    (a : ∀ x : Vertex X, Edge p ((evAt x).app _ (j.app _ x))) : Prop :=
  (∀ (x : Vertex X) (y : Vertex (presheaves X)), Function.Injective
    (applied (evAt x) (x := j.app _ x) (a x) y)) ∧
  ∀ {x y : Vertex X} (z : Vertex (mappingSpace x y)),
    homMk (a x) ≫ homMk ((asEdge z).map (j ≫ evAt x)) =
    homMk (a y) ≫ homMk (evalHorizontal (opposite z) (j.app _ y))

abbrev Point (p : Vertex Spaces.{u}) (x : Vertex X) := paths (SSet.const p) (evAt x)
theorem units (p : Vertex Spaces.{u}) (hp : Diagram.objectSpace p = 𝟙_ SSet)
    (j : X ⟶ presheaves X) (h : represents j) :
    ∃ a, HasUnits p j a ∧ ∀ x : Vertex X, ∃ c : Vertex (Point p x),
      (∀ z, Contractible (mappingSpace c z)) ∧ ∃ _e : c.val.1 = j.app _ x,
      (unitArrow c).edge = (a x).edge := by
  obtain ⟨K,rfl,w⟩ := universalKernel j h
  have e : p = K.pt := (MotMappingEnriched.vertex_eq p).trans
    ((congrArg (fun Z => spaceSimplex Z ⦋0⦌)
      (show p.ob 0 = K.pt.ob 0 from Subtype.ext (hp.trans K.unit.symm))).trans
        (MotMappingEnriched.vertex_eq K.pt).symm)
  subst p
  have := MotMappingCore.spaces.{u}.1
  have := MotMappingCore.exponentials.{u+1}.2 X.op Spaces.{u}
  exact ⟨fun x => unitArrow (K.pointed x),⟨fun x => eval_injective _ (w x),fun z => dinatural K z⟩,
    fun x => ⟨K.pointed x,w x,rfl,rfl⟩⟩

lemma comparison {p : Vertex Spaces.{u}} {x : Vertex X}
    {F G : Vertex (presheaves X)} (a : Edge p ((evAt x).app _ F)) (b : Edge p ((evAt x).app _ G))
    (c d : Vertex (Point p x)) (hc : ∀ z, Contractible (mappingSpace c z))
    (hd : ∀ z, Contractible (mappingSpace d z))
    (ec : c.val.1 = F) (ed : d.val.1 = G)
    (ac : (unitArrow c).edge = a.edge) (bd : (unitArrow d).edge = b.edge) :
    ∃ e : Edge F G, Good e.edge ∧ homMk a ≫ homMk (e.map (evAt x)) = homMk b := by
  subst F G
  have := MotMappingCore.spaces.{u}.1
  have := MotMappingCore.exponentials.{u+1}.2 X.op Spaces.{u}
  have : (Point p x).Quasicategory := pathsQuasi _ _
  obtain ⟨e,w⟩ := compareInitial hc hd
  rw [show a = unitArrow c by ext;exact ac.symm,show b = unitArrow d by ext;exact bd.symm]
  exact ⟨e.map (MappingUniversal.base _ _),good_map (MappingUniversal.base _ _) w,unitArrow_commutes e⟩

/-- The two squares from the twisted-arrow section identify the two actions on universal elements. Evaluation then detects naturality in the homotopy category. -/
theorem natural (j k : X ⟶ presheaves X) (h : represents j) (g : represents k) :
    ∃ e : ∀ x : Vertex X, Edge (j.app _ x) (k.app _ x), (∀ x, Good (e x).edge) ∧
      ∀ {x y : Vertex X} (f : Edge x y),
        homMk (f.map j) ≫ homMk (e y) = homMk (e x) ≫ homMk (f.map k) := by
  obtain ⟨p,hp,_⟩ := id h
  obtain ⟨a,⟨ai,an⟩,ha⟩ := units p hp j h
  obtain ⟨b,⟨_,bn⟩,hb⟩ := units p hp k g
  have H (x : Vertex X) : ∃ e : Edge (j.app _ x) (k.app _ x),
      Good e.edge ∧ homMk (a x) ≫ homMk (e.map (evAt x)) = homMk (b x) := by
    obtain ⟨c,u,s,r⟩ := ha x
    obtain ⟨d,v,t,l⟩ := hb x
    exact comparison (a x) (b x) c d u v s t r l
  choose e w m using H
  refine ⟨e,w,fun {x y} f => ?_⟩
  let t := restrictTo (encode f.edge) (encode_end f).1 (encode_end f).2
  let z := t.app (Opposite.op ⦋0⦌) PUnit.unit
  have hz : f = asEdge z := by
    ext
    have r : SSet.const (X := pt) z = t := by
      unfold z
      rw [← const_comp (X := pt) PUnit.unit t,show SSet.const (X := pt) PUnit.unit = 𝟙 pt from
        SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp]
    change f.edge = readSimplex (SSet.const z ≫ forgetEndpoints x y)
    rw [r]
    exact (read_encode f.edge).symm
  rw [hz]
  apply ai x (k.app _ y)
  unfold applied
  simp only [Functor.map_comp]
  change homMk (a x) ≫ homMk ((asEdge z).map (j ≫ evAt x)) ≫ homMk ((e y).map (evAt x)) =
    homMk (a x) ≫ homMk ((e x).map (evAt x)) ≫ homMk ((asEdge z).map (k ≫ evAt x))
  have q : homMk (evalHorizontal (opposite z) (j.app _ y)) ≫ homMk ((e y).map (evAt x)) =
      homMk ((e y).map (evAt y)) ≫ homMk (evalHorizontal (opposite z) (k.app _ y)) :=
    eval_square (opposite z) (e y)
  rw [← Category.assoc,an,Category.assoc,q,← Category.assoc,m,← Category.assoc,m,bn]
end Ho
end GeoVolumeTwo.MotStableModel
end
open CategoryTheory MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.MotStableModel
open Mot Mot.Motivic Mot.Relations MOT03 Mot.MappingUniversal
open MotMappingCore MotMappingCore.Pointwise MotMappingCore.Pointwise.Comparison
open SSet SSet.HomotopyCategory CartesianMonoidalCategory
open MotMappingPointwise MotYoneda Mot.Yoneda
open MotRelationsCells.Classes (asEdge toHom toHom_inj asEdge_rel)
open scoped SSet.modelCategoryQuillen
namespace Disc
variable {T A : SSet.{max u v}} {D : Type v} [Category.{u} D]
lemma nerve_ext {a b : T ⟶ nerve D}
    (h : ∀ z : T _⦋1⦌, a.app _ z = b.app _ z) : a = b := by
  ext ⟨⟨n⟩⟩ z
  apply (IsStrictSegal.segal n).1
  cases n with
  | zero =>
    apply Path.ext₀
    have w := congrArg ((nerve D).δ 0) (h (T.σ 0 z))
    rw [← δ_naturality_apply,← δ_naturality_apply,show T.δ 0 (T.σ 0 z) = z from δ_comp_σ_self_apply 0 z] at w
    exact congrArg (fun t => ((nerve D).spine 0 t).vertex 0) w
  | succ n =>
    apply Path.ext'
    intro i
    rw [spine_arrow,spine_arrow]
    exact (NatTrans.naturality_apply a (SimplexCategory.mkOfSucc i).op z).symm.trans
      ((h _).trans (NatTrans.naturality_apply b (SimplexCategory.mkOfSucc i).op z))

lemma edge_inj {x y : Vertex (nerve D)} {e f : Edge x y} (h : homMk e = homMk f) : e = f := by
  obtain ⟨c⟩ := Pointwise.triangle e (Edge.id y) f (by rw [homMk_id,Category.comp_id,h])
  apply nerve.homEquiv.injective
  have w := nerve.homEquiv_comp c
  erw [nerve.homEquiv_id y,Category.comp_id] at w; exact w

/-- For a nerve, an arrow family with fixed endpoints is determined by the components of its vertices. The two edges of a spine determine the diagonal. -/
lemma family_ext {x y : Vertex (nerve D)} {f g : T ⟶ mappingSpace x y}
    (h : ∀ z : Vertex T, π₀.mk (f.app _ z) = π₀.mk (g.app _ z)) : f = g := by
  let a := uncurry (f ≫ forgetEndpoints _ _)
  let b := uncurry (g ≫ forgetEndpoints _ _)
  have hor (i : Δ[1] _⦋1⦌) (z : Vertex T) :
      a.app _ (i,T.σ 0 z) = b.app _ (i,T.σ 0 z) := by
    have w : SSet.const (X := pt) z ≫ f ≫ forgetEndpoints _ _ =
        SSet.const z ≫ g ≫ forgetEndpoints _ _ := by
      rw [← Category.assoc,← Category.assoc,const_comp z f,const_comp z g]
      apply MotRelationsCells.Classes.read_inj
      exact congrArg (fun e : Edge x y => e.edge) (edge_inj (congrArg toHom (h z)))
    rw [← const_one z (show pt _⦋1⦌ from PUnit.unit)]
    have m := congrArg uncurry w
    rw [uncurry_natural_left,uncurry_natural_left] at m
    exact ConcreteCategory.congr_hom (NatTrans.congr_app m (Opposite.op ⦋1⦌)) ((i,PUnit.unit) : (Δ[1] ⊗ pt) _⦋1⦌)
  have ver (j : Vertex Δ[1]) (r : T _⦋1⦌) :
      a.app _ ((Δ[1] : SSet).σ 0 j,r) = b.app _ ((Δ[1] : SSet).σ 0 j,r) := by
    obtain ⟨j,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective j
    have m : MappingCore.atEnd j T ≫ a = MappingCore.atEnd j T ≫ b := by
      unfold a b
      rw [end_uncurry,end_uncurry]
      fin_cases j
      · exact (MappingUniversal.mem f).1.trans (MappingUniversal.mem g).1.symm
      · exact (MappingUniversal.mem f).2.trans (MappingUniversal.mem g).2.symm
    rw [← const_one _ (show pt _⦋1⦌ from PUnit.unit)]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app m (Opposite.op ⦋1⦌)) r
  apply mapExt
  apply uncurry_injective
  change a = b
  apply nerve_ext
  rintro ⟨i,r⟩
  let Z := (Δ[1] : SSet.{max u v}) ⊗ T
  let t : Z _⦋2⦌ := ((Δ[1] : SSet).σ 1 i,T.σ 0 r)
  have w : a.app _ t = b.app _ t := by
    apply (IsStrictSegal.segal 2).1
    apply Path.ext'
    intro k
    fin_cases k
    · change ((nerve D).spine 2 (a.app _ t)).arrow 0 = ((nerve D).spine 2 (b.app _ t)).arrow 0
      rw [spine_arrow,spine_arrow,SimplexCategory.mkOfSucc_zero_eq_δ]
      change (nerve D).δ 2 (a.app _ t) = (nerve D).δ 2 (b.app _ t)
      rw [← δ_naturality_apply,← δ_naturality_apply]
      have u : Z.δ 2 t = (i,T.σ 0 (T.δ 1 r)) :=
        Prod.ext (δ_comp_σ_succ_apply 1 i) (δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) r)
      rw [u];exact hor _ _
    · change ((nerve D).spine 2 (a.app _ t)).arrow 1 = ((nerve D).spine 2 (b.app _ t)).arrow 1
      rw [spine_arrow,spine_arrow,SimplexCategory.mkOfSucc_one_eq_δ]
      change (nerve D).δ 0 (a.app _ t) = (nerve D).δ 0 (b.app _ t)
      rw [← δ_naturality_apply,← δ_naturality_apply]
      have u : Z.δ 0 t = ((Δ[1] : SSet).σ 0 ((Δ[1] : SSet).δ 0 i),r) :=
        Prod.ext (δ_comp_σ_of_le_apply (i := 0) (j := 0) (by decide) i) (δ_comp_σ_self_apply 0 r)
      rw [u];exact ver _ _
  have u : Z.δ 1 t = (i,r) := Prod.ext (δ_comp_σ_self_apply 1 i) (δ_comp_σ_succ_apply 0 r)
  rw [← u,δ_naturality_apply,δ_naturality_apply,w]

open HomotopicalAlgebra
lemma family_fib {x y : Vertex (nerve D)} [A.KanComplex] (q : A ⟶ mappingSpace x y) :
    Fibration q := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro L N i hi
  simp only [SSet.modelCategoryQuillen.J,MorphismProperty.iSup_iff] at hi
  obtain ⟨n,⟨i⟩⟩ := hi
  constructor
  intro z b sq
  obtain ⟨f,rfl⟩ := KanComplex.hornFilling z
  refine ⟨⟨f,rfl,family_ext ?_⟩⟩
  intro a
  obtain ⟨j,hj⟩ := exists_ne i
  let t : Vertex (Λ[n+1,i] : SSet.{max u v}) := (horn.ι i j hj).app _ (stdSimplex.obj₀Equiv.symm 0)
  let r := Λ[n+1,i].ι.app _ t
  have h (s : Vertex (Δ[n+1] : SSet.{max u v})) :
      π₀.mk (stdSimplex.obj₀Equiv.symm (0 : Fin (n+2))) = π₀.mk s := by
    obtain ⟨j,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
    apply π₀.sound
    exact ⟨stdSimplex.edge _ 0 j (Fin.zero_le _), by apply stdSimplex.obj₀Equiv.injective;rfl,
      by apply stdSimplex.obj₀Equiv.injective;rfl⟩
  have w := (h a).symm.trans (h r)
  have m : (f ≫ q).app _ r = b.app _ r :=
    ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) t
  exact (congrArg (mapπ₀ (f ≫ q)) w).trans ((congrArg π₀.mk m).trans (congrArg (mapπ₀ b) w.symm))

lemma trivial_retraction {x y : Vertex (nerve D)} [A.KanComplex] (f : mappingSpace x y ⟶ A)
    (h : Mot.WeakEquivalence f) : ∃ q : A ⟶ mappingSpace x y, Kan.Trivial q := by
  have := mappingKan x y
  obtain ⟨q,a,b⟩ := MotMappingCopowers.inverse f h
  have w := MotMappingCopowers.isoOfInverse q f (.symm _ _ (.rel _ _ a)) (.symm _ _ (.rel _ _ b))
  have := family_fib q
  exact ⟨q,MotKan.liftComposite (𝟙 A) q (anodyneExtensions.of_isIso _) (by
    rw [Category.id_comp];exact (MotKan.weakIso q).mp w)⟩

open MotMappingPointwise.Border MotYoneda.Pointed.Classifier.Source
/-- A Kan complex weakly equivalent to a mapping space of a nerve admits a trivial fibration to that mapping space. This gives homotopies fixed on the specified subcomplex. -/
lemma relative {x y : Vertex (nerve D)} [A.KanComplex] (f : mappingSpace x y ⟶ A)
    (h : Mot.WeakEquivalence f) (S : T.Subcomplex) (a b : T ⟶ A)
    (w : S.ι ≫ a = S.ι ≫ b) (e : ∀ t : Vertex T, π₀.mk (a.app _ t) = π₀.mk (b.app _ t)) :
    ∃ k : T ⟶ Arr A, k ≫ src A = a ∧ k ≫ tgt A = b ∧ S.ι ≫ k = S.ι ≫ still a := by
  obtain ⟨q,hq⟩ := trivial_retraction f h
  have l : a ≫ q = b ≫ q := family_ext (fun t => congrArg (mapπ₀ q) (e t))
  obtain ⟨d,d₁,d₂⟩ := paste S a b w
  let L := (∂Δ[1]).unionProd S
  have := hq L.ι (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq d L.ι q (snd _ _ ≫ a ≫ q) := by
    constructor
    apply (Subcomplex.unionProd.isPushout ∂Δ[1] S).hom_ext
    · rw [← Category.assoc,d₁,Subcomplex.unionProd.ι₁_ι_assoc,Category.assoc,Category.assoc]
      rfl
    · rw [← Category.assoc,d₂,Subcomplex.unionProd.ι₂_ι_assoc]
      apply (cancel_epi (β_ _ _).hom).mp
      apply MotKan.both_ext
      · rfl
      · exact l.symm
  refine ⟨curry sq.lift,?_,?_,?_⟩
  · rw [src,← end_uncurry,uncurry_curry]
    let j := MotKan.ins T 0 ≫ (β_ _ _).hom ≫ Subcomplex.unionProd.ι₂ ∂Δ[1] S
    have m : j ≫ L.ι = MappingCore.atEnd 0 T := by
      unfold j;rw [Category.assoc,Category.assoc,Subcomplex.unionProd.ι₂_ι];rfl
    rw [← m,Category.assoc,sq.fac_left]
    unfold j;rw [Category.assoc,Category.assoc,d₂];rfl
  · rw [tgt,← end_uncurry,uncurry_curry]
    let j := MotKan.ins T 1 ≫ (β_ _ _).hom ≫ Subcomplex.unionProd.ι₂ ∂Δ[1] S
    have m : j ≫ L.ι = MappingCore.atEnd 1 T := by
      unfold j;rw [Category.assoc,Category.assoc,Subcomplex.unionProd.ι₂_ι];rfl
    rw [← m,Category.assoc,sq.fac_left]
    unfold j;rw [Category.assoc,Category.assoc,d₂];rfl
  · rw [stillPre,still,← curry_natural_left,← Subcomplex.unionProd.ι₁_ι ∂Δ[1] S,
        Category.assoc,sq.fac_left,d₁]
end Disc
end GeoVolumeTwo.MotStableModel
end
open CategoryTheory MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.MotStableModel
open Mot Mot.Motivic Mot.Relations MOT03 Mot.MappingUniversal
open MotMappingCore MotMappingCore.Pointwise MotMappingCore.Pointwise.Comparison
open SSet SSet.HomotopyCategory CartesianMonoidalCategory
open MotMappingPointwise MotYoneda Mot.Yoneda
open MotRelationsCells.Classes (asEdge toHom toHom_inj asEdge_rel)
open scoped SSet.modelCategoryQuillen
namespace Lift
open MotMappingPointwise.Border MotRelationsCells.Transport MotRelationsCells.Families
open MotKan (ins both both_ext endpoint)
variable {C T : SSet.{v}}

lemma turnAt (a : T ⟶ Arr (Arr C)) (i : Fin 2) :
    endpoint _ i ≫ turn a = a ≫ act (evalAt C 1 i) := by
  apply uncurry_injective
  rw [uncurry_natural_left,turn,uncurry_curry,act,uncurry_natural_right,← end_uncurry]
  rfl

/-- Modify the right edge of a family of squares by a relative homotopy while retaining the other three edges. -/
lemma changeRight [C.Quasicategory] (S : T.Subcomplex) (v : T ⟶ Arr (Arr C))
    {x y : Vertex C} (h : T ⟶ Arr (mappingSpace x y))
    (s : (h ≫ src _) ≫ forgetEndpoints x y = v ≫ act (tgt C))
    (l : S.ι ≫ h = S.ι ≫ still (h ≫ src _)) :
    ∃ w : T ⟶ Arr (Arr C), w ≫ src _ = v ≫ src _ ∧ w ≫ tgt _ = v ≫ tgt _ ∧
      w ≫ act (src C) = v ≫ act (src C) ∧
      w ≫ act (tgt C) = (h ≫ tgt _) ≫ forgetEndpoints x y ∧ S.ι ≫ w = S.ι ≫ v := by
  let f := turn v
  let k := both (still (v ≫ act (src C))) (h ≫ act (forgetEndpoints x y))
  have k₀ : ins _ 0 ≫ k = still (v ≫ act (src C)) := rfl
  have k₁ : ins _ 1 ≫ k = h ≫ act (forgetEndpoints x y) := rfl
  have b : k ≫ src _ = (T ◁ ∂Δ[1].ι) ≫ f := by
    apply both_ext
    · rw [← Category.assoc,k₀,src,stillEnd]
      exact (turnAt v 0).symm
    · rw [← Category.assoc,k₁,src,ev]
      exact s.trans (turnAt v 1).symm
  have u (i : Fin 2) : k ≫ act (evalAt C 1 i) = (T ◁ ∂Δ[1].ι) ≫ still (f ≫ evalAt C 1 i) := by
    apply both_ext
    · rw [← Category.assoc,k₀,stillPost,← Category.assoc,stillPre,← Category.assoc]
      exact congrArg still (congrArg (· ≫ evalAt C 1 i) (turnAt v 0).symm)
    · rw [← Category.assoc,k₁,fixedEnds,s,← Category.assoc,stillPre,← Category.assoc]
      exact congrArg still (congrArg (· ≫ evalAt C 1 i) (turnAt v 1).symm)
  have d : (S.ι ▷ (∂Δ[1] : SSet)) ≫ k = ((S : SSet) ◁ ∂Δ[1].ι) ≫ still ((S.ι ▷ Δ[1]) ≫ f) := by
    have p (i : Fin 2) : ins _ i ≫ (S.ι ▷ (∂Δ[1] : SSet)) = S.ι ≫ ins _ i := by
      ext m z <;> rfl
    have t (i : Fin 2) : (ins (S : SSet) i ≫ ((S : SSet) ◁ ∂Δ[1].ι)) ≫ (S.ι ▷ Δ[1]) ≫ f =
        S.ι ≫ v ≫ act (evalAt C 1 i) := by
      rw [← turnAt,← Category.assoc,← Category.assoc]
      congr 1
    apply both_ext
    · rw [← Category.assoc,p,Category.assoc,k₀,← Category.assoc,stillPre (ins _ 0 ≫ _),t,stillPre]
    · rw [← Category.assoc,p,Category.assoc,k₁,← Category.assoc (ins _ 1),stillPre (ins _ 1 ≫ _),t,← Category.assoc,l,
        Category.assoc,stillPost,s,stillPre]
  obtain ⟨g,r,t,e,a⟩ := push_adjust S ∂Δ[1] f k b u d
  obtain ⟨w,rfl⟩ := turn_onto g
  have j (i : Fin 2) : w ≫ evalAt _ 1 i = v ≫ evalAt _ 1 i := by
    apply uncurry_injective
    apply (cancel_epi (β_ T Δ[1]).hom).mp
    rw [← turn_end,← turn_end]
    fin_cases i
    · exact r
    · exact t
  refine ⟨w,j 0,j 1,?_,?_,turn_inj ?_⟩
  · have z := congrArg (ins T 0 ≫ ·) a
    rw [← Category.assoc,← Category.assoc,k₀,tgt,stillEnd] at z
    exact (turnAt w 0).symm.trans z
  · have z := congrArg (ins T 1 ≫ ·) a
    rw [← Category.assoc,← Category.assoc,k₁,tgt,ev] at z
    exact (turnAt w 1).symm.trans z
  · rw [turn_pre,turn_pre];exact e
open MotRelationsCells (named_src named_tgt)
open MotRelationsCells.Classes (read_square)
abbrev label {a b : Vertex C} (e : Edge a b) := Named (SSet.yonedaEquiv.symm e.edge)
lemma start {a b : Vertex C} (e : Edge a b) : (src C).app _ (label e) = a :=
  (named_src _).trans e.src_eq
lemma finish {a b : Vertex C} (e : Edge a b) : (tgt C).app _ (label e) = b :=
  (named_tgt _).trans e.tgt_eq

lemma extendLeft [C.Quasicategory] {a b c d : Vertex C}
    (e : Edge a b) (r : Edge c d) (he : Good e.edge) (S : T.Subcomplex)
    (u : (S : SSet) ⟶ Arr (Arr C)) (f : T ⟶ Arr C)
    (s : u ≫ src _ = SSet.const (label e)) (t : u ≫ tgt _ = SSet.const (label r))
    (fs : f ≫ src C = SSet.const a) (ft : f ≫ tgt C = SSet.const c)
    (l : u ≫ act (src C) = S.ι ≫ f) :
    ∃ v : T ⟶ Arr (Arr C), v ≫ src _ = SSet.const (label e) ∧
      v ≫ tgt _ = SSet.const (label r) ∧ v ≫ act (src C) = f ∧ S.ι ≫ v = u := by
  let i := sideMap 0 (start e) (start r)
  have h : Kan.Trivial i := side_source _ _ (equiv_of_good _ (by rw [label,raw_named];exact he))
  have := h S.ι (by change Mono _;infer_instance)
  have sq : CommSq (restrictTo u s t) S.ι i (restrictTo f fs ft) := by
    constructor
    apply mapExt
    rw [Category.assoc,Category.assoc,show i ≫ forgetEndpoints _ _ = _ from side_forget 0 (start e) (start r),
      ← Category.assoc]
    exact l
  refine ⟨sq.lift ≫ forgetEndpoints _ _,(mem sq.lift).1,(mem sq.lift).2,?_,?_⟩
  · rw [Category.assoc,src,← side_forget 0 (start e) (start r),← Category.assoc]
    exact congrArg (· ≫ forgetEndpoints _ _) sq.fac_right
  · rw [← Category.assoc,sq.fac_left];rfl

lemma restrict_class {a b : Vertex C} (f : T ⟶ Arr C)
    (s : f ≫ src C = SSet.const a) (t : f ≫ tgt C = SSet.const b)
    (z : Vertex T) : (asEdge ((restrictTo f s t).app _ z)).edge =
      readSimplex (SSet.const z ≫ f) := by
  change readSimplex (SSet.const ((restrictTo f s t).app _ z) ≫ forgetEndpoints a b) = _
  rw [← const_comp,Category.assoc];rfl

lemma rightSide [C.Quasicategory] {X : SSet.{v}} {x y : Vertex X} (j k : X ⟶ C)
    (e : Edge (j.app _ x) (k.app _ x)) (r : Edge (j.app _ y) (k.app _ y))
    (n : ∀ f : Edge x y, homMk (f.map j) ≫ homMk r = homMk e ≫ homMk (f.map k))
    (he : Good e.edge)
    (v : T ⟶ Arr (Arr C)) (f : T ⟶ Arr X)
    (s : v ≫ src _ = SSet.const (label e)) (t : v ≫ tgt _ = SSet.const (label r))
    (fs : f ≫ src X = SSet.const x) (ft : f ≫ tgt X = SSet.const y)
    (l : v ≫ act (src C) = f ≫ act j) (z : Vertex T) :
    π₀.mk ((restrictTo v s t ≫ sideMap 1 (finish e) (finish r)).app _ z) =
    π₀.mk ((restrictTo f fs ft ≫ MotRelationsCells.Transport.onMaps k x y).app _ z) := by
  let m := restrictTo v s t ≫ sideMap 1 (finish e) (finish r)
  let d := asEdge ((restrictTo f fs ft).app _ z)
  have h : homMk e ≫ homMk (asEdge (m.app _ z)) = homMk (d.map j) ≫ homMk r := by
    apply read_square (SSet.const z ≫ v)
    · rw [Category.assoc,s,comp_const];exact raw_named _
    · change readSimplex ((SSet.const z ≫ v) ≫ act (tgt C)) = readSimplex (SSet.const (m.app _ z) ≫ forgetEndpoints _ _)
      have hm : m ≫ forgetEndpoints _ _ = v ≫ act (tgt C) := by
        unfold m;rw [Category.assoc,side_forget];rfl
      rw [← const_comp,Category.assoc _ m,hm,Category.assoc]
    · rw [Category.assoc,l,← Category.assoc]
      exact (readAct _ j).trans (congrArg (j.app _) (restrict_class _ fs ft z).symm)
    · rw [Category.assoc,t,comp_const];exact raw_named _
  have := (good_iff e).mp he
  apply toHom_inj
  refine ((cancel_epi (homMk e)).mp (h.trans (n d))).trans ?_
  exact (MotRelations.Classes.toHom_map k (π₀.mk ((restrictTo f fs ft).app _ z))).symm

lemma extendSquare {D : Type v} [Category.{u} D] {A R : SSet.{max u v}} [A.Quasicategory]
    {x y : Vertex (nerve D)} (j k : nerve D ⟶ A) (hk : fullyFaithful k)
    (e : Edge (j.app _ x) (k.app _ x)) (r : Edge (j.app _ y) (k.app _ y))
    (n : ∀ f : Edge x y, homMk (f.map j) ≫ homMk r = homMk e ≫ homMk (f.map k))
    (he : Good e.edge) (S : R.Subcomplex) (a : (S : SSet) ⟶ Arr (Arr A))
    (f : R ⟶ Arr (nerve D))
    (s : a ≫ src _ = SSet.const (label e)) (t : a ≫ tgt _ = SSet.const (label r))
    (fs : f ≫ src _ = SSet.const x) (ft : f ≫ tgt _ = SSet.const y)
    (l : a ≫ act (src A) = (S.ι ≫ f) ≫ act j) (b : a ≫ act (tgt A) = (S.ι ≫ f) ≫ act k) :
    ∃ w : R ⟶ Arr (Arr A), w ≫ src _ = SSet.const (label e) ∧
      w ≫ tgt _ = SSet.const (label r) ∧ w ≫ act (src A) = f ≫ act j ∧
      w ≫ act (tgt A) = f ≫ act k ∧ S.ι ≫ w = a := by
  obtain ⟨v,p,q,d,m⟩ := extendLeft e r he S a (f ≫ act j) s t
    (by rw [src,ev,show f ≫ evalAt _ 1 0 = _ from fs,const_comp])
    (by rw [tgt,ev,show f ≫ evalAt _ 1 1 = _ from ft,const_comp])
    (l.trans (Category.assoc ..))
  let g := restrictTo v p q ≫ sideMap 1 (finish e) (finish r)
  let i := restrictTo f fs ft ≫ onMaps k x y
  have hg : g ≫ forgetEndpoints _ _ = v ≫ act (tgt A) := by
    unfold g; rw [Category.assoc,side_forget];rfl
  have hi : i ≫ forgetEndpoints _ _ = f ≫ act k := by
    unfold i; rw [Category.assoc,onMaps_forget];rfl
  have u : S.ι ≫ g = S.ι ≫ i := by
    apply mapExt
    rw [Category.assoc S.ι g,Category.assoc S.ι i,hg,hi,← Category.assoc,m,b,Category.assoc]
  obtain ⟨o,_,ho⟩ := hk x y
  have := mappingKan (k.app _ x) (k.app _ y)
  obtain ⟨h,h₀,h₁,h₂⟩ := Disc.relative o ho S g i u (rightSide j k e r n he v f p q fs ft d)
  obtain ⟨w,w₀,w₁,w₂,w₃,w₄⟩ := changeRight S v h (by rw [h₀,hg]) (by rw [h₀,h₂])
  rw [h₁,hi] at w₃
  exact ⟨w,w₀.trans p,w₁.trans q,w₂.trans d,w₃,w₄.trans m⟩
section
variable {D : Type v} [Category.{u} D] {A : SSet.{max u v}} [A.Quasicategory]
    {j k : nerve D ⟶ A}
abbrev projection (j k : nerve D ⟶ A) := MappingUniversal.base j k
def point {x : Vertex (nerve D)} (e : Edge (j.app _ x) (k.app _ x)) : Vertex (paths j k) :=
  ⟨(x,label e),Prod.ext (start e).symm (finish e).symm⟩

lemma liftLocal (hk : fullyFaithful k) {x y : Vertex (nerve D)}
    (e : Edge (j.app _ x) (k.app _ x)) (r : Edge (j.app _ y) (k.app _ y))
    (n : ∀ f : Edge x y, homMk (f.map j) ≫ homMk r = homMk e ≫ homMk (f.map k))
    (he : Good e.edge) : Border.Local (projection j k) (point e) (point r) := by
  intro R S a b s t fs ft l
  let u := a ≫ act (leg j k)
  have p : u ≫ src _ = SSet.const (label e) := by
    unfold u;rw [src,ev,show a ≫ evalAt _ 1 0 = _ from s,const_comp];rfl
  have q : u ≫ tgt _ = SSet.const (label r) := by
    unfold u;rw [tgt,ev,show a ≫ evalAt _ 1 1 = _ from t,const_comp];rfl
  obtain ⟨w,w₀,w₁,w₂,w₃,w₄⟩ := extendSquare j k hk e r n he S u b p q fs ft
    ((arrSides a).1.trans (congrArg (· ≫ act j) l)) ((arrSides a).2.trans (congrArg (· ≫ act k) l))
  obtain ⟨d,db,dw⟩ := bundle b w w₂ w₃
  refine ⟨d,over_ext ?_ ?_,over_ext ?_ ?_,arrExt ?_ ?_,db⟩
  · change (d ≫ src _) ≫ projection j k = _
    erw [src,← ev,db,const_comp];exact fs
  · change (d ≫ src _) ≫ leg j k = _
    erw [src,← ev,dw,const_comp];exact w₀
  · change (d ≫ tgt _) ≫ projection j k = _
    erw [tgt,← ev,db,const_comp];exact ft
  · change (d ≫ tgt _) ≫ leg j k = _
    erw [tgt,← ev,dw,const_comp];exact w₁
  · rw [Category.assoc,db];exact l.symm
  · rw [Category.assoc,dw];exact w₄

/-- Lift naturality in the homotopy category to a coherent transformation by extending families of squares relative to their boundaries. -/
theorem promote (hk : fullyFaithful k)
    (e : ∀ x : Vertex (nerve D), Edge (j.app _ x) (k.app _ x)) (w : ∀ x, Good (e x).edge)
    (n : ∀ {x y : Vertex (nerve D)} (f : Edge x y),
      homMk (f.map j) ≫ homMk (e y) = homMk (e x) ≫ homMk (f.map k)) :
    NaturallyEquivalent j k := by
  have := pathsQuasi j k
  have := endsInner A
  have : InnerFibration (projection j k) := Dec.baseInner (ends j k) _
  obtain ⟨d,b,h⟩ := sectionOfLocal (projection j k) (𝟙 (nerve D)) (fun x => point (e x))
    (fun _ => rfl) (fun x y => liftLocal hk _ _ (fun f => n f) (w x))
  let u := d ≫ leg j k
  have l : u ≫ src _ = j := (endsOf d).1.trans
    ((congrArg (· ≫ j) b).trans (Category.id_comp _))
  have r : u ≫ tgt _ = k := (endsOf d).2.trans
    ((congrArg (· ≫ k) b).trans (Category.id_comp _))
  have z (i : Fin 2) (p : nerve D ⟶ A) (s : u ≫ evalAt _ 1 i.rev = p) :
      (Mapping (nerve D) A).δ i ((Pointwise.flip _ _ 1).symm u) = Named p := by
    apply (Pointwise.flip _ _ 0).injective
    rw [flip_ends,flipVertex,← Category.assoc,s]
  let g : Edge (Named j) (Named k) := ⟨_,z 1 j l,z 0 k r⟩
  have good : Good g.edge := by
    apply Pointwise.detect
    intro x
    change Good ((MappingCore.evaluate A x).app _ ((Pointwise.flip _ _ 1).symm u))
    rw [eval_flip]
    change Good (rawEdge ((leg j k).app _ (d.app _ x)))
    rw [h]
    change Good (rawEdge (label (e x)))
    rw [label,raw_named];exact w x
  have := (good_iff g).mp good
  exact ⟨asIso (homMk g)⟩
end
end Lift
/-- Both models supply their own Yoneda witnesses. No separate existence premise is required. -/
theorem transfer_conditional : Expected.transfer.{u} := by
  intro k inst M N d a b
  have := MotMappingCore.spaces.{u}.1
  have := MotMappingCore.exponentials.{u+1}.2 (B k).op Spaces.{u}
  obtain ⟨e,w,n⟩ := Ho.natural M.j N.j M.yoneda N.yoneda
  exact transferOfYoneda M N (Lift.promote N.faithful e w n) d a b
end GeoVolumeTwo.MotStableModel

universe v8_closure_c8b08bd9c165f653_u0
theorem _root_.«GeoVolumeTwo».«MotStableModel».«transfer» : _root_.«GeoVolumeTwo».«MotStableModel».«Expected».«transfer».{v8_closure_c8b08bd9c165f653_u0} :=
  @_root_.«GeoVolumeTwo».«MotStableModel».«transfer_conditional».{v8_closure_c8b08bd9c165f653_u0}
