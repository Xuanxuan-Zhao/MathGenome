import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotFilteredUniversalFactor
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMapping

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotFilteredUniversalFactor
open GeoVolumeTwo.Mot Mot.MappingCore Mot.MappingUniversal
open MotMappingCore Pointwise Comparison SSet MotMappingPointwise Border Square
variable {A C B J : SSet.{u}}

lemma degStart (e : B ⟶ Arr C) :
    deg 0 e ≫ edgeRestriction C 2 = still (e ≫ src C) := by
  have w : stdSimplex.δ 2 ≫ stdSimplex.σ.{u} (0 : Fin 2) =
      SSet.const (stdSimplex.const 1 0 _) := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.objEquiv.injective
    decide
  apply uncurry_injective
  rw [degFace,w,still,uncurry_curry]
  change (snd Δ[1] B ≫ atEnd 0 B) ≫ uncurry e = _
  rw [Category.assoc,end_uncurry]

lemma middle (w : B ⟶ Tri C) :
    w ≫ evalAt C 2 1 = (w ≫ edgeRestriction C 2) ≫ tgt C := by
  rw [tgt,← end_uncurry,edgeRestriction,uncurry_pre_app,← Category.assoc]
  have h : atEnd 1 B ≫ (stdSimplex.δ 2 ▷ B) =
      (λ_ B).inv ≫ (atVertex 2 1 ▷ B) := by
    change ((λ_ B).inv ≫ (atVertex 1 1 ▷ B)) ≫ _ = _
    rw [Category.assoc,← comp_whiskerRight]
    have k : atVertex 1 1 ≫ stdSimplex.δ.{u} 2 = atVertex 2 1 := by
      rw [atVertex,SSet.const_comp]
      congr 1
    rw [k]
  have g := uncurry_natural_left w (𝟙 (Mapping Δ[2] C))
  rw [Category.comp_id] at g
  erw [h,g,← Category.assoc]

lemma fromSquare [A.Quasicategory] (z : B ⟶ Arr (Arr A)) (P R : B ⟶ A)
    (l : z ≫ act (src A) = still P)
    (s : (z ≫ src _) ≫ src A = P) (t : (z ≫ src _) ≫ tgt A = R) :
    ∃ W : B ⟶ Tri A, W ≫ evalAt A 2 1 = R ∧ W ≫ edgeRestriction A 1 = z ≫ tgt _ := by
  obtain ⟨w,h,_,k,_⟩ := rectify (⊥ : B.Subcomplex).ι 0 (tri z 0) (tri z 1)
    ((⊥ : B.Subcomplex).ι ≫ tri z 0) (seam z)
    (by change tri z 1 ≫ edgeRestriction A 2 = deg 0 (tri z 0 ≫ edgeRestriction A 2) ≫ edgeRestriction A 2
        rw [left,l,degStart,bottom,s]) rfl (Subcomplex.isInitialBot.hom_ext _ _)
  change w ≫ edgeRestriction A 2 = tri z 0 ≫ edgeRestriction A 2 at h
  exact ⟨w,by rw [middle,h,bottom,t],k.trans (top z)⟩

/-- Regard a triangle as a morphism of cocones over a fixed base. -/
lemma pathOfTriangle (D : A ⟶ C) (a : B ⟶ Tri C) (x : B ⟶ Arr A)
    (k : a ≫ edgeRestriction C 0 = x ≫ act D) :
    ∃ e : B ⟶ Arr (Frame 0 D),
      e ≫ act Frame.proj = still ((a ≫ edgeRestriction C 2) ≫ src C) ∧
      e ≫ act Frame.tip = x ∧
      (e ≫ src _) ≫ Frame.line = a ≫ edgeRestriction C 2 ∧
      (e ≫ tgt _) ≫ Frame.line = a ≫ edgeRestriction C 1 := by
  let d := a ≫ edgeRestriction C 1
  obtain ⟨w,h₀,h₁⟩ := Square.glue a (deg 0 d) (degId 0 d 1 (.inr rfl)).symm
  obtain ⟨e,u,v,q⟩ := Frame.arrowMake 0 D _ x w
    (show w ≫ act (src C) = still ((a ≫ edgeRestriction C 2) ≫ src C) by
      rw [← left,h₁,degStart,← (faceEnds a).1])
    (show w ≫ act (tgt C) = x ≫ act D by rw [← right,h₀,k])
  refine ⟨e,u,v,?_,?_⟩
  · rw [src,← ev,q,← bottom,h₀]
  · rw [tgt,← ev,q,← top,h₁]
    exact degId 0 d 0 (.inl rfl)

lemma compare [A.Quasicategory] [C.Quasicategory] (D : A ⟶ C)
    (f : B ⟶ Frame 0 D) (hf : ∀ x : Vertex B, Universal 0 (Frame.pin (f.app _ x)))
    (e b : B ⟶ Arr (Frame 0 D))
    (he : e ≫ act Frame.proj = still (f ≫ Frame.proj))
    (hs : b ≫ src _ = f) (ht : b ≫ tgt _ = e ≫ tgt _)
    (hb : b ≫ act Frame.proj = still (f ≫ Frame.proj)) :
    ∃ z : B ⟶ Arr (Arr A), z ≫ act (src A) = still (f ≫ Frame.tip) ∧
      (z ≫ src _) ≫ src A = f ≫ Frame.tip ∧
      (z ≫ src _) ≫ tgt A = (e ≫ src _) ≫ Frame.tip ∧
      z ≫ tgt _ = b ≫ act Frame.tip := by
  let p := Frame.proj (i := 0) (g := D)
  have : InnerFibration p := Frame.inner _ _
  let F := snd Δ[1] B ≫ f
  have eq : F ≫ p = uncurry e ≫ p := by
    rw [← uncurry_natural_right]
    change _ = uncurry (e ≫ act Frame.proj)
    rw [he,still,uncurry_curry,Category.assoc]
  have loc (x y : Vertex (Δ[1] ⊗ B)) : Local p (F.app _ x) ((uncurry e).app _ y) :=
    Frame.localOfUniversal _ _ (hf ((snd Δ[1] B).app _ x))
  have : Mono (atEnd 1 B) := by
    apply mono_of_mono_fac (show atEnd 1 B ≫ snd _ _ = 𝟙 B from rfl)
  obtain ⟨v,l,r,_,m⟩ := relArrow p F (uncurry e) eq loc (atEnd 1 B) b
    hs (ht.trans (end_uncurry e 1).symm) (by rw [stillPre]; exact hb)
  let z := curry (v ≫ act Frame.tip)
  have ends (i : Fin 2) : z ≫ evalAt _ 1 i = (atEnd i B ≫ v) ≫ act Frame.tip := by
    unfold z
    rw [← end_uncurry,uncurry_curry,Category.assoc]
  unfold src at l
  unfold tgt at r
  refine ⟨z,?_,?_,?_,by rw [tgt,ends,m]⟩
  · apply uncurry_injective
    unfold z
    rw [act,uncurry_natural_right,uncurry_curry,src,ev,l,still,uncurry_curry]
    exact Category.assoc _ _ _
  · rw [src,ends,src,ev,Category.assoc (atEnd 0 B) v,l]
    rfl
  · rw [src,ends,tgt,ev,Category.assoc (atEnd 0 B) v,r,end_uncurry]

lemma allNamed (x : Vertex (Mapping J A)) : ∃ f : J ⟶ A, Named f = x := by
  let p := SSet.const (X := 𝟙_ SSet) x
  refine ⟨(ρ_ J).inv ≫ uncurry p,?_⟩
  rw [Named,name,← Category.assoc,Iso.hom_inv_id,Category.id_comp,curry_uncurry]
  exact constVertex _ _

lemma pinUniversal (P : Mapping J A ⟶ A) (H : Mapping J A ⟶ Arr (Mapping J A))
    (f : Mapping J A ⟶ Frame 0 (diagonal J A))
    (p : f ≫ Frame.proj = 𝟙 _) (q : f ≫ Frame.tip = P) (r : f ≫ Frame.line = H)
    (h : ∀ g : J ⟶ A, ∃ c, IsColimit g c ∧ apex g c = P.app _ (Named g) ∧
      c.val.2 = H.app _ (Named g)) (x : Vertex (Mapping J A)) :
    Universal 0 (Frame.pin (f.app _ x)) := by
  obtain ⟨g,rfl⟩ := allNamed x
  obtain ⟨c,hc,h₁,h₂⟩ := h g
  let a := f.app _ (Named g)
  have m : SSet.const (X := A) (Frame.proj.app _ a) = fixedDiagram g := by
    change SSet.const ((f ≫ Frame.proj).app _ (Named g)) = _
    rw [p]; exact constName _ _
  have aux (b : A ⟶ Mapping J A) (d : Vertex (Span 0 b (diagonal J A)))
      (e : SSet.const (Frame.proj.app _ a) = b)
      (l : d.val.1 = Frame.tip.app _ a) (t : d.val.2 = Frame.line.app _ a)
      (k : Universal 0 d) : Universal 0 (Frame.pin a) := by
    subst b
    rwa [show Frame.pin a = d from Subtype.ext (Prod.ext l.symm t.symm)]
  refine aux _ c m ?_ ?_ hc
  · change apex g c = (f ≫ Frame.tip).app _ (Named g)
    rwa [q]
  · change c.val.2 = (f ≫ Frame.line).app _ (Named g)
    rwa [r]

lemma assemble [A.Quasicategory] [C.Quasicategory]
    (D : A ⟶ C) [Mono D] (P R : C ⟶ A) (δ : A ⟶ Arr A) (sδ : δ ≫ src A = 𝟙 _)
    (L H : C ⟶ Arr C) (sl : L ≫ src C = 𝟙 _) (tl : L ≫ tgt C = R ≫ D)
    (sh : H ≫ src C = 𝟙 _) (th : H ≫ tgt C = P ≫ D)
    (nat : D ≫ L = δ ≫ act D)
    (f : C ⟶ Frame 0 D) (p : f ≫ Frame.proj = 𝟙 _) (q : f ≫ Frame.tip = P)
    (r : f ≫ Frame.line = H) (hf : ∀ x : Vertex C, Universal 0 (Frame.pin (f.app _ x))) :
    ∃ W : C ⟶ Tri A, W ≫ evalAt A 2 1 = R ∧ W ≫ edgeRestriction A 1 = P ≫ δ := by
  let w := H ≫ act L
  have m : tri w 0 ≫ edgeRestriction C 2 = L := by
    unfold w
    rw [bottom,src,ev]
    rw [show H ≫ evalAt _ 1 0 = 𝟙 _ from sh,Category.id_comp]
  have n : tri w 1 ≫ edgeRestriction C 2 = H := by
    unfold w
    rw [left,actComp,sl,act,CategoryTheory.Functor.map_id,Category.comp_id]
  obtain ⟨e,u,v,l,t⟩ := pathOfTriangle D (tri w 0) (H ≫ act R)
    (by unfold w; rw [right,actComp,tl,actComp])
  obtain ⟨b,i,j,k,o⟩ := pathOfTriangle D (tri w 1) (P ≫ δ)
    (by unfold w; rw [top,tgt,ev,show H ≫ evalAt _ 1 1 = P ≫ D from th,Category.assoc,nat,Category.assoc])
  rw [m,sl,← p] at u
  rw [n,sh,← p] at i
  have bs : b ≫ src _ = f := by
    apply Frame.ext
    · rw [src,← ev,i,stillEnd]
    · rw [src,← ev,j,Category.assoc,q]
      rw [show δ ≫ evalAt _ 1 0 = 𝟙 _ from sδ,Category.comp_id]
    · rw [k,n,r]
  have bt : b ≫ tgt _ = e ≫ tgt _ := by
    apply Frame.ext
    · rw [tgt,← ev,← ev,i,u]
    · apply (cancel_mono D).mp
      rw [← (Frame.sides (b ≫ tgt _)).2,← (Frame.sides (e ≫ tgt _)).2,o,t,seam]
    · rw [o,t,seam]
  obtain ⟨z,zl,zs,zt,ze⟩ := compare D f hf e b u bs bt i
  rw [q] at zl zs
  rw [src,← ev e,v,ev,show H ≫ evalAt _ 1 0 = 𝟙 _ from sh,Category.id_comp] at zt
  obtain ⟨W,a,c⟩ := fromSquare z P R zl zs zt
  exact ⟨W,a,c.trans (ze.trans j)⟩

lemma diagonal_eval (j : Vertex J) (A : SSet.{u}) :
    diagonal J A ≫ Diagram.evaluate A j = 𝟙 A := by
  have h := uncurry_natural_left (diagonal J A) (𝟙 (Mapping J A))
  rw [Category.comp_id] at h
  have l : diagonal J A ≫ Diagram.evaluate A j =
      CartesianMonoidalCategory.lift (SSet.const j) (𝟙 A) ≫ uncurry (diagonal J A) := by
    rw [h]
    rfl
  rw [l,diagonal,uncurry_curry]
  rfl

theorem factor : Expected.{u} := by
  intro J _ hj A C D P R T δ sδ tδ L H sl tl sh th nat h
  obtain ⟨j⟩ := hj
  have : Mono D := mono_of_mono_fac (diagonal_eval j A)
  have : A.Quasicategory := MotMapping.spaces.1
  have : C.Quasicategory := MotMapping.exponentials.2 J A
  obtain ⟨f,p,q,r⟩ := Frame.make 0 D (𝟙 C) P H sh th
  exact assemble D P R δ sδ L H sl tl sh th nat f p q r (pinUniversal P H f p q r h)

end GeoVolumeTwo.MotFilteredUniversalFactor
