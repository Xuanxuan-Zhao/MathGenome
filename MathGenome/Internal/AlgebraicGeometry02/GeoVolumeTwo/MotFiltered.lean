import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotFiltered
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotKan
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingPointwise
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotFilteredTriangle
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotFilteredTransfer
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotFilteredLimits
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotFilteredCompactClosure

open CategoryTheory MonoidalCategory Limits
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotFiltered
open GeoVolumeTwo.Mot

namespace Strict
variable {I : Type u} [SmallCategory I] [IsFiltered I]
    {D : I ⥤ SSet.{u}} {c : Cocone D} (hc : Limits.IsColimit c)
    {A B : SSet.{u}} {i : I}

include hc

/-- Realize an extension of a finite test, keeping a previously chosen lift
of the restriction after applying one transition map. -/
lemma realize [A.Finite] [B.Finite] (p : A ⟶ B) (a : A ⟶ D.obj i)
    (b : B ⟶ c.pt) (h : a ≫ c.ι.app i = p ≫ b) :
    ∃ (j : I) (f : i ⟶ j) (d : B ⟶ D.obj j),
      p ≫ d = a ≫ D.map f ∧ d ≫ c.ι.app j = b := by
  obtain ⟨k,t,ht⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc b
  obtain ⟨j,f,g,w⟩ := IsFinitelyPresentable.exists_eq_of_isColimit hc a (p ≫ t)
    (by rw [Category.assoc,ht,h])
  exact ⟨j,f,t ≫ D.map g, by rw [← Category.assoc,w], by rw [Category.assoc,c.w,ht]⟩

lemma eventuallyEqual [A.Finite] (a b : A ⟶ D.obj i)
    (h : a ≫ c.ι.app i = b ≫ c.ι.app i) :
    ∃ (j : I) (f : i ⟶ j), a ≫ D.map f = b ≫ D.map f :=
  Limits.exists_eq_of_preservesColimit_coyoneda_self hc a b h

lemma kan (h : ∀ i, (D.obj i).KanComplex) : c.pt.KanComplex := by
  apply (HomotopicalAlgebra.isFibrant_iff _).2
  constructor
  rw [SSet.modelCategoryQuillen.fibrations_eq]
  intro _ _ _ hf
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨k⟩⟩ := hf
  refine ⟨fun {t _} _ => ?_⟩
  obtain ⟨j,a,ha⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc t
  have := h j
  obtain ⟨b,hb⟩ := SSet.KanComplex.hornFilling a
  exact ⟨⟨b ≫ c.ι.app j, by rw [← Category.assoc,← hb,ha], by subsingleton⟩⟩

lemma sphere {n : ℕ} (x : Vertex (D.obj i)) (a : sphereRep n ((c.ι.app i).app _ x)) :
    ∃ (j : I) (f : i ⟶ j) (b : sphereRep n ((D.map f).app _ x)),
      b.val ≫ c.ι.app j = a.val := by
  obtain ⟨j,f,b,e,w⟩ := realize hc ∂Δ[n].ι (SSet.const x) a.val
    (by rw [SSet.const_comp,a.property])
  exact ⟨j,f,⟨b, e.trans (SSet.const_comp _ _)⟩,w⟩

lemma descendPath {n : ℕ} {x : Vertex (D.obj i)} (a b : sphereRep n x)
    (H : Δ[n] ⊗ Δ[1] ⟶ c.pt) (h₀ : SSet.ι₀ ≫ H = a.val ≫ c.ι.app i)
    (h₁ : SSet.ι₁ ≫ H = b.val ≫ c.ι.app i)
    (h : (∂Δ[n].ι ▷ Δ[1]) ≫ H = SSet.const ((c.ι.app i).app _ x)) :
    ∃ (j : I) (f : i ⟶ j), relHomotopic (onRep (D.map f) a) (onRep (D.map f) b) := by
  obtain ⟨j,f,K,r,t⟩ := realize hc (∂Δ[n].ι ▷ Δ[1]) (SSet.const x) H
    (by rw [SSet.const_comp,h])
  obtain ⟨k,g,u⟩ := eventuallyEqual hc (SSet.ι₀ ≫ K) (a.val ≫ D.map f)
    (by rw [Category.assoc,t,Category.assoc,c.w,h₀])
  obtain ⟨l,q,v⟩ := eventuallyEqual hc ((SSet.ι₁ ≫ K) ≫ D.map g) (b.val ≫ D.map (f ≫ g))
    (by rw [Category.assoc,c.w,Category.assoc,t,Category.assoc,c.w,h₁])
  refine ⟨l,(f ≫ g) ≫ q,K ≫ D.map g ≫ D.map q,?_,?_,?_⟩
  · dsimp only [onRep]
    simp only [Functor.map_comp, Category.assoc] at u ⊢
    rw [← Category.assoc SSet.ι₀ K, ← Category.assoc, Category.assoc SSet.ι₀ K,u]
    simp
  · dsimp only [onRep]
    simpa only [Functor.map_comp,Category.assoc] using v
  · rw [← Category.assoc,r,← Category.assoc]
    simp only [SSet.const_comp,Functor.map_comp,NatTrans.comp_app,ConcreteCategory.comp_apply]

omit hc [IsFiltered I] in
lemma further {n : ℕ} {x : Vertex (D.obj i)} {a b : sphereRep n x}
    {j k : I} {f : i ⟶ j} (g : j ⟶ k)
    (h : Quot.mk relHomotopic (onRep (D.map f) a) = Quot.mk _ (onRep (D.map f) b)) :
    Quot.mk relHomotopic (onRep (D.map (f ≫ g)) a) =
      Quot.mk _ (onRep (D.map (f ≫ g)) b) := by
  rw [D.map_comp]
  have w := congrArg (onGroup (D.map g) n ((D.map f).app _ x)) h
  have E (z : sphereRep n x) :
      onRep (D.map f ≫ D.map g) z = onRep (D.map g) (onRep (D.map f) z) :=
    Subtype.ext (Category.assoc _ _ _).symm
  rw [E,E]
  exact w

lemma descendChain {n : ℕ} {y : Vertex c.pt} {a b : sphereRep n y}
    (r : Relation.EqvGen relHomotopic a b) :
    ∀ (i : I) (x : Vertex (D.obj i)), (c.ι.app i).app _ x = y →
      ∀ (d e : sphereRep n x), d.val ≫ c.ι.app i = a.val → e.val ≫ c.ι.app i = b.val →
      ∃ (j : I) (f : i ⟶ j), Quot.mk relHomotopic (onRep (D.map f) d) =
        Quot.mk _ (onRep (D.map f) e) := by
  induction r with
  | rel a b r =>
    intro i x hx d e hd he
    obtain ⟨H,h₀,h₁,h⟩ := r
    obtain ⟨j,f,w⟩ := descendPath hc d e H (h₀.trans hd.symm) (h₁.trans he.symm)
      (by rw [hx,h])
    exact ⟨j,f,Quot.sound w⟩
  | refl a =>
    intro i x hx d e hd he
    obtain ⟨j,f,w⟩ := eventuallyEqual hc d.val e.val (hd.trans he.symm)
    exact ⟨j,f,congrArg (Quot.mk _) (Subtype.ext w)⟩
  | symm _ _ _ ih =>
    intro i x hx d e hd he
    obtain ⟨j,f,w⟩ := ih i x hx e d he hd
    exact ⟨j,f,w.symm⟩
  | trans a b z _ _ ih ik =>
    intro i x hx d e hd he
    subst y
    obtain ⟨j,f,m,hm⟩ := sphere hc x b
    have w : (c.ι.app j).app _ ((D.map f).app _ x) = (c.ι.app i).app _ x :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (c.w f) _) x
    obtain ⟨k,g,u⟩ := ih j _ w (onRep (D.map f) d) m
      (by dsimp only [onRep]; rw [Category.assoc,c.w,hd]) hm
    have v : (c.ι.app k).app _ ((D.map g).app _ ((D.map f).app _ x)) =
        (c.ι.app i).app _ x :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app (c.w g) _) _).trans w
    obtain ⟨l,q,t⟩ := ik k _ v (onRep (D.map g) m) (onRep (D.map g) (onRep (D.map f) e))
      (by dsimp only [onRep]; rw [Category.assoc,c.w,hm])
      (by dsimp only [onRep]; rw [Category.assoc,c.w,Category.assoc,c.w,he])
    refine ⟨l,f ≫ g ≫ q,?_⟩
    have h := further q u
    rw [D.map_comp g q] at h
    rw [D.map_comp,D.map_comp]
    simp only [onRep,Category.assoc] at h t ⊢
    exact h.trans t

theorem groupEquality {n : ℕ} {x : Vertex (D.obj i)} (a b : homotopyGroup n x)
    (h : onGroup (c.ι.app i) n x a = onGroup (c.ι.app i) n x b) :
    ∃ (j : I) (f : i ⟶ j), onGroup (D.map f) n x a = onGroup (D.map f) n x b := by
  induction a using Quot.inductionOn with | _ a =>
    induction b using Quot.inductionOn with | _ b =>
      exact descendChain hc (a := onRep (c.ι.app i) a) (b := onRep (c.ι.app i) b)
        (Quot.eq.mp h) i x rfl a b rfl rfl

theorem componentEquality (a b : SSet.π₀ (D.obj i))
    (h : SSet.mapπ₀ (c.ι.app i) a = SSet.mapπ₀ (c.ι.app i) b) :
    ∃ (j : I) (f : i ⟶ j), SSet.mapπ₀ (D.map f) a = SSet.mapπ₀ (D.map f) b := by
  obtain ⟨x,rfl⟩ := SSet.π₀.mk_surjective a
  obtain ⟨y,rfl⟩ := SSet.π₀.mk_surjective b
  have nat {Y : SSet.{u}} (p : D.obj i ⟶ Y) (z : Vertex (D.obj i)) :
      onGroup p 0 x (MotKan.pointClass x z) = MotKan.pointClass (p.app _ x) (p.app _ z) :=
    congrArg (Quot.mk _) (Subtype.ext (SSet.const_comp _ _))
  obtain ⟨j,f,w⟩ := groupEquality hc (MotKan.pointClass x x) (MotKan.pointClass x y)
    (by rw [nat,nat,MotKan.point_eq]; exact h)
  rw [nat,nat,MotKan.point_eq] at w
  exact ⟨j,f,w⟩

theorem components (a : SSet.π₀ c.pt) :
    ∃ (i : I) (x : SSet.π₀ (D.obj i)), SSet.mapπ₀ (c.ι.app i) x = a := by
  obtain ⟨x,rfl⟩ := SSet.π₀.mk_surjective a
  obtain ⟨i,b,hb⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc
    (SSet.const (X := Δ[0]) x)
  refine ⟨i,SSet.π₀.mk (SSet.yonedaEquiv b),?_⟩
  rw [SSet.mapπ₀_mk,← SSet.yonedaEquiv_comp,hb,SSet.yonedaEquiv_const]

omit hc
open SSet
lemma finiteCell {X : SSet.{u}} (s : X.N) : SSet.Finite s.subcomplex := by
  change SSet.Finite (Subcomplex.ofSimplex s.simplex)
  have h := Subcomplex.range_eq_ofSimplex (SSet.yonedaEquiv.symm s.simplex)
  rw [Equiv.apply_symm_apply] at h
  rw [← h]
  infer_instance

lemma covers {X : SSet.{u}} {n : SimplexCategoryᵒᵖ} (x : X.obj n) :
    ∃ s : X.N, x ∈ s.subcomplex.obj n := by
  have h : x ∈ (⨆ s : X.N, s.subcomplex).obj n := by
    rw [N.iSup_subcomplex_eq_top]
    trivial
  simpa using h

lemma cellExt {X Y : SSet.{u}} {f g : X ⟶ Y}
    (h : ∀ s : X.N, s.subcomplex.ι ≫ f = s.subcomplex.ι ≫ g) : f = g := by
  ext n x
  obtain ⟨s,hs⟩ := covers x
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h s) n) ⟨x,hs⟩

lemma glue {X Y : SSet.{u}} (p : ∀ s : X.N, (s.subcomplex : SSet) ⟶ Y)
    (h : ∀ s t : X.N, Subcomplex.homOfLE (inf_le_left : s.subcomplex ⊓ t.subcomplex ≤ _) ≫ p s =
      Subcomplex.homOfLE inf_le_right ≫ p t) :
    ∃ f : X ⟶ Y, ∀ s : X.N, s.subcomplex.ι ≫ f = p s := by
  let a (n : SimplexCategoryᵒᵖ) (x : X.obj n) := (covers x).choose
  let b (n : SimplexCategoryᵒᵖ) (x : X.obj n) := (p (a n x)).app n ⟨x,(covers x).choose_spec⟩
  have e (n : SimplexCategoryᵒᵖ) (x : X.obj n) (s : X.N) (hx : x ∈ s.subcomplex.obj n) :
      b n x = (p s).app n ⟨x,hx⟩ :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (h (a n x) s) n)
      ⟨x,(covers x).choose_spec,hx⟩
  refine ⟨{ app := fun n => ↾(b n), naturality := ?_ }, ?_⟩
  · intro n m f
    ext x
    obtain ⟨s,hx⟩ := covers x
    change b m (X.map f x) = Y.map f (b n x)
    rw [e _ _ s (s.subcomplex.map f hx),e _ x s hx]
    exact NatTrans.naturality_apply (p s) f ⟨x,hx⟩
  · intro s
    ext n x
    exact e n x.val s x.property

variable {κ : Cardinal.{u}} [hκ : Fact κ.IsRegular] [IsCardinalFiltered I κ]
include hc

lemma simultaneous {T : Type u} (ht : HasCardinalLT T κ)
    {Z : T → SSet.{u}} (hz : ∀ t, (Z t).Finite)
    (p q : ∀ t, Z t ⟶ D.obj i) (h : ∀ t, p t ≫ c.ι.app i = q t ≫ c.ι.app i) :
    ∃ (j : I) (f : i ⟶ j), ∀ t, p t ≫ D.map f = q t ≫ D.map f := by
  choose j f hf using fun t => eventuallyEqual hc (p t) (q t) (h t)
  obtain ⟨k,g,u,w⟩ := IsCardinalFiltered.wideSpan f ht
  refine ⟨k,u,fun t => ?_⟩
  rw [← w t, D.map_comp,← Category.assoc,hf,Category.assoc]

lemma smallEquality (ha : Filtered.Below κ A) (p q : A ⟶ D.obj i)
    (h : p ≫ c.ι.app i = q ≫ c.ι.app i) :
    ∃ (j : I) (f : i ⟶ j), p ≫ D.map f = q ≫ D.map f := by
  obtain ⟨j,f,w⟩ := simultaneous hc (T := A.N) ha (Z := fun s => s.subcomplex)
    finiteCell (fun s => s.subcomplex.ι ≫ p) (fun s => s.subcomplex.ι ≫ q)
    (fun s => by rw [Category.assoc,h,Category.assoc])
  exact ⟨j,f,cellExt fun s => by simpa only [Category.assoc] using w s⟩

theorem smallTest (ha : Filtered.Below κ A) (p : A ⟶ c.pt) :
    ∃ (j : I) (q : A ⟶ D.obj j), q ≫ c.ι.app j = p := by
  have ht : HasCardinalLT A.N κ := ha
  have := @finiteCell A
  choose i a e using fun s : A.N =>
    IsFinitelyPresentable.exists_hom_of_isColimit hc (s.subcomplex.ι ≫ p)
  obtain ⟨j,⟨f⟩⟩ := IsCardinalFiltered.exists_max i ht
  let b (s : A.N) := a s ≫ D.map (f s)
  have w (s : A.N) : b s ≫ c.ι.app j = s.subcomplex.ι ≫ p := by
    unfold b
    rw [Category.assoc,c.w,e]
  let Z (t : A.N × A.N) : SSet.{u} := (t.1.subcomplex ⊓ t.2.subcomplex : A.Subcomplex)
  let l (t : A.N × A.N) : Z t ⟶ t.1.subcomplex := Subcomplex.homOfLE inf_le_left
  let r (t : A.N × A.N) : Z t ⟶ t.2.subcomplex := Subcomplex.homOfLE inf_le_right
  have hz (t : A.N × A.N) : (Z t).Finite := SSet.finite_of_mono (l t)
  obtain ⟨k,g,u⟩ := simultaneous hc (hasCardinalLT_prod hκ.out.aleph0_le ht ht)
    hz (fun t => l t ≫ b t.1) (fun t => r t ≫ b t.2)
    (fun t => by rw [Category.assoc,w,Category.assoc,w]; rfl)
  obtain ⟨q,hq⟩ := glue (X := A) (fun s => b s ≫ D.map g)
    (fun s t => by simpa only [Category.assoc] using u (s,t))
  exact ⟨k,q,cellExt fun s => by rw [← Category.assoc,hq,Category.assoc,c.w,w]⟩

end Strict
namespace Strict
open MappingCore
variable {I : Type u} [SmallCategory I] [IsFiltered I]
  {X Y Z : I ⥤ SSet.{u}} {cx : Cocone X} {cy : Cocone Y} {cz : Cocone Z}
  (hx : Limits.IsColimit cx) (hy : Limits.IsColimit cy) (hz : Limits.IsColimit cz)
  (f : X ⟶ Z) (g : Y ⟶ Z) (p : cx.pt ⟶ cz.pt) (q : cy.pt ⟶ cz.pt)
  (hp : ∀ i, f.app i ≫ cz.ι.app i = cx.ι.app i ≫ p)
  (hq : ∀ i, g.app i ≫ cz.ι.app i = cy.ι.app i ≫ q)
  {T : SSet.{u}} [T.Finite]

include hx hy hz hp hq in
lemma spanTest (s : SpanData T p q) :
    ∃ (i : I) (t : SpanData T (f.app i) (g.app i)),
      t.val.1 ≫ cx.ι.app i = s.val.1 ∧ t.val.2.1 ≫ cy.ι.app i = s.val.2.1 ∧
      t.val.2.2 ≫ cz.ι.app i = s.val.2.2 := by
  obtain ⟨i,a,ha⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hx s.val.1
  obtain ⟨j,b,hb⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hy s.val.2.1
  let k := IsFiltered.max i j
  let A := a ≫ X.map (IsFiltered.leftToMax i j)
  let B := b ≫ Y.map (IsFiltered.rightToMax i j)
  have ea : A ≫ cx.ι.app k = s.val.1 := by unfold A k; rw [Category.assoc,cx.w,ha]
  have eb : B ≫ cy.ι.app k = s.val.2.1 := by unfold B k; rw [Category.assoc,cy.w,hb]
  obtain ⟨l,u,H,e,r⟩ := realize hz (atEnd 0 T) (A ≫ f.app k) s.val.2.2
    (by rw [Category.assoc,hp,← Category.assoc,ea,s.property.1])
  obtain ⟨m,v,w⟩ := eventuallyEqual hz (atEnd 1 T ≫ H) ((B ≫ g.app k) ≫ Z.map u)
    (by rw [Category.assoc,r,s.property.2,Category.assoc,cz.w,Category.assoc,hq,
            ← Category.assoc,eb])
  refine ⟨m,⟨(A ≫ X.map (u ≫ v), B ≫ Y.map (u ≫ v), H ≫ Z.map v),?_,?_⟩,?_,?_,?_⟩
  · change atEnd 0 T ≫ H ≫ Z.map v = (A ≫ X.map (u ≫ v)) ≫ f.app m
    rw [← Category.assoc,e,Category.assoc A (X.map _),f.naturality,Z.map_comp]
    simp only [Category.assoc,k]
  · change atEnd 1 T ≫ H ≫ Z.map v = (B ≫ Y.map (u ≫ v)) ≫ g.app m
    rw [← Category.assoc,w,Category.assoc B (Y.map _),g.naturality,Z.map_comp]
    simp only [Category.assoc,k]
  · exact (Category.assoc _ _ _).trans (by rw [cx.w,ea])
  · exact (Category.assoc _ _ _).trans (by rw [cy.w,eb])
  · exact (Category.assoc _ _ _).trans (by rw [cz.w,r])

include hx hy hz in
lemma spanEquality {i : I} (s t : SpanData T (f.app i) (g.app i))
    (a : s.val.1 ≫ cx.ι.app i = t.val.1 ≫ cx.ι.app i)
    (b : s.val.2.1 ≫ cy.ι.app i = t.val.2.1 ≫ cy.ι.app i)
    (d : s.val.2.2 ≫ cz.ι.app i = t.val.2.2 ≫ cz.ι.app i) :
    ∃ (j : I) (u : i ⟶ j), s.val.1 ≫ X.map u = t.val.1 ≫ X.map u ∧
      s.val.2.1 ≫ Y.map u = t.val.2.1 ≫ Y.map u ∧
      s.val.2.2 ≫ Z.map u = t.val.2.2 ≫ Z.map u := by
  obtain ⟨_,u,hu⟩ := eventuallyEqual hx _ _ a
  obtain ⟨_,v,hv⟩ := eventuallyEqual hy _ _ b
  obtain ⟨_,w,hw⟩ := eventuallyEqual hz _ _ d
  obtain ⟨_,r,l,e⟩ := IsFiltered.span u v
  obtain ⟨j,m,n,h⟩ := IsFiltered.span (u ≫ r) w
  refine ⟨j,(u ≫ r) ≫ m,?_,?_,?_⟩
  · rw [Category.assoc,X.map_comp,← Category.assoc,hu,Category.assoc]
  · rw [e,Category.assoc,Y.map_comp,← Category.assoc,hv,Category.assoc]
  · rw [h,Z.map_comp,← Category.assoc,hw,Category.assoc]

variable {κ : Cardinal.{u}} [Fact κ.IsRegular] [IsCardinalFiltered I κ]
    {R : Type u} (hR : HasCardinalLT R κ) {D : R → I ⥤ SSet.{u}}
    {c : ∀ r, Cocone (D r)} (hc : ∀ r, Limits.IsColimit (c r))

include hc hR in
lemma productTest (a : ∀ r, T ⟶ (c r).pt) :
    ∃ (i : I) (b : ∀ r, T ⟶ (D r).obj i), ∀ r, b r ≫ (c r).ι.app i = a r := by
  choose i p e using fun r => IsFinitelyPresentable.exists_hom_of_isColimit (hc r) (a r)
  obtain ⟨j,⟨u⟩⟩ := IsCardinalFiltered.exists_max i hR
  exact ⟨j,fun r => p r ≫ (D r).map (u r),fun r => by rw [Category.assoc,(c r).w,e]⟩

include hc hR in
lemma productEquality {i : I} (a b : ∀ r, T ⟶ (D r).obj i)
    (h : ∀ r, a r ≫ (c r).ι.app i = b r ≫ (c r).ι.app i) :
    ∃ (j : I) (u : i ⟶ j), ∀ r, a r ≫ (D r).map u = b r ≫ (D r).map u := by
  choose k f e using fun r => eventuallyEqual (hc r) _ _ (h r)
  obtain ⟨j,g,u,w⟩ := IsCardinalFiltered.wideSpan f hR
  exact ⟨j,u,fun r => by rw [← w r,Functor.map_comp,← Category.assoc,e,Category.assoc]⟩

end Strict
end GeoVolumeTwo.MotFiltered

namespace GeoVolumeTwo.MotFiltered
open GeoVolumeTwo.Mot MotMappingPointwise MotMappingCore SSet MonoidalClosed
open MotMappingPointwise.Border Mot.MappingUniversal
variable {J C : SSet.{u}}

lemma namedSurjective (y : Vertex (Mapping J C)) : ∃ f : J ⟶ C, Named f = y := by
  refine ⟨(ρ_ J).inv ≫ uncurry (SSet.const (X := 𝟙_ SSet) y),?_⟩
  unfold Named name
  rw [Iso.hom_inv_id_assoc,curry_uncurry]
  exact constVertex _ _

/-- Assemble the universal cocones using the relative extension property
of the projection from the category of all cocones to the diagram category. -/
theorem colimitFunctor [C.Quasicategory] (h : ∀ F : J ⟶ C, ∃ c, Mot.IsColimit F c) :
    ∃ P, Filtered.ColimitFunctor J C P := by
  have : (Mapping J C).Quasicategory := exponentials.2 _ _
  have : InnerFibration (Frame.proj (i := 0) (g := diagonal J C)) := Frame.inner _ _
  have choices (y : Vertex (Mapping J C)) :
      ∃ a : Vertex (Frame 0 (diagonal J C)), Frame.proj.app _ a = y ∧
        Universal 0 (Frame.pin a) := by
    apply Frame.chooseVertex
    obtain ⟨f,rfl⟩ := namedSurjective y
    rw [constName]
    exact h f
  choose v hv hu using choices
  have localV (x y : Vertex (Mapping J C)) : Local Frame.proj (v x) (v y) :=
    Frame.localOfUniversal _ _ (hu x)
  obtain ⟨b,s,t⟩ := sectionOfLocal Frame.proj (𝟙 (Mapping J C)) v hv localV
  refine ⟨b ≫ Frame.tip,b ≫ Frame.line,(Frame.sides b).1.trans s,(Frame.sides b).2,?_⟩
  intro f
  change ∃ c : Vertex (Span 0 (fixedDiagram f) (diagonal J C)), Universal 0 c ∧
    c.val.1 = Frame.tip.app _ (b.app _ (Named f)) ∧
    c.val.2 = Frame.line.app _ (b.app _ (Named f))
  have w : fixedDiagram f = SSet.const (X := C) (Frame.proj.app _ (b.app _ (Named f))) := by
    rw [t,hv,constName]; rfl
  rw [w]
  exact ⟨Frame.pin _,by rw [t]; exact hu _,rfl,rfl⟩

theorem spaceColimitFunctor (K : SSet.{u+1}) (hK : Small.{u} K.N) :
    ∃ P, Filtered.ColimitFunctor K Spaces.{u} P := by
  have := MotMappingCore.spaces.{u}.1
  exact colimitFunctor (MotMappingExistence.completeSpaces.2 K hK)

end GeoVolumeTwo.MotFiltered

namespace GeoVolumeTwo.MotFiltered
open GeoVolumeTwo.Mot MotMappingPointwise MotMappingCore SSet MonoidalClosed
open Mot.MappingUniversal Mot.MappingCore

lemma legSide {C J : SSet.{u}} {F : J ⟶ C} (c : Vertex (cocones F))
    (i : Fin 2) (g : J ⟶ C) (h : (evalAt _ 1 i).app _ c.val.2 = Named g) :
    atEnd i J ≫ uncurry (legs F c) = g := by
  let a := SSet.const (X := 𝟙_ SSet) c.val.2
  have w := (prismEnd g i a).mpr (by rw [end_uncurry]; unfold a; rw [const_comp,h])
  have r := congrArg ((ρ_ J).inv ≫ ·) w
  unfold legs
  rw [uncurry_curry,uncurry_natural_left]
  exact r

theorem generalLegs {J C : SSet.{u}} {F : J ⟶ C} (c : Vertex (cocones F)) :
    ∃ l : ∀ j : Vertex J, Edge (F.app _ j) (apex F c), ∀ j, (l j).edge = (uncurry (legs F c)).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), J.σ 0 j) := by
  have h : (evalAt _ 1 0).app _ c.val.2 = Named F := by
    have w : (evalAt _ 1 0).app _ c.val.2 = (fixedDiagram F).app _ c.val.1 :=
      (congrArg Prod.fst c.property).symm
    exact w
  have k : (evalAt _ 1 1).app _ c.val.2 = Named (SSet.const (X := J) (apex F c)) :=
    (show (evalAt _ 1 1).app _ c.val.2 = (diagonal J _).app _ c.val.1 from
      (congrArg Prod.snd c.property).symm).trans (diagonalNamed _ _)
  let a (j : Vertex J) := SSet.const (X := pt) j ≫ legs F c
  have e (j : Vertex J) (i : Fin 2) (g : J ⟶ C)
      (w : (evalAt _ 1 i).app _ c.val.2 = Named g) :
      C.δ i.rev (readSimplex (a j)) = g.app _ j := by
    apply readEnd
    unfold a
    rw [Category.assoc,← end_uncurry,legSide c i g w,const_comp]
  refine ⟨fun j => ⟨readSimplex (a j),e j 0 F h,(e j 1 _ k).trans (constVertex _ _)⟩,?_⟩
  intro j
  change readSimplex (a j) = _
  unfold readSimplex a
  rw [uncurry_natural_left]
  have hσ : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 := by decide
  change (uncurry (legs F c)).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), J.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op j) = _
  rw [hσ]; rfl

theorem coconeLegs {J : SSet.{u+1}} {F : J ⟶ Spaces.{u}} (c : Vertex (cocones F)) :
    ∃ l : ∀ j : Vertex J, Edge (F.app _ j) (apex F c), ∀ j, Filtered.Leg c j (l j) := by
  exact generalLegs c

end GeoVolumeTwo.MotFiltered

/-!
## Recovering the coherent coend from small pieces of the index

The weight used by the colimit construction identifies symbols by testing
against all Kan-valued cocones. Restriction of probes gives functoriality.
To descend equalities it is essential to prove the converse locality result.
-/
namespace GeoVolumeTwo.MotFiltered.Pieces
open GeoVolumeTwo.Mot MotMappingExistence MotMappingExistence.Crossing
open SSet Opposite Coend

variable {K L M : SSet.{u+1}} {F : K ⟶ Spaces.{u}} {X : Space.{u}}
  {n m : SimplexCategory} {a b : Index n} {s : Flag n m}

def push (p : L ⟶ K) (z : At L pt n) : At K pt n := (p.app _ z.1,z.2)

def restrict (p : L ⟶ K) (B : Bridge F (fixed K X) pt) :
    Bridge (p ≫ F) (fixed L X) pt where
  send z _ _ _ _ h i j := B.send (push p z) h i j
  nat z _ _ _ _ h i j _ f x := B.nat (push p z) h i j f x
  reindex z _ f _ _ _ _ h i j := by
    have e : push p (pull z f) = pull (push p z) f :=
      by refine Prod.ext ?_ rfl; exact NatTrans.naturality_apply p f.op z.1
    have w : ∀ (y : At K pt _) (u : time y _ = 0) (v : time y _ = 1),
        y = pull (push p z) f →
        HEq (B.send y h u v) (B.send (push p z) (admissible_image f h) i j) := by
      rintro _ _ _ rfl
      exact B.reindex _ _ _ _ _
    exact w _ i j e
  before z _ _ _ _ _ _ _ h g d r i j k x := B.before (push p z) h g d r i j k x
  after z _ _ _ _ _ _ _ h g d r i j k x := B.after (push p z) h g d r i j k x

def inclusion (F : K ⟶ Spaces.{u}) (p : L ⟶ K) : weight (p ≫ F) pt ⟶ weight F pt where
  app _ := ↾fun v => ⟨fun q => v.val ⟨q.1,restrict p q.2⟩,by
    obtain ⟨l,z,a,b,s,h,i,j,x,rfl⟩ := generated v
    exact ⟨⟨l,push p z,a,b,s,x,h,i,j⟩,rfl⟩⟩
  naturality := by intros; rfl

def down (F : K ⟶ Spaces.{u}) (h : Small.{u} K.N) (m : SimplexCategory) :
    Level F pt m ≃ (rawColimit F h).obj (op m) :=
  have : Small.{u} (Level F pt m) := smallWeight F pt h unitSmall (op m)
  equivShrink _

def token (F : K ⟶ Spaces.{u}) (h : Small.{u} K.N) (z : At K pt n)
    (w : Admissible a b s) (i : time z a = 0) (j : time z b = 1)
    (x : (obj F z a).val.obj (op m)) :=
  down F h m (gen z w i j x)

lemma tokens (h : Small.{u} K.N) (y : (rawColimit F h).obj (op m)) :
    ∃ (n : SimplexCategory) (z : At K pt n) (a b : Index n) (s : Flag n m)
      (w : Admissible a b s) (i : time z a = 0) (j : time z b = 1)
      (x : (obj F z a).val.obj (op m)), y = token F h z w i j x := by
  obtain ⟨v,rfl⟩ := (down F h m).surjective y
  obtain ⟨l,z,a,b,s,w,i,j,x,rfl⟩ := generated v
  exact ⟨l,z,a,b,s,w,i,j,x,rfl⟩

def move (F : K ⟶ Spaces.{u}) (h : Small.{u} K.N) (p : L ⟶ K) (l : Small.{u} L.N) :
    rawColimit (p ≫ F) l ⟶ rawColimit F h :=
  lowerMap ((shrinkIso (smallWeight (p ≫ F) pt l unitSmall)).hom ≫
    inclusion F p ≫ (shrinkIso (smallWeight F pt h unitSmall)).inv)

lemma move_token (h : Small.{u} K.N) (p : L ⟶ K) (l : Small.{u} L.N) (z : At L pt n)
    (w : Admissible a b s) (i : time z a = 0) (j : time z b = 1)
    (x : (obj (p ≫ F) z a).val.obj (op m)) :
    (move F h p l).app _ (token (p ≫ F) l z w i j x) = token F h (push p z) w i j x := by
  change down F h m ((inclusion F p).app _ ((down (p ≫ F) l m).symm (down (p ≫ F) l m (gen z w i j x)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

lemma read_token (h : Small.{u} K.N) (p : rawColimit F h ⟶ X.val) (z : At K pt n)
    (w : Admissible a b s) (i : time z a = 0) (j : time z b = 1)
    (x : (obj F z a).val.obj (op m)) :
    (coconeEquiv F h X p).send z w i j x = p.app _ (token F h z w i j x) := by
  rw [coconeEquiv_eq]
  rfl

variable {I : Type u} [Preorder I]

structure Cover (K : SSet.{u+1}) (I : Type u) [Preorder I] where
  U : I → K.Subcomplex
  mono : Monotone U
  small : ∀ i, Small.{u} (U i).toSSet.N
  mem : ∀ {n} (x : K.obj n), ∃ i, x ∈ (U i).obj n

namespace Cover
variable (A : Cover K I) (F : K ⟶ Spaces.{u})

abbrev part (i : I) := (A.U i).ι ≫ F

abbrev inc {i j : I} (f : i ⟶ j) : (A.U i : SSet) ⟶ A.U j :=
  Subcomplex.homOfLE (A.mono (leOfHom f))

def diagram : I ⥤ SSet.{u} where
  obj i := rawColimit (A.part F i) (A.small i)
  map {i j} f := move (A.part F j) (A.small j) (A.inc f) (A.small i)
  map_id i := by
    ext m y
    obtain ⟨l,z,a,b,s,w,i',j',x,rfl⟩ := tokens (F := A.part F i) (m := m.unop) (A.small i) y
    exact move_token (F := A.part F i) (A.small i) (A.inc (𝟙 i)) (A.small i) z w i' j' x
  map_comp {i j k} f g := by
    ext m y
    obtain ⟨l,z,a,b,s,w,i',j',x,rfl⟩ := tokens (F := A.part F i) (m := m.unop) (A.small i) y
    exact (move_token (F := A.part F k) (A.small k) (A.inc (f ≫ g)) (A.small i)
      z w i' j' x).trans ((congrArg ((move (A.part F k) (A.small k) (A.inc g) (A.small j)).app _)
        (move_token (F := A.part F j) (A.small j) (A.inc f) (A.small i) z w i' j' x)).trans
        (move_token (F := A.part F k) (A.small k) (A.inc g) (A.small j)
          (push (A.inc f) z) w i' j' x)).symm

def cocone (h : Small.{u} K.N) : Cocone (A.diagram F) where
  pt := rawColimit F h
  ι :=
    { app := fun i => move F h (A.U i).ι (A.small i)
      naturality := by
        intro i j f
        ext m y
        obtain ⟨l,z,a,b,s,w,i',j',x,rfl⟩ := tokens (F := A.part F i) (m := m.unop) (A.small i) y
        exact ((congrArg ((move F h (A.U j).ι (A.small j)).app _)
          (move_token (F := A.part F j) (A.small j) (A.inc f) (A.small i) z w i' j' x)).trans
          (move_token (F := F) h (A.U j).ι (A.small j) (push (A.inc f) z) w i' j' x)).trans
          (move_token (F := F) h (A.U i).ι (A.small i) z w i' j' x).symm }

def here (z : At K pt n) (i : I) (e : z.1 ∈ (A.U i).obj _) : At (A.U i) pt n :=
  (⟨z.1,e⟩,z.2)

lemma onto (h : Small.{u} K.N) (m : SimplexCategoryᵒᵖ) (y : (rawColimit F h).obj m) :
    ∃ (i : I) (x : ((A.diagram F).obj i).obj m), ((A.cocone F h).ι.app i).app m x = y := by
  obtain ⟨l,z,a,b,s,w,i,j,x,rfl⟩ := tokens (F := F) (m := m.unop) h y
  obtain ⟨r,e⟩ := A.mem z.1
  exact ⟨r,_,move_token (F := F) h (A.U r).ι (A.small r) (A.here z r e) w i j x⟩

variable {F} {A} (d : Cocone (A.diagram F)) (p : d.pt ⟶ X.val)

def probe (r : I) : Bridge (A.part F r) (fixed (A.U r) X) pt :=
  coconeEquiv _ (A.small r) X (d.ι.app r ≫ p)

lemma agree (z : At K pt n) (r t : I) (f : r ⟶ t)
    (e : z.1 ∈ (A.U r).obj _) (e' : z.1 ∈ (A.U t).obj _)
    (w : Admissible a b s) (i : time z a = 0) (j : time z b = 1)
    (x : (obj F z a).val.obj (op m)) :
    (probe d p r).send (A.here z r e) w i j x =
    (probe d p t).send (A.here z t e') w i j x := by
  unfold probe
  erw [read_token,read_token]
  have u := move_token (F := A.part F t) (A.small t) (A.inc f) (A.small r)
    (A.here z r e) w i j x
  have v := ConcreteCategory.congr_hom (NatTrans.congr_app
    (show (A.diagram F).map f ≫ d.ι.app t ≫ p = d.ι.app r ≫ p by
      rw [← Category.assoc,d.w]) (op m))
    (token (A.part F r) (A.small r) (A.here z r e) w i j x)
  exact v.symm.trans (congrArg ((d.ι.app t ≫ p).app _) u)

def localRow (z : At K pt n)
    (w : Admissible a b s) (i : time z a = 0) (j : time z b = 1) :
    (obj F z a).val.obj (op m) → X.val.obj (op m) :=
  (probe d p (A.mem z.1).choose).send
    (A.here z _ (A.mem z.1).choose_spec) w i j

variable [IsDirectedOrder I]

lemma localRow_eq (z : At K pt n) (r : I) (e : z.1 ∈ (A.U r).obj _)
    (w : Admissible a b s) (i : time z a = 0) (j : time z b = 1) :
    localRow d p z w i j = (probe d p r).send (A.here z r e) w i j := by
  funext x
  obtain ⟨t,h,k⟩ := exists_ge_ge (A.mem z.1).choose r
  have et := A.mono k _ e
  exact (agree d p z _ t (homOfLE h) (A.mem z.1).choose_spec et w i j x).trans
    (agree d p z r t (homOfLE k) e et w i j x).symm

def assemble : Bridge F (fixed K X) pt where
  send z _ _ _ _ w i j := localRow d p z w i j
  nat z _ _ _ _ h i j _ f x :=
    (probe d p _).nat (A.here z _ (A.mem z.1).choose_spec) h i j f x
  reindex z _ f _ _ _ _ h i j := by
    obtain ⟨r,e⟩ := A.mem z.1
    exact (localRow_eq d p (pull z f) r ((A.U r).map f.op e) h i j).heq.trans
      (((probe d p r).reindex (A.here z r e) f h i j).trans
        (localRow_eq d p z r e (admissible_image f h) i j).symm.heq)
  before z _ _ _ _ _ _ _ h g k w i j l x :=
    (probe d p _).before (A.here z _ (A.mem z.1).choose_spec) h g k w i j l x
  after z _ _ _ _ _ _ _ h g k w i j l x :=
    (probe d p _).after (A.here z _ (A.mem z.1).choose_spec) h g k w i j l x

lemma extend (h : Small.{u} K.N) :
    ∃ f : rawColimit F h ⟶ X.val, ∀ r, (A.cocone F h).ι.app r ≫ f = d.ι.app r ≫ p := by
  obtain ⟨f,hf⟩ := (coconeEquiv F h X).surjective (assemble d p)
  refine ⟨f,fun r => ?_⟩
  ext m y
  obtain ⟨l,z,a,b,s,w,i,j,x,rfl⟩ := tokens (F := A.part F r) (m := m.unop) (A.small r) y
  let Z := push (A.U r).ι z
  have e := move_token (F := F) h (A.U r).ι (A.small r) z w i j x
  refine (congrArg (f.app _) e).trans ?_
  refine (read_token (X := X) h f Z w i j x).symm.trans ?_
  rw [hf]
  exact (congrFun (localRow_eq d p Z r z.1.property w i j) x).trans
    (read_token (X := X) (F := A.part F r) (A.small r) (d.ι.app r ≫ p) z w i j x)

lemma descent (h : Small.{u} K.N) :
    ∃ f : rawColimit F h ⟶ d.pt, ∀ r, (A.cocone F h).ι.app r ≫ f = d.ι.app r := by
  obtain ⟨R,η,e⟩ := MotKan.replacement.{u}
  let q : d.pt ⟶ R.obj d.pt := η.app d.pt
  have mq : Mono q := MotMappingColimits.anodyneMono _ (e d.pt).1
  obtain ⟨f,hf⟩ := extend (X := ⟨_,(e d.pt).2.1⟩) d q h
  have lift (m) (x : (rawColimit F h).obj m) : ∃ y, q.app m y = f.app m x := by
    obtain ⟨r,z,rfl⟩ := A.onto F h m x
    exact ⟨(d.ι.app r).app _ z, (ConcreteCategory.congr_hom (NatTrans.congr_app (hf r) m) z).symm⟩
  choose g hg using lift
  let G : rawColimit F h ⟶ d.pt :=
    { app := fun m => ↾(g m)
      naturality := by
        intro m n a
        ext x
        apply (mono_iff_injective (q.app n)).mp inferInstance
        change q.app n (g n ((rawColimit F h).map a x)) = q.app n (d.pt.map a (g m x))
        rw [hg,NatTrans.naturality_apply,NatTrans.naturality_apply,hg] }
  have w : G ≫ q = f := by ext m x; exact hg m x
  exact ⟨G,fun r => (cancel_mono q).mp (by erw [Category.assoc,w,hf])⟩

def isColimit (A : Cover K I) (F : K ⟶ Spaces.{u}) (h : Small.{u} K.N) :
    Limits.IsColimit (A.cocone F h) where
  desc d := (descent d h).choose
  fac d := (descent d h).choose_spec
  uniq d g e := by
    ext m x
    obtain ⟨r,z,rfl⟩ := A.onto F h m x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      ((e r).trans ((descent d h).choose_spec r).symm) m) z

end Cover
end GeoVolumeTwo.MotFiltered.Pieces

namespace GeoVolumeTwo.MotFiltered.Pieces
open GeoVolumeTwo.Mot MotMappingExistence.Crossing SSet
variable {K : SSet.{u+1}} (κ : Cardinal.{u}) [hκ : Fact κ.IsRegular]

lemma below_union {T : Type u} (h : HasCardinalLT T κ) (U : T → K.Subcomplex)
    (hu : ∀ t, Filtered.Below κ (U t)) : Filtered.Below κ (⨆ t, U t : K.Subcomplex) := by
  have bound := hasCardinalLT_sigma (fun t => (U t).toSSet.N) κ h hu
  refine bound.of_surjective (fun ⟨t,s⟩ =>
    N.mk ((Subcomplex.homOfLE (le_iSup U t)).app _ s.simplex)
      (by simpa only [nonDegenerate_iff_of_mono] using s.nonDegenerate)) ?_
  intro s
  obtain ⟨d,⟨⟨x,hx⟩,hn⟩,rfl⟩ := s.mk_surjective
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion] at hx
  obtain ⟨t,ht⟩ := hx
  rw [Subcomplex.mem_nonDegenerate_iff] at hn
  exact ⟨⟨t,N.mk ⟨x,ht⟩ (by rwa [Subcomplex.mem_nonDegenerate_iff])⟩,rfl⟩

abbrev Stages (T : Type u) := {S : Set T // HasCardinalLT S κ}

instance filteredStages (T : Type u) : IsCardinalFiltered (Stages κ T) κ := by
  apply isCardinalFiltered_preorder
  intro R f hr
  have h : HasCardinalLT R κ := (hasCardinalLT_iff_cardinal_mk_lt _ _).mpr hr
  exact ⟨⟨_,hasCardinalLT_iUnion (fun r => (f r).val) h (fun r => (f r).property)⟩,
    fun r => Set.subset_iUnion (fun t => (f t).val) r⟩

variable (K) [Small.{u} K.N]
abbrev Stage := Stages κ (Shrink.{u} K.N)

def piece (r : Stage K κ) : K.Subcomplex :=
  ⨆ t : r.val, ((equivShrink.{u} K.N).symm t.val).subcomplex

lemma pieceBelow (r : Stage K κ) : Filtered.Below κ (piece K κ r) := by
  apply below_union κ r.property
  intro t
  have := Strict.finiteCell ((equivShrink.{u} K.N).symm t.val)
  exact hasCardinalLT_of_finite _ κ hκ.out.aleph0_le

def pieces : Cover K (Stage K κ) where
  U := piece K κ
  mono := by
    intro i j h
    apply iSup_le
    intro t
    exact le_iSup (fun v : j.val => ((equivShrink.{u} K.N).symm v.val).subcomplex)
      ⟨t.val,h t.property⟩
  small i := HasCardinalLT.small (pieceBelow K κ i)
  mem := by
    intro n x
    obtain ⟨s,hs⟩ := Strict.covers x
    let z := equivShrink.{u} K.N s
    let r : Stage K κ := ⟨{z},hasCardinalLT_of_finite _ κ hκ.out.aleph0_le⟩
    refine ⟨r,?_⟩
    have h : s.subcomplex ≤ piece K κ r := by
      have w := le_iSup (fun v : r.val => ((equivShrink.{u} K.N).symm v.val).subcomplex)
        (⟨z,rfl⟩ : r.val)
      simp only [z,Equiv.symm_apply_apply] at w
      exact w
    exact h _ hs

variable {K}
lemma stageCone (h : FilteredAt κ K) (i : Stage K κ) :
    Nonempty (Vertex (Mot.cocones ((pieces K κ).U i).ι)) :=
  h.2 _ (pieceBelow K κ i) _

end GeoVolumeTwo.MotFiltered.Pieces

namespace GeoVolumeTwo.MotFiltered.Strict
open GeoVolumeTwo.Mot SSet CartesianMonoidalCategory

variable {I : Type u} [SmallCategory I] [IsFiltered I]
  {κ : Cardinal.{u}} [Fact κ.IsRegular] [IsCardinalFiltered I κ]
  {D : I ⥤ SSet.{u}} {c : Cocone D} (hc : Limits.IsColimit c)
  {A B Y : SSet.{u}} {i : I}

include hc in
lemma smallRealize (ha : Filtered.Below κ A) (hb : Filtered.Below κ B)
    (p : A ⟶ B) (a : A ⟶ D.obj i) (b : B ⟶ c.pt) (h : a ≫ c.ι.app i = p ≫ b) :
    ∃ (j : I) (f : i ⟶ j) (d : B ⟶ D.obj j),
      p ≫ d = a ≫ D.map f ∧ d ≫ c.ι.app j = b := by
  obtain ⟨k,t,ht⟩ := smallTest hc hb b
  let l := IsFiltered.max i k
  let u : i ⟶ l := IsFiltered.leftToMax i k
  let v : k ⟶ l := IsFiltered.rightToMax i k
  obtain ⟨j,g,hg⟩ := smallEquality hc ha (a ≫ D.map u) ((p ≫ t) ≫ D.map v)
    (by rw [Category.assoc,c.w,Category.assoc,c.w,Category.assoc,h,ht])
  refine ⟨j,u ≫ g,t ≫ D.map (v ≫ g),?_,by rw [Category.assoc,c.w,ht]⟩
  simpa only [Functor.map_comp,Category.assoc] using hg.symm

open HomotopicalAlgebra in
lemma relUnique [Y.KanComplex] (p : A ⟶ B) (hp : anodyneExtensions p)
    (a b : B ⟶ Y) (w : p ≫ a = p ≫ b) :
    ∃ H : B ⊗ Δ[1] ⟶ Y, ι₀ ≫ H = a ∧ ι₁ ≫ H = b ∧
      (p ▷ _) ≫ H = fst _ _ ≫ p ≫ a := by
  let t := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) p ∂Δ[1].ι
  have : HasLiftingProperty t.ι (terminal.from Y) :=
    anodyneExtensions_pushoutObjObjι' t hp _
      ((HomotopicalAlgebra.fibration_iff _).mp (inferInstanceAs Y.KanComplex))
  obtain ⟨H,s,e,r,_⟩ := MotKan.relativePath p (terminal.from Y) t a b (p ≫ a)
    (terminal.from _) rfl w.symm (by simp) (by simp) (by simp)
  exact ⟨H,s,e,r⟩

/- For descent of relative simplices a homotopy retraction suffices. No
commutation of the chosen replacement functor with colimits is needed. -/
include hc in
lemma comparison [Y.KanComplex] (q : c.pt ⟶ Y) (hq : anodyneExtensions q)
    (R : SSet.{u} ⥤ SSet.{u}) (η : 𝟭 _ ⟶ R)
    (hr : ∀ X, anodyneExtensions (η.app X) ∧ (R.obj X).KanComplex) :
    ∃ (a : Y ⟶ colimit (D ⋙ R)) (b : colimit (D ⋙ R) ⟶ Y)
      (H : Y ⊗ Δ[1] ⟶ Y),
      (∀ i, c.ι.app i ≫ q ≫ a = η.app (D.obj i) ≫ colimit.ι (D ⋙ R) i) ∧
      (∀ i, η.app (D.obj i) ≫ colimit.ι (D ⋙ R) i ≫ b = c.ι.app i ≫ q) ∧
      ι₀ ≫ H = 𝟙 Y ∧ ι₁ ≫ H = a ≫ b ∧ (q ▷ _) ≫ H = fst _ _ ≫ q := by
  have : (colimit (D ⋙ R)).KanComplex :=
    kan (colimit.isColimit (D ⋙ R)) (fun i => (hr (D.obj i)).2)
  let d : Cocone D :=
    { pt := colimit (D ⋙ R)
      ι := { app := fun i => η.app (D.obj i) ≫ colimit.ι (D ⋙ R) i
             naturality := by
               intro i j f
               have w : D.map f ≫ η.app (D.obj j) = η.app (D.obj i) ≫ R.map (D.map f) :=
                 η.naturality (D.map f)
               rw [← Category.assoc,w,Category.assoc]
               exact (congrArg (η.app (D.obj i) ≫ ·) (colimit.w (D ⋙ R) f)).trans
                 (Category.comp_id _).symm } }
  obtain ⟨a,ha⟩ := MotMappingCore.extendKan q hq (hc.desc d)
  obtain ⟨r,hr'⟩ := MotMappingCore.extendKan (η.app c.pt) (hr _).1 q
  let b := colimit.desc (D ⋙ R) (R.mapCocone c) ≫ r
  have l (i) : c.ι.app i ≫ q ≫ a = η.app (D.obj i) ≫ colimit.ι (D ⋙ R) i :=
    (congrArg (c.ι.app i ≫ ·) ha).trans (hc.fac d i)
  have t (i) : η.app (D.obj i) ≫ colimit.ι (D ⋙ R) i ≫ b = c.ι.app i ≫ q := by
    unfold b
    rw [colimit.ι_desc_assoc]
    change η.app _ ≫ R.map (c.ι.app i) ≫ r = _
    rw [← Category.assoc,← η.naturality,Category.assoc]
    erw [hr']
    rfl
  have w : q ≫ 𝟙 Y = q ≫ a ≫ b := by
    apply hc.hom_ext
    intro i
    rw [Category.comp_id,← Category.assoc q,← Category.assoc,l,Category.assoc,t]
  obtain ⟨H,h,k,e⟩ := relUnique q hq _ _ w
  rw [Category.comp_id] at e
  exact ⟨a,b,H,l,t,h,k,e⟩

include hc in
theorem kanRealize [Y.KanComplex] (q : c.pt ⟶ Y) (hq : anodyneExtensions q)
    (ha : Filtered.Below κ A) (hb : Filtered.Below κ B)
    (p : A ⟶ B) (a : A ⟶ D.obj i) (b : B ⟶ Y)
    (h : a ≫ c.ι.app i ≫ q = p ≫ b) :
    ∃ (j : I) (f : i ⟶ j) (Z : Space.{u}) (e : D.obj j ⟶ Z.val)
      (v : Z.val ⟶ Y) (d : B ⟶ Z.val) (H : B ⊗ Δ[1] ⟶ Y),
      anodyneExtensions e ∧ e ≫ v = c.ι.app j ≫ q ∧ p ≫ d = a ≫ D.map f ≫ e ∧
      ι₀ ≫ H = b ∧ ι₁ ≫ H = d ≫ v ∧ (p ▷ _) ≫ H = fst _ _ ≫ p ≫ b := by
  obtain ⟨R,η,t⟩ := MotKan.replacement.{u}
  obtain ⟨α,β,H,l,r,h₀,h₁,hh⟩ :=
    comparison hc q hq R η (fun X => ⟨(t X).1,(t X).2.1⟩)
  have w : (a ≫ η.app (D.obj i)) ≫ colimit.ι (D ⋙ R) i = p ≫ b ≫ α := by
    rw [Category.assoc,← l,← Category.assoc (c.ι.app i),← Category.assoc,h,Category.assoc]
  obtain ⟨j,f,d,u,k⟩ := smallRealize (colimit.isColimit (D ⋙ R)) ha hb p
    (a ≫ η.app (D.obj i)) (b ≫ α) w
  refine ⟨j,f,⟨_,(t (D.obj j)).2.1⟩,η.app _,colimit.ι (D ⋙ R) j ≫ β,d,
    (b ▷ _) ≫ H,(t _).1,r j,?_,?_,?_,?_⟩
  · exact u.trans ((Category.assoc _ _ _).trans
      (congrArg (a ≫ ·) (η.naturality (D.map f)).symm))
  · rw [ι₀_comp_assoc,h₀,Category.comp_id]
  · rw [ι₁_comp_assoc,h₁,← Category.assoc,← k,Category.assoc]
    rfl
  · rw [← Category.assoc,← comp_whiskerRight,← h,← Category.assoc a,
        comp_whiskerRight,Category.assoc,hh]
    rfl

end GeoVolumeTwo.MotFiltered.Strict

namespace GeoVolumeTwo.MotFiltered.Pieces
open GeoVolumeTwo.Mot MotMappingExistence MotMappingExistence.Crossing
open SSet Opposite Coend MonoidalClosed CartesianMonoidalCategory
open MotMappingEnriched (edgeFlag)
variable {K J : SSet.{u+1}} (F : K ⟶ Spaces.{u}) (h : Small.{u} K.N)

def vertical (j : Vertex K) : At K pt ⦋1⦌ :=
  (K.σ 0 j,stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),PUnit.unit)

abbrev source (j : Vertex K) := (obj F (vertical j) 0).val

lemma source_eq (j : Vertex K) : source F j = Filtered.Obj (F.app _ j) := by
  have w := NatTrans.naturality_apply F (SimplexCategory.σ (0 : Fin 1)).op j
  exact congrArg (fun y : Spaces.obj (op ⦋1⦌) => (y.ob 0).val) w

def entry (j : Vertex K) : source F j ⟶ rawColimit F h where
  app m := ↾fun x => token F h (vertical j) (edgeFlag m.unop) rfl rfl x
  naturality := by
    intro m l f
    ext x
    change token F h (vertical j) (edgeFlag l.unop) rfl rfl _ =
      down F h l.unop ((weight F pt).map f ((down F h m.unop).symm (down F h m.unop
        (gen (F := F) (vertical j) (edgeFlag m.unop) rfl rfl x))))
    rw [Equiv.symm_apply_apply]
    exact congrArg (down F h l.unop) (gen_nat (F := F) (vertical j) (edgeFlag m.unop)
      rfl rfl x f.unop).symm

def insert (j : Vertex K) : Filtered.Obj (F.app _ j) ⟶ rawColimit F h :=
  eqToHom (source_eq F j).symm ≫ entry F h j

lemma move_insert (U : K.Subcomplex) (l : Small.{u} U.toSSet.N) (j : Vertex U) :
    insert (U.ι ≫ F) l j ≫ move F h U.ι l = insert F h j.val := by
  have e : entry (U.ι ≫ F) l j ≫ move F h U.ι l = entry F h j.val := by
    ext m x
    exact move_token (F := F) h U.ι l (vertical j) (edgeFlag m.unop) rfl rfl x
  unfold insert
  rw [Category.assoc,e]
  rfl

def arrow (E : CoherentSimplex KanComplex.{u} false ⦋1⦌) :
    (E.ob 0).val ⟶ (E.ob 1).val :=
  CartesianMonoidalCategory.lift (SSet.const (stdSimplex.const 0 0 _)) (𝟙 _) ≫
    E.act 0 1 ⦋0⦌ _ (edgeFlag _)

lemma arrow_action {x y : Vertex Spaces.{u}} (e : Edge x y)
    (E : CoherentSimplex KanComplex.{u} false ⦋1⦌) (w : e.edge = E)
    (p : (E.ob 0).val = Filtered.Obj x) (q : (E.ob 1).val = Filtered.Obj y) :
    Filtered.action e = eqToHom p.symm ≫ arrow E ≫ eqToHom q := by
  subst E
  rfl

lemma entry_arrow (j : Vertex K) (Y : Space.{u}) (p : rawColimit F h ⟶ Y.val) :
    arrow (cell (coconeEquiv F h Y p) (vertical j)) = entry F h j ≫ p := by
  ext m x
  exact read_token (X := Y) h p (vertical j) (edgeFlag m.unop) rfl rfl x

lemma insert_action (j : Vertex K) (y : Vertex Spaces.{u}) (p : rawColimit F h ⟶ Filtered.Obj y)
    (e : Edge (F.app _ j) y)
    (w : e.edge = cell (coconeEquiv F h (y.ob 0) p) (vertical j)) :
    Filtered.action e = insert F h j ≫ p := by
  erw [arrow_action e _ w (source_eq F j) rfl,entry_arrow,eqToHom_refl,Category.comp_id]
  exact (Category.assoc _ _ _).symm

def stagePrism (G : J ⟶ K) (c : Vertex (Mot.cocones G)) :
    MappingCore.Prism pt (G ≫ F) (fixed J ((F.app _ (apex G c)).ob 0)) := by
  have h₀ := legSide c 0 G (congrArg Prod.fst c.property).symm
  have h₁ := legSide c 1 (SSet.const (X := J) (apex G c))
    ((show (evalAt _ 1 1).app _ c.val.2 = (diagonal J _).app _ c.val.1 from
      (congrArg Prod.snd c.property).symm).trans (MotMappingCore.diagonalNamed _ _))
  let y := F.app _ (apex G c)
  exact ⟨(J ◁ (ρ_ Δ[1]).hom) ≫ (β_ _ _).hom ≫ uncurry (legs G c) ≫ F,by
      have side (i : Fin 2) (g : J ⟶ K) (hg : MappingCore.atEnd i J ≫ uncurry (legs G c) = g) :
          (J ◁ MappingCore.atEnd i pt) ≫ (J ◁ (ρ_ Δ[1]).hom) ≫ (β_ _ _).hom ≫
            uncurry (legs G c) ≫ F = fst J pt ≫ g ≫ F := by
        rw [← hg]
        rfl
      refine ⟨side 0 _ h₀,?_⟩
      rw [side 1 _ h₁,SSet.const_comp]
      exact congrArg (fun x => fst J pt ≫ SSet.const (X := J) x) (MotMappingEnriched.vertex_eq y)⟩

lemma prismMap (y : Vertex Spaces.{u}) (H : MappingCore.Prism pt F (fixed K (y.ob 0))) :
    ∃ p : rawColimit F h ⟶ Filtered.Obj y,
      ∀ (j : Vertex K) (e : Edge (F.app _ j) y), e.edge = H.val.app _ (vertical j) →
        Filtered.action e = insert F h j ≫ p := by
  obtain ⟨p,hp⟩ := (coconeEquiv F h (y.ob 0)).surjective (decode H)
  refine ⟨p,fun j e w => insert_action F h j y p e ?_⟩
  have v : encode (coconeEquiv F h (y.ob 0) p) = H := by rw [hp,encode_decode]
  exact w.trans (ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg Subtype.val v) _) (vertical j)).symm

lemma mapToStage (G : J ⟶ K) (l : Small.{u} J.N) (c : Vertex (Mot.cocones G)) :
    ∃ p : rawColimit (G ≫ F) l ⟶ Filtered.Obj (F.app _ (apex G c)),
      ∀ j : Vertex J, ∃ e : Edge (G.app _ j) (apex G c),
        Filtered.action (e.map F) = insert (G ≫ F) l j ≫ p := by
  let y := F.app _ (apex G c)
  let H := stagePrism F G c
  obtain ⟨p,hp⟩ := prismMap (G ≫ F) l y H
  obtain ⟨e,he⟩ := generalLegs c
  refine ⟨p,fun j => ⟨e j,hp j ((e j).map F) ?_⟩⟩
  rw [Edge.map_edge,he]
  unfold H stagePrism
  dsimp only [NatTrans.comp_app,ConcreteCategory.comp_apply]
  rfl

lemma prismAt (c : Vertex (Mot.cocones F)) (j : Vertex K) :
    (Filtered.prism c).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),K.σ 0 j) =
      (uncurry (uncurry (SSet.const (X := pt) c.val.2))).app _ (vertical j) := by
  unfold Filtered.prism legs
  rw [uncurry_curry,uncurry_natural_left]
  rfl

lemma realizePrism (Y : Space.{u}) (H : MappingCore.Prism pt F (fixed K Y)) :
    ∃ c : Vertex (Mot.cocones F), apex F c = vertex Y ∧
      ∀ j : Vertex K, (Filtered.prism c).app _
        (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),K.σ 0 j) = H.val.app _ (vertical j) := by
  obtain ⟨p,v⟩ := (MotMappingCore.prismEquiv pt F (fixed K Y)).surjective H
  obtain ⟨c,hc,w⟩ := coconeWith F Y p
  refine ⟨c,hc,fun j => ?_⟩
  have e : SSet.const (X := pt) c.val.2 = p ≫ forgetEndpoints _ _ := by
    rw [w,← SSet.const_comp,← Category.assoc,
      show SSet.const (X := pt) (Y := pt) PUnit.unit = 𝟙 pt from
        SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp]
  rw [prismAt,e]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg Subtype.val v) _) (vertical j)

lemma realizeMap (Y : Space.{u}) (p : rawColimit F h ⟶ Y.val) :
    ∃ c : Vertex (Mot.cocones F), apex F c = vertex Y ∧
      ∀ j : Vertex K, ∃ e : Edge (F.app _ j) (vertex Y),
        e.edge = (Filtered.prism c).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),K.σ 0 j) ∧
          Filtered.action e = insert F h j ≫ p := by
  obtain ⟨c,hc,w⟩ := realizePrism F Y (encode (coconeEquiv F h Y p))
  obtain ⟨l,hl⟩ := coconeLegs c
  refine ⟨c,hc,fun j => ⟨(l j).ofEq rfl hc,hl j,?_⟩⟩
  exact insert_action F h j (vertex Y) p _ ((hl j).trans (w j))

lemma move_part (U V : K.Subcomplex) (l : Small.{u} U.toSSet.N)
    (r : Small.{u} V.toSSet.N) (u : U ≤ V) (j : Vertex U) :
    insert (U.ι ≫ F) l j ≫ move (V.ι ≫ F) r (Subcomplex.homOfLE u) l =
      insert (V.ι ≫ F) r ⟨j.val,u _ j.property⟩ := by
  have e : entry (U.ι ≫ F) l j ≫ move (V.ι ≫ F) r (Subcomplex.homOfLE u) l =
      entry (V.ι ≫ F) r ⟨j.val,u _ j.property⟩ := by
    ext m x
    exact move_token (F := V.ι ≫ F) r (Subcomplex.homOfLE u) l (vertical j) (edgeFlag m.unop) rfl rfl x
  unfold insert
  erw [Category.assoc,e]
  rfl

def Identifies {A B : SSet.{u}} {x : Vertex A} {n : ℕ} (a b : homotopyGroup n x)
    (p : A ⟶ B) := onGroup p n x a = onGroup p n x b

lemma Identifies.post {A B C : SSet.{u}} {x : Vertex A} {n : ℕ}
    {a b : homotopyGroup n x} {p : A ⟶ B} (w : Identifies a b p) (q : B ⟶ C) :
    Identifies a b (p ≫ q) := by
  unfold Identifies
  rw [MotKan.groupComp]
  exact congrArg (onGroup q n _) w

lemma Identifies.stage {I : Type u} [SmallCategory I] [IsFiltered I]
    {D : I ⥤ SSet.{u}} {c : Cocone D} (hc : Limits.IsColimit c)
    {A : SSet.{u}} {x : Vertex A} {n : ℕ} {a b : homotopyGroup n x}
    {i : I} (p : A ⟶ D.obj i) (w : Identifies a b (p ≫ c.ι.app i)) :
    ∃ (j : I) (u : i ⟶ j), Identifies a b (p ≫ D.map u) := by
  unfold Identifies at *
  rw [MotKan.groupComp] at w
  obtain ⟨j,u,e⟩ := Strict.groupEquality hc (onGroup p n x a) (onGroup p n x b) w
  exact ⟨j,u,by rw [MotKan.groupComp]; exact e⟩

namespace Cover
variable {I : Type u} [Preorder I] [IsFiltered I] [IsDirectedOrder I]
  (A : Cover K I) (R : SSet.{u} ⥤ SSet.{u}) (η : 𝟭 _ ⟶ R)
  (hr : ∀ X, anodyneExtensions (η.app X) ∧ (R.obj X).KanComplex)

def replaced : Cocone (A.diagram F) where
  pt := colimit (A.diagram F ⋙ R)
  ι := { app := fun i => η.app ((A.diagram F).obj i) ≫ colimit.ι (A.diagram F ⋙ R) i
         naturality := by
           intro i j f
           have w : (A.diagram F).map f ≫ η.app ((A.diagram F).obj j) = η.app ((A.diagram F).obj i) ≫ R.map ((A.diagram F).map f) :=
             η.naturality ((A.diagram F).map f)
           erw [← Category.assoc,w,Category.assoc]
           exact (congrArg (η.app ((A.diagram F).obj i) ≫ ·) (colimit.w (A.diagram F ⋙ R) f)).trans
             (Category.comp_id _).symm }

def toReplacement : rawColimit F h ⟶ colimit (A.diagram F ⋙ R) :=
  (A.isColimit F h).desc (A.replaced F R η)

abbrev localInsert (i : I) (j : Vertex (A.U i)) :=
  insert (A.part F i) (A.small i) j

omit [IsFiltered I] in
lemma atPart (i : I) (j : Vertex (A.U i)) :
    insert F h j.val ≫ A.toReplacement F h R η =
      (A.localInsert F i j ≫ η.app ((A.diagram F).obj i)) ≫ colimit.ι (A.diagram F ⋙ R) i := by
  have e : A.localInsert F i j ≫ (A.cocone F h).ι.app i = insert F h j.val :=
    move_insert F h (A.U i) (A.small i) j
  erw [← e,Category.assoc]
  exact (congrArg (A.localInsert F i j ≫ ·) ((A.isColimit F h).fac (A.replaced F R η) i)).trans
    (Category.assoc _ _ _).symm

omit [IsFiltered I] [IsDirectedOrder I] in
lemma atLater (i r : I) (u : i ⟶ r) (j : Vertex (A.U i)) :
    (A.localInsert F i j ≫ η.app ((A.diagram F).obj i)) ≫ (A.diagram F ⋙ R).map u =
    A.localInsert F r ⟨j.val,A.mono (leOfHom u) _ j.property⟩ ≫ η.app ((A.diagram F).obj r) := by
  have e : A.localInsert F i j ≫ (A.diagram F).map u =
      A.localInsert F r ⟨j.val,A.mono (leOfHom u) _ j.property⟩ :=
    move_part F _ _ _ _ (A.mono (leOfHom u)) j
  erw [← e,Category.assoc,Category.assoc]
  exact congrArg (A.localInsert F i j ≫ ·) (η.naturality ((A.diagram F).map u)).symm

include hr in
lemma detect (cones : ∀ r, Nonempty (Vertex (Mot.cocones (A.U r).ι)))
    (j : Vertex K) {n : ℕ} {x : Vertex (Filtered.Obj (F.app _ j))}
    (a b : homotopyGroup n x)
    (w : Identifies a b (insert F h j ≫ A.toReplacement F h R η)) :
    ∃ (k : Vertex K) (e : Edge j k), Identifies a b (Filtered.action (e.map F)) := by
  obtain ⟨i,hi⟩ := A.mem j
  let t : Vertex (A.U i) := ⟨j,hi⟩
  have w' : Identifies a b ((A.localInsert F i t ≫ η.app ((A.diagram F).obj i)) ≫
      colimit.ι (A.diagram F ⋙ R) i) := by
    erw [← A.atPart F h R η i t]
    exact w
  obtain ⟨r,u,v⟩ := Identifies.stage (colimit.isColimit (A.diagram F ⋙ R))
    (A.localInsert F i t ≫ η.app ((A.diagram F).obj i)) w'
  let z : Vertex (A.U r) := ⟨j,A.mono (leOfHom u) _ hi⟩
  have v' : Identifies a b (A.localInsert F r z ≫ η.app ((A.diagram F).obj r)) := by
    exact (congrArg (Identifies a b) (A.atLater F R η i r u t)).mp v
  obtain ⟨c⟩ := cones r
  obtain ⟨p,hp⟩ := mapToStage F (A.U r).ι (A.small r) c
  have : (Filtered.Obj (F.app _ (apex (A.U r).ι c))).KanComplex :=
    ((F.app _ (apex (A.U r).ι c)).ob 0).property
  obtain ⟨q,hq⟩ := MotMappingCore.extendKan _ (hr ((A.diagram F).obj r)).1 p
  obtain ⟨e,he⟩ := hp z
  refine ⟨_,e,?_⟩
  have l := v'.post q
  erw [Category.assoc,hq] at l
  exact (congrArg (Identifies a b) he.symm).mp l
end Cover

include h in
/-- A single cocone detecting all eventual equalities, simultaneously at
all stages and in all dimensions. Its target is the filtered colimit of
Kan replacements of the weights on the small pieces. -/
theorem detectingCocone (κ : Cardinal.{u}) [Fact κ.IsRegular] (hf : FilteredAt κ K) :
    ∃ (Y : Space.{u}) (d : Vertex (Mot.cocones F)), apex F d = vertex Y ∧
      ∀ j : Vertex K, ∃ e : Edge (F.app _ j) (vertex Y),
        e.edge = (Filtered.prism d).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),K.σ 0 j) ∧
        ∀ (n : ℕ) (x : Vertex (Filtered.Obj (F.app _ j))) (a b : homotopyGroup n x),
          Identifies a b (Filtered.action e) →
          ∃ (k : Vertex K) (f : Edge j k), Identifies a b (Filtered.action (f.map F)) := by
  have := h
  have : IsFiltered (Stage K κ) := isFiltered_of_isCardinalFiltered _ κ
  have := IsFiltered.isDirectedOrder (Stage K κ)
  let A := pieces K κ
  obtain ⟨R,η,t⟩ := MotKan.replacement.{u}
  let Y : Space.{u} := ⟨colimit (A.diagram F ⋙ R),
    Strict.kan (colimit.isColimit (A.diagram F ⋙ R)) (fun i => (t _).2.1)⟩
  obtain ⟨d,hd,w⟩ := realizeMap F h Y (A.toReplacement F h R η)
  refine ⟨Y,d,hd,fun j => ?_⟩
  obtain ⟨e,he,u⟩ := w j
  refine ⟨e,he,fun n x a b r => ?_⟩
  exact A.detect F h R η (fun z => ⟨(t z).1,(t z).2.1⟩) (stageCone κ hf)
    j a b ((congrArg (Identifies a b) u).mp r)

lemma Identifies.homotopy {A B : SSet.{u}} [B.KanComplex] {x : Vertex A} {n : ℕ}
    (a b : homotopyGroup n x) (p q : A ⟶ B) (H : Δ[1] ⊗ A ⟶ B)
    (l : MappingCore.atEnd 0 A ≫ H = p) (r : MappingCore.atEnd 1 A ≫ H = q) :
    Identifies a b p ↔ Identifies a b q := by
  have : (Mapping Δ[1] B).KanComplex := MotMappingCore.exponentials.1 _ _
  have aux (i : Fin 2) : Identifies a b (MappingCore.atEnd i A ≫ H) ↔
      Identifies a b (curry H) := by
    have w := MotKan.trivialIso _ (MotMappingCore.endTrivial B i)
    have e := (w.all n ((curry H).app _ x)).1
    rw [← uncurry_curry H,MotMappingCore.end_uncurry,curry_uncurry]
    unfold Identifies
    rw [MotKan.groupComp]
    exact e.eq_iff
  rw [← l,← r,aux,aux]

abbrev Two := CoherentSimplex KanComplex.{u} false ⦋2⦌
abbrev route : Mot.Flag ⦋2⦌ ⦋1⦌ := fun t => {z | z = 0 ∨ z = 2 ∨ 0 < t}
lemma routeOK : Admissible 0 2 route := by
  refine ⟨fun i j h z hz => ?_, fun t => ⟨Or.inl rfl, Or.inr (Or.inl rfl), ?_⟩⟩
  · exact hz.imp_right fun g => g.imp_right fun l => l.trans_le h
  · intro z _
    exact ⟨Fin.zero_le _, Fin.le_last _⟩

def routeMap (T : Two.{u}) := T.act _ _ _ _ routeOK

lemma routeEnd (T : Two.{u}) (i : Fin 2) {s : Mot.Flag ⦋2⦌ ⦋0⦌}
    (w : Admissible 0 2 s) (e : s = route ∘ (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).toOrderHom) :
    MappingCore.atEnd i _ ≫ routeMap T =
      CartesianMonoidalCategory.lift (SSet.const (stdSimplex.const 0 0 _)) (𝟙 _) ≫
        T.act _ _ _ _ w := by
  subst s
  rw [T.natural _ _ _ _ routeOK _ (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) w]
  rw [← Category.assoc]
  rfl

lemma routeZero (T : Two.{u}) :
    MappingCore.atEnd 0 _ ≫ routeMap T = arrow (T.restrict (SimplexCategory.δ 1)) := by
  apply routeEnd T 0 (admissible_image (SimplexCategory.δ 1) (edgeFlag ⦋0⦌))
  funext i
  ext z
  change (∃ t : Fin 2, t ∈ (Set.univ : Set (Fin 2)) ∧
     (SimplexCategory.δ (1 : Fin 3)).toOrderHom t = z) ↔ z = 0 ∨ z = 2 ∨ 0 < (0 : Fin 2)
  simp only [Set.mem_univ,true_and]
  revert z
  decide

lemma edge_apply (T : CoherentSimplex KanComplex.{u} false ⦋1⦌)
    (m : SimplexCategory) (x : (T.ob 0).val.obj (op m)) :
    (arrow T).app _ x = run (T.act _ _ _ _ (edgeFlag m)) x := by
  erw [T.natural _ _ _ _ (edgeFlag ⦋0⦌) _ (m.const ⦋0⦌ 0) (edgeFlag m)]
  rfl

lemma routeOne (T : Two.{u}) :
    MappingCore.atEnd 1 _ ≫ routeMap T =
      arrow (T.restrict (SimplexCategory.δ 2)) ≫ arrow (T.restrict (SimplexCategory.δ 0)) := by
  ext m x
  let f := m.unop.const ⦋1⦌ 1
  let l := admissible_image (SimplexCategory.δ (2 : Fin 3)) (edgeFlag m.unop)
  let r := admissible_image (SimplexCategory.δ (0 : Fin 3)) (edgeFlag m.unop)
  have e : ∀ k : Index m.unop,
      (route ∘ f.toOrderHom) k =
        imageFlag (SimplexCategory.δ 2) (fun _ : Index m.unop => Set.univ) k ∪
        imageFlag (SimplexCategory.δ 0) (fun _ : Index m.unop => Set.univ) k := by
    intro k
    ext z
    simp only [imageFlag,Set.mem_union,Set.mem_image,Set.mem_univ,true_and]
    change (z = 0 ∨ z = 2 ∨ 0 < (1 : Fin 2)) ↔
      (∃ t : Fin 2, (SimplexCategory.δ (2 : Fin 3)).toOrderHom t = z) ∨
       ∃ t : Fin 2, (SimplexCategory.δ (0 : Fin 3)).toOrderHom t = z
    revert z
    decide
  have w := T.comp 0 1 2 _ _ _ _ l r (preFlag routeOK f) e x
  have u : (MappingCore.atEnd 1 _ ≫ routeMap T).app m x =
      run (T.act _ _ _ _ (preFlag routeOK f)) x := by
    rw [T.natural _ _ _ _ routeOK _ f (preFlag routeOK f)]
    rfl
  refine u.trans (w.trans ?_)
  exact ((congrArg ((arrow (T.restrict (SimplexCategory.δ 0))).app m)
    (edge_apply (T.restrict (SimplexCategory.δ 2)) m.unop x)).trans
    (edge_apply (T.restrict (SimplexCategory.δ 0)) m.unop _)).symm

lemma actionTriangle {x y z : Vertex Spaces.{u}} {p : Edge x y} {q : Edge y z}
    {r : Edge x z} (t : Edge.CompStruct p q r) :
    ∃ H : Δ[1] ⊗ Filtered.Obj x ⟶ Filtered.Obj z,
      MappingCore.atEnd 0 _ ≫ H = Filtered.action r ∧
      MappingCore.atEnd 1 _ ≫ H = Filtered.action p ≫ Filtered.action q := by
  let T : Two.{u} := t.simplex
  have l : (T.ob 0).val = Filtered.Obj x := congrArg Filtered.Obj
    ((congrArg (Spaces.δ 1) t.d₂).trans p.src_eq)
  have m : (T.ob 1).val = Filtered.Obj y := congrArg Filtered.Obj
    ((congrArg (Spaces.δ 0) t.d₂).trans p.tgt_eq)
  have u : (T.ob 2).val = Filtered.Obj z := congrArg Filtered.Obj
    ((congrArg (Spaces.δ 0) t.d₀).trans q.tgt_eq)
  refine ⟨((Δ[1] ◁ eqToHom l.symm) ≫ routeMap T ≫ eqToHom u),?_,?_⟩
  · rw [arrow_action r _ t.d₁.symm l u]
    exact congrArg (fun f => eqToHom l.symm ≫ f ≫ eqToHom u) (routeZero T)
  · rw [arrow_action p _ t.d₂.symm l m,arrow_action q _ t.d₀.symm m u]
    erw [Category.assoc,Category.assoc,eqToHom_trans_assoc,eqToHom_refl,Category.id_comp]
    exact congrArg (fun f => eqToHom l.symm ≫ f ≫ eqToHom u) (routeOne T)

lemma Identifies.triangle {x y z : Vertex Spaces.{u}} {p : Edge x y} {q : Edge y z}
    {r : Edge x z} (t : Edge.CompStruct p q r) {n : ℕ} {v : Vertex (Filtered.Obj x)}
    (a b : homotopyGroup n v) :
    Identifies a b (Filtered.action r) ↔ Identifies a b (Filtered.action p ≫ Filtered.action q) := by
  obtain ⟨H,l,r⟩ := actionTriangle t
  have : (Filtered.Obj z).KanComplex := (z.ob 0).property
  exact Identifies.homotopy a b _ _ H l r

lemma actionId (x : Vertex Spaces.{u}) : Filtered.action (Edge.id x) = 𝟙 _ := by
  let T : CoherentSimplex KanComplex false ⦋1⦌ := Spaces.σ 0 x
  have e : arrow T = 𝟙 (Filtered.Obj x) := by
    ext m z
    refine (edge_apply T m.unop z).trans ?_
    have u := admissible_image (SimplexCategory.σ (0 : Fin 1)) (edgeFlag m.unop)
    exact x.unit 0 _ _ u
      (fun k => by
        ext i
        simp only [imageFlag,Set.mem_image,Set.mem_univ,true_and,Set.mem_singleton_iff]
        revert i; decide) z
  erw [arrow_action _ T rfl rfl rfl,e,eqToHom_refl,Category.id_comp,Category.id_comp]

lemma Identifies.square {x y z : Vertex Spaces.{u}} (p : Edge x y) (q : Edge x z)
    (s t : Spaces.{u} _⦋2⦌)
    (hp : Spaces.δ 2 s = p.edge) (hq : Spaces.δ 0 t = q.edge)
    (hl : Spaces.δ 2 t = Spaces.σ 0 x) (he : Spaces.δ 1 s = Spaces.δ 1 t)
    {n : ℕ} {v : Vertex (Filtered.Obj x)} {a b : homotopyGroup n v}
    (w : Identifies a b (Filtered.action p)) : Identifies a b (Filtered.action q) := by
  have d₂ (u : Spaces.{u} _⦋2⦌) : Spaces.δ 1 (Spaces.δ 2 u) = Spaces.δ 1 (Spaces.δ 1 u) :=
    δ_comp_δ_apply (i := 1) (j := 1) (by decide) u
  have d₀ (u : Spaces.{u} _⦋2⦌) : Spaces.δ 0 (Spaces.δ 1 u) = Spaces.δ 0 (Spaces.δ 0 u) :=
    δ_comp_δ_apply (i := 0) (j := 0) (by decide) u
  have d : Spaces.δ 0 (Spaces.δ 2 s) = Spaces.δ 1 (Spaces.δ 0 s) :=
    δ_comp_δ_apply (i := 0) (j := 1) (by decide) s
  let r : Edge x z := Edge.mk (Spaces.δ 1 s)
    (by rw [← d₂,hp,p.src_eq]) (by rw [he,d₀,hq,q.tgt_eq])
  let u : Edge y z := Edge.mk (Spaces.δ 0 s)
    (by rw [← d,hp,p.tgt_eq]) (by rw [← d₀,he,d₀,hq,q.tgt_eq])
  have f : Edge.CompStruct p u r := .mk s hp rfl rfl
  have g : Edge.CompStruct (Edge.id x) q r := .mk t hl hq he.symm
  have k := (Identifies.triangle g a b).mp ((Identifies.triangle f a b).mpr
    (w.post (Filtered.action u)))
  rw [actionId,Category.id_comp] at k
  exact k

section Legs
open Mot.MappingUniversal MotMappingCore MotMappingCore.Pointwise.Comparison
open MotMappingPointwise (readSimplex readFace readAct readIdent obtainArrow)

abbrev legAt (j : Vertex K) : Mot.cocones F ⟶ Arr Spaces.{u} :=
  Mot.MappingUniversal.leg (fixedDiagram F) (diagonal K _) ≫ Mot.MappingUniversal.act (MappingCore.evaluate Spaces j)

lemma readBy {C : SSet.{u+1}} (j : Vertex K) (e : pt ⟶ Arr (Mapping K C)) :
    readSimplex (e ≫ act (MappingCore.evaluate C j)) =
    (uncurry (uncurry e)).app _ (vertical j) := by
  rw [readAct]
  unfold readSimplex MappingCore.evaluate
  have w := uncurry_natural_left
    ((ρ_ Δ[1]).inv ≫ uncurry e) (𝟙 (Mapping K C))
  rw [Category.comp_id,uncurry_natural_left] at w
  have hs : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 := by decide
  unfold vertical
  change _ = (uncurry (uncurry e)).app _
    (K.map (SimplexCategory.σ 0).op j,stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),PUnit.unit)
  rw [← hs]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app w.symm (op ⦋1⦌))
    (show (K ⊗ Δ[1]) _⦋1⦌ from (K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op j,stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))

lemma readLeg (j : Vertex K) (c : Vertex (Mot.cocones F)) :
    readSimplex (SSet.const (X := pt) c ≫ legAt F j) =
      (Filtered.prism c).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),K.σ 0 j) := by
  rw [prismAt]
  have w := readBy j (SSet.const (X := pt) c ≫ Mot.MappingUniversal.leg
    (fixedDiagram F) (diagonal K Spaces))
  erw [Category.assoc] at w
  refine w.trans ?_
  erw [SSet.const_comp]
  rfl

lemma legStart (j : Vertex K) :
    legAt F j ≫ src Spaces = SSet.const (F.app _ j) := by
  let b := Mot.MappingUniversal.leg (fixedDiagram F) (diagonal K Spaces)
  have w : b ≫ src _ = base (fixedDiagram F) (diagonal K Spaces) ≫ fixedDiagram F := by
    simpa only [Category.id_comp] using (endsOf
      (𝟙 (paths (fixedDiagram F) (diagonal K Spaces)))).1
  have v : (MappingCore.evaluate Spaces j).app _ (Named F) = F.app _ j := by
    have a := uncurry_natural_left (name F) (𝟙 (Mapping K Spaces))
    rw [Category.comp_id,name,uncurry_curry] at a
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app a (op ⦋0⦌))
      (show (K ⊗ 𝟙_ SSet) _⦋0⦌ from (j,PUnit.unit))
    unfold MappingCore.evaluate
    change (uncurry (𝟙 (Mapping K Spaces))).app _ ((SSet.const (X := pt) j).app _ PUnit.unit,Named F) = _
    rw [Mot.MappingUniversal.constVertex]
    exact e.symm
  change (b ≫ act (MappingCore.evaluate Spaces j)) ≫ evalAt _ 1 0 = _
  have r : fixedDiagram F ≫ MappingCore.evaluate Spaces j = SSet.const (F.app _ j) := by
    rw [show fixedDiagram F = SSet.const (Named F) from (MotMappingCore.constName _ _).symm,
      SSet.const_comp,v]
  rw [ev,w,Category.assoc,r,SSet.comp_const]
  rfl

lemma compareLegs (j : Vertex K) {c d : Vertex (Mot.cocones F)} (hc : Mot.IsColimit F c)
    {y z : Vertex Spaces.{u}} (p : Edge (F.app _ j) y) (q : Edge (F.app _ j) z)
    (hp : p.edge = (Filtered.prism c).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),K.σ 0 j))
    (hq : q.edge = (Filtered.prism d).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),K.σ 0 j))
    {n : ℕ} {v : Vertex (Filtered.Obj (F.app _ j))} {a b : homotopyGroup n v}
    (w : Identifies a b (Filtered.action p)) : Identifies a b (Filtered.action q) := by
  obtain ⟨m,_⟩ := obtainArrow (hc d)
  let u := m ≫ forgetEndpoints c d
  let e := u ≫ act (legAt F j)
  refine Identifies.square p q (readSimplex (Square.tri e 0)) (readSimplex (Square.tri e 1))
    ?_ ?_ ?_ ?_ w
  · rw [readFace,Square.bottom,hp,← readLeg]
    unfold e
    rw [src,ev,(Mot.MappingUniversal.mem m).1]
  · rw [readFace,Square.top,hq,← readLeg]
    unfold e
    rw [tgt,ev,(Mot.MappingUniversal.mem m).2]
  · rw [readFace,Square.left,← MotMappingPointwise.readIdent]
    apply congrArg readSimplex
    apply uncurry_injective
    unfold e act
    rw [uncurry_natural_right,uncurry_natural_right,Category.assoc,legStart,SSet.comp_const,
      MotMappingPointwise.ident,uncurry_curry]
  · rw [readFace,readFace,Square.seam]
end Legs

include h in
theorem eventualEquality (κ : Cardinal.{u}) [Fact κ.IsRegular] (hf : FilteredAt κ K)
    (c : Vertex (Mot.cocones F)) (hc : Mot.IsColimit F c)
    (j : Vertex K) (e : Edge (F.app _ j) (apex F c)) (he : Filtered.Leg c j e)
    {n : ℕ} {x : Vertex (Filtered.Obj (F.app _ j))} (a b : homotopyGroup n x)
    (w : onGroup (Filtered.action e) n x a = onGroup (Filtered.action e) n x b) :
    ∃ (k : Vertex K) (f : Edge j k), onGroup (Filtered.action (f.map F)) n x a =
      onGroup (Filtered.action (f.map F)) n x b := by
  obtain ⟨Y,d,_,hd⟩ := detectingCocone F h κ hf
  obtain ⟨q,l,r⟩ := hd j
  exact r n x a b (compareLegs F j (d := d) hc e q he l w)

include h in
theorem eventualComponents (κ : Cardinal.{u}) [Fact κ.IsRegular] (hf : FilteredAt κ K)
    (c : Vertex (Mot.cocones F)) (hc : Mot.IsColimit F c)
    (j : Vertex K) (e : Edge (F.app _ j) (apex F c)) (he : Filtered.Leg c j e)
    (a b : π₀ (Filtered.Obj (F.app _ j))) (w : mapπ₀ (Filtered.action e) a = mapπ₀ (Filtered.action e) b) :
    ∃ (k : Vertex K) (f : Edge j k), mapπ₀ (Filtered.action (f.map F)) a =
      mapπ₀ (Filtered.action (f.map F)) b := by
  obtain ⟨x,rfl⟩ := π₀.mk_surjective a
  obtain ⟨y,rfl⟩ := π₀.mk_surjective b
  have nat {Y : SSet.{u}} (p : Filtered.Obj (F.app _ j) ⟶ Y) (z : Vertex (Filtered.Obj (F.app _ j))) :
      onGroup p 0 x (MotKan.pointClass x z) = MotKan.pointClass (p.app _ x) (p.app _ z) :=
    congrArg (Quot.mk _) (Subtype.ext (SSet.const_comp _ _))
  obtain ⟨k,f,v⟩ := eventualEquality F h κ hf c hc j e he
    (MotKan.pointClass x x) (MotKan.pointClass x y)
    (by rw [nat,nat,MotKan.point_eq]; exact w)
  rw [nat,nat,MotKan.point_eq] at v
  exact ⟨k,f,v⟩


open MotMappingColimits in
lemma weightComparison (X Y : Space.{u}) (i : rawColimit F h ⟶ X.val) (hi : anodyneExtensions i) :
    Mot.Kan.WeakTest (comparison (coconeEquiv F h X i) Y) := by
  refine weakOfPositive _ (comparison_surjective F h X Y i hi)
    (positive _ (removeReplacement h i hi (Param.raw ?_)))
  intro d
  apply vertexOfInterval
  apply intervalAnodyne
  apply Rows.intervalOfHorn
  intro U V p _
  exact Rows.hornOfComplete p (Rows.complete p)

lemma canonicalMap (Y : Space.{u})
    (q : rawColimit F h ⟶ Y.val) (hq : anodyneExtensions q) :
    ∃ d : Vertex (Mot.cocones F), Mot.IsColimit F d ∧ apex F d = vertex Y ∧
      (encode (coconeEquiv F h Y q)).val = FilteredTransfer.reordered F d := by
  let D := coconeEquiv F h Y q
  obtain ⟨c,a,b⟩ := coconeWith F Y (maps F (fixed K Y) pt D)
  have l : c.val.2 = (Crossing.leg D).app _ PUnit.unit := b
  refine ⟨c,isColimitOfComparison D (fun Z => weightComparison F h Y Z q hq) c a l,a,?_⟩
  have t : SSet.const (X := pt) c.val.2 = Crossing.leg D := by
    rw [l,← SSet.const_comp,show SSet.const (X := pt) (Y := pt) PUnit.unit = 𝟙 pt from
      SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp]
  rw [FilteredTransfer.reordered,legs,uncurry_curry,uncurry_natural_left,t,
    Crossing.leg,uncurry_curry,uncurry_curry]
  rfl

lemma encodedVertical (Y : Space.{u}) (D : Bridge F (fixed K Y) pt)
    (c : Vertex (Mot.cocones F)) (v : (encode D).val = FilteredTransfer.reordered F c)
    (j : Vertex K) :
    (Filtered.prism c).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),K.σ 0 j) =
      cell D (vertical j) := by
  change (FilteredTransfer.reordered F c).app _ (vertical j) = (encode D).val.app _ (vertical j)
  rw [v]

lemma canonical (X : Space.{u}) (i : rawColimit F h ⟶ X.val) (hi : anodyneExtensions i) :
    ∃ (c : Vertex (Mot.cocones F)), Mot.IsColimit F c ∧ apex F c = vertex X ∧
      ∀ j : Vertex K, ∃ e : Edge (F.app _ j) (vertex X),
        e.edge = (Filtered.prism c).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),K.σ 0 j) ∧
          Filtered.action e = insert F h j ≫ i := by
  obtain ⟨c,hc,a,v⟩ := canonicalMap F h X i hi
  obtain ⟨e,w⟩ := coconeLegs c
  refine ⟨c,hc,a,fun j => ⟨(e j).ofEq rfl a,w j,insert_action F h j (vertex X) i _ ?_⟩⟩
  exact (w j).trans (encodedVertical F X (coconeEquiv F h X i) c v j)

lemma component_simplex {Y : SSet.{u}} {n : ℕ} (p : Δ[n] ⟶ Y) (a b : Vertex (Δ[n] : SSet.{u})) :
    π₀.mk (p.app _ a) = π₀.mk (p.app _ b) := by
  have u (t : Vertex (Δ[n] : SSet.{u})) :
      π₀.mk (p.app _ (stdSimplex.obj₀Equiv.symm 0)) = π₀.mk (p.app _ t) := by
    have e : Edge (stdSimplex.obj₀Equiv.symm 0) t :=
      Edge.mk (stdSimplex.edge n 0 (stdSimplex.obj₀Equiv t) (Fin.zero_le _))
        (by apply stdSimplex.obj₀Equiv.injective; rfl) (by apply stdSimplex.obj₀Equiv.injective; rfl)
    exact π₀.sound (e.map p)
  exact (u a).symm.trans (u b)

def saturation {Y : SSet.{u}} (P : π₀ Y → Prop) : Y.Subcomplex where
  obj m := {x | ∀ f : ⦋0⦌ ⟶ m.unop, P (π₀.mk (Y.map f.op x))}
  map {m n} g := by
    intro x hx f
    rw [← ConcreteCategory.comp_apply,← Y.map_comp]
    exact hx (f ≫ g.unop)

lemma satVertex {Y : SSet.{u}} {P : π₀ Y → Prop} (x : Vertex (saturation P)) :
    P (π₀.mk x.val) := by
  have e := x.property (𝟙 _)
  simpa using e

open HomotopicalAlgebra in
lemma satFib {Y : SSet.{u}} (P : π₀ Y → Prop) : Fibration (saturation P).ι := by
  rw [modelCategoryQuillen.fibration_iff]
  intro _ _ _ hf
  simp only [modelCategoryQuillen.J,MorphismProperty.iSup_iff] at hf
  obtain ⟨n,⟨i⟩⟩ := hf
  refine ⟨fun {a b} sq => ?_⟩
  have z : Vertex (Λ[n+1,i] : SSet.{u}) := by
    cases n with
    | zero => exact MotKan.hornPoint i
    | succ n => exact SSet.horn.const n i i _
  have h : P (π₀.mk (b.app _ z.val)) := by
    have w : (a.app _ z).val = b.app _ z.val :=
      by have u := ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋0⦌)) z; exact u
    rw [← w]
    exact satVertex _
  have w : Subcomplex.range b ≤ saturation P := by
    rintro m _ ⟨x,rfl⟩ f
    rw [← NatTrans.naturality_apply,← component_simplex b z.val]
    exact h
  exact ⟨⟨Subcomplex.lift b w,(cancel_mono (saturation P).ι).mp sq.w.symm,rfl⟩⟩

lemma ontoComponents {X Y : SSet.{u}} (i : X ⟶ Y) (hi : anodyneExtensions i) :
    Function.Surjective (mapπ₀ i) := by
  let P (z : π₀ Y) := ∃ t, mapπ₀ i t = z
  have w : Subcomplex.range i ≤ saturation P := by
    rintro m _ ⟨x,rfl⟩ f
    refine ⟨π₀.mk (X.map f.op x),?_⟩
    exact congrArg π₀.mk (NatTrans.naturality_apply i f.op x)
  have : HasLiftingProperty i (saturation P).ι :=
    hi _ ((HomotopicalAlgebra.fibration_iff _).mp (satFib P))
  have sq : CommSq (Subcomplex.lift i w) i (saturation P).ι (𝟙 Y) := ⟨by simp⟩
  intro t
  obtain ⟨z,rfl⟩ := π₀.mk_surjective t
  have e : (sq.lift.app _ z).val = z := by
    have u := ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_right (op ⦋0⦌)) z
    exact u
  rw [← e]
  exact satVertex (sq.lift.app _ z)

section
variable {F} {X : Space.{u}} (D : Bridge F (fixed K X) pt)
  {n : SimplexCategory} {a b : Index n} {s t : Mot.Flag n ⦋0⦌}

lemma sends_le (z : At K pt n) (w : Admissible a b s) (v : Admissible a b t)
    (u : s 0 ⊆ t 0) (i : time z a = 0) (j : time z b = 1) (x : Vertex (obj F z a).val) :
    π₀.mk (D.send z w i j x) = π₀.mk (D.send z v i j x) := by
  let r : Mot.Flag n ⦋1⦌ := fun k => if k = 0 then s 0 else t 0
  have d : Admissible a b r := by
    constructor
    · intro k l h
      unfold r
      split_ifs with h₁ h₂
      · exact le_rfl
      · exact u
      · rename_i lz; exact False.elim (h₁ (le_antisymm (h.trans lz.le) (Fin.zero_le _)))
      · exact le_rfl
    intro k
    unfold r
    split
    · exact w.2 0
    · exact v.2 0
  let e := D.send z d i j ((obj F z a).val.σ 0 x)
  have face (k : Fin 2) (f : Mot.Flag n ⦋0⦌) (g : Admissible a b f)
      (hf : r ∘ (SimplexCategory.δ k).toOrderHom = f) :
      X.val.δ k e = D.send z g i j x := by
    subst f
    have y := D.nat z d i j (SimplexCategory.δ k) ((obj F z a).val.σ 0 x)
    have l : (obj F z a).val.map (SimplexCategory.δ k).op ((obj F z a).val.σ 0 x) = x := by
      fin_cases k
      · exact δ_comp_σ_self_apply 0 _
      · exact δ_comp_σ_succ_apply 0 _
    rw [l] at y
    exact y.symm
  exact π₀.sound (Edge.mk e (face 1 _ w (by funext k; change Fin 1 at k; fin_cases k; rfl))
    (face 0 _ v (by funext k; change Fin 1 at k; fin_cases k; rfl)))

lemma sends_eq (z : At K pt n) (w : Admissible a b s) (v : Admissible a b t)
    (i : time z a = 0) (j : time z b = 1) (x : Vertex (obj F z a).val) :
    π₀.mk (D.send z w i j x) = π₀.mk (D.send z v i j x) := by
  have k : Admissible a b (fun _ : Index ⦋0⦌ => s 0 ∩ t 0) :=
    ⟨monotone_const,fun _ => ⟨⟨(w.2 0).1,(v.2 0).1⟩,⟨(w.2 0).2.1,(v.2 0).2.1⟩,
      fun _ e => (w.2 0).2.2 e.1⟩⟩
  exact (sends_le D z k w Set.inter_subset_left i j x).symm.trans
    (sends_le D z k v Set.inter_subset_right i j x)

lemma sends_pre {l : SimplexCategory} (z : At K pt n) (f : l ⟶ n)
    {i j : Index l} {w : Mot.Flag l ⦋0⦌} (u : Admissible i j w)
    (p : time (pull z f) i = 0) (q : time (pull z f) j = 1) :
    Set.range (D.send (pull z f) u p q) = Set.range (D.send z (admissible_image f u) p q) := by
  have aux {A B : Type u} (g : A → Vertex X.val) (k : B → Vertex X.val)
      (e : A = B) (v : HEq g k) : Set.range g = Set.range k := by
    subst B; cases v; rfl
  exact aux _ _ (congrArg (fun W : Space.{u} => Vertex W.val) (obj_pull F z f i))
    (D.reindex z f u p q)

lemma bridge_edge (z : At K pt ⦋1⦌) (i : time z 0 = 0) (j : time z 1 = 1)
    (x : Vertex (obj F z 0).val) :
    ∃ (k : Vertex K) (y : Vertex (source F k)),
      π₀.mk (D.send (vertical k) (edgeFlag ⦋0⦌) rfl rfl y) =
        π₀.mk (D.send z (edgeFlag ⦋0⦌) i j x) := by
  let v : (Δ[1] : SSet.{u+1}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  have hv : z.2.1 = v := by
    apply stdSimplex.objEquiv.injective
    ext k : 3
    change Fin 2 at k
    fin_cases k
    · exact i
    · exact j
  let Z : At K pt ⦋2⦌ := (K.σ 0 z.1,(Δ[1] : SSet.{u+1}).σ 1 v,PUnit.unit)
  have e : pull Z (SimplexCategory.δ 1) = z := by
    refine Prod.ext (δ_comp_σ_succ_apply 0 _) (Prod.ext ?_ rfl)
    rw [hv]
    exact δ_comp_σ_self_apply (S := (Δ[1] : SSet.{u+1})) (1 : Fin 2) v
  have g : pull Z (SimplexCategory.δ 2) = vertical (K.δ 1 z.1) := by
    refine Prod.ext ?_ (Prod.ext (δ_comp_σ_succ_apply (S := (Δ[1] : SSet.{u+1})) (1 : Fin 2) v) rfl)
    exact δ_comp_σ_of_gt_apply (S := K) (n := 0) (i := 1) (j := 0) (by decide) z.1
  let W := admissible_image (SimplexCategory.δ (1 : Fin 3)) (edgeFlag ⦋0⦌)
  let U := admissible_image (SimplexCategory.δ (2 : Fin 3)) (edgeFlag ⦋0⦌)
  let V := admissible_image (SimplexCategory.δ (0 : Fin 3)) (edgeFlag ⦋0⦌)
  have R : Admissible (n := ⦋2⦌) 0 2 (fun _ : Index ⦋0⦌ => Set.univ) := by
    refine ⟨monotone_const,fun _ => ⟨Set.mem_univ _,Set.mem_univ _,fun k _ => ?_⟩⟩
    exact ⟨Fin.zero_le _,Fin.le_last _⟩
  have eq (T T' : At K pt ⦋1⦌) (a : time T 0 = 0) (b : time T 1 = 1)
      (c : time T' 0 = 0) (d : time T' 1 = 1) (l : T = T') :
      Set.range (D.send T (edgeFlag ⦋0⦌) a b) = Set.range (D.send T' (edgeFlag ⦋0⦌) c d) := by
    subst T'; rfl
  have l := (sends_pre D Z (SimplexCategory.δ 1) (edgeFlag ⦋0⦌) rfl rfl).symm.trans
    (eq _ z _ _ i j e)
  obtain ⟨y,hy⟩ := (show D.send z (edgeFlag ⦋0⦌) i j x ∈ Set.range (D.send Z W rfl rfl) by
    rw [l]; exact Set.mem_range_self x)
  have r := (sends_pre D Z (SimplexCategory.δ 2) (edgeFlag ⦋0⦌) rfl rfl).symm.trans
    (eq _ (vertical (K.δ 1 z.1)) _ _ rfl rfl g)
  have u : ∀ k : Index ⦋0⦌, (Set.univ : Set (Index ⦋2⦌)) =
      imageFlag (SimplexCategory.δ 2) (fun _ : Index ⦋0⦌ => Set.univ) k ∪
      imageFlag (SimplexCategory.δ 0) (fun _ : Index ⦋0⦌ => Set.univ) k := by
    intro k
    ext b
    simp only [imageFlag,Set.mem_union,Set.mem_image,Set.mem_univ,true_and]
    revert b
    decide
  have a : D.send Z R rfl rfl y = D.send Z U rfl rfl y :=
    D.after Z U V R u rfl rfl rfl y
  obtain ⟨t,ht⟩ := (show D.send Z U rfl rfl y ∈
      Set.range (D.send (vertical (K.δ 1 z.1)) (edgeFlag ⦋0⦌) rfl rfl) by
    rw [← r]; exact Set.mem_range_self y)
  refine ⟨K.δ 1 z.1,t,?_⟩
  rw [ht,← a,← hy]
  exact sends_eq D Z R W rfl rfl y

lemma bridge_vertex (z : At K pt n) (w : Admissible a b s)
    (i : time z a = 0) (j : time z b = 1) (x : Vertex (obj F z a).val) :
    ∃ (k : Vertex K) (y : Vertex (source F k)),
      π₀.mk (D.send (vertical k) (edgeFlag ⦋0⦌) rfl rfl y) =
        π₀.mk (D.send z w i j x) := by
  have ab : a ≤ b := ((w.2 0).2.2 (w.2 0).2.1).1
  let f : ⦋1⦌ ⟶ n := SimplexCategory.Hom.mk
    ⟨![a,b], by rw [Fin.monotone_iff_le_succ]; intro l; fin_cases l; exact ab⟩
  have e := sends_pre D z f (edgeFlag ⦋0⦌) i j
  have u := admissible_image f (edgeFlag ⦋0⦌)
  obtain ⟨t,ht⟩ := (show D.send z u i j x ∈ Set.range (D.send (pull z f) (edgeFlag ⦋0⦌) i j) by
    rw [e]; exact Set.mem_range_self x)
  obtain ⟨k,y,hy⟩ := bridge_edge D (pull z f) i j t
  rw [ht] at hy
  exact ⟨k,y,hy.trans (sends_eq D z u w i j x)⟩

end

lemma rawComponents (X : Space.{u}) (i : rawColimit F h ⟶ X.val)
    (hi : anodyneExtensions i) (t : π₀ X.val) :
    ∃ (j : Vertex K) (y : π₀ (Filtered.Obj (F.app _ j))), mapπ₀ (insert F h j ≫ i) y = t := by
  obtain ⟨v,rfl⟩ := ontoComponents i hi t
  obtain ⟨z,rfl⟩ := π₀.mk_surjective v
  obtain ⟨n,z,a,b,s,w,l,r,x,rfl⟩ := tokens (F := F) (m := ⦋0⦌) h z
  obtain ⟨j,y,e⟩ := bridge_vertex (coconeEquiv F h X i) z w l r x
  refine ⟨j,mapπ₀ (eqToHom (source_eq F j)) (π₀.mk y),?_⟩
  rw [← mapπ₀_comp_apply,insert,Category.assoc,eqToHom_trans_assoc,eqToHom_refl,Category.id_comp]
  erw [read_token,read_token] at e
  exact e

lemma piTriangle {x y z : Vertex Spaces.{u}} {p : Edge x y} {q : Edge y z}
    {r : Edge x z} (t : Edge.CompStruct p q r) (a : π₀ (Filtered.Obj x)) :
    mapπ₀ (Filtered.action r) a = mapπ₀ (Filtered.action q) (mapπ₀ (Filtered.action p) a) := by
  obtain ⟨H,l,k⟩ := actionTriangle t
  obtain ⟨v,rfl⟩ := π₀.mk_surjective a
  rw [← mapπ₀_comp_apply,← l,← k,mapπ₀_mk,mapπ₀_mk]
  let f : Δ[1] ⟶ Filtered.Obj z := CartesianMonoidalCategory.lift (𝟙 _) (SSet.const v) ≫ H
  have e := component_simplex f (stdSimplex.obj₀Equiv.symm 0) (stdSimplex.obj₀Equiv.symm 1)
  have w (i : Fin 2) : f.app _ (stdSimplex.obj₀Equiv.symm i) =
      (MappingCore.atEnd i _ ≫ H).app _ v := by
    apply congrArg (H.app _)
    apply Prod.ext
    · exact (Mot.MappingUniversal.constVertex (stdSimplex.const 1 i _) v).symm
    · exact Mot.MappingUniversal.constVertex v (show (Δ[1] : SSet.{u}) _⦋0⦌ from stdSimplex.obj₀Equiv.symm i)
  rw [w,w] at e
  exact e

open MotMappingCore.Pointwise HomotopyCategory in
lemma ontoGood {x y : Vertex Spaces.{u}} (e : Edge x y) (he : Good e.edge) :
    Function.Surjective (mapπ₀ (Filtered.action e)) := by
  have := MotMappingCore.spaces.{u}.1
  have := (good_iff e).mp he
  obtain ⟨p,hp⟩ := representative (inv (homMk e))
  obtain ⟨t⟩ := triangle p e (.id _) (by erw [hp,IsIso.inv_hom_id,homMk_id])
  intro a
  refine ⟨mapπ₀ (Filtered.action p) a,?_⟩
  erw [← piTriangle t,actionId,mapπ₀_id_apply]
open Mot.MappingUniversal MotMappingCore MotMappingCore.Pointwise.Comparison
open MotMappingPointwise (readSimplex readFace readAct readIdent obtainArrow)

lemma legTarget (j : Vertex K) :
    legAt F j ≫ tgt Spaces = base (fixedDiagram F) (diagonal K Spaces) := by
  let b := Mot.MappingUniversal.leg (fixedDiagram F) (diagonal K Spaces)
  have w : b ≫ tgt _ = base (fixedDiagram F) (diagonal K Spaces) ≫ diagonal K Spaces := by
    simpa only [Category.id_comp] using (endsOf (𝟙 (paths (fixedDiagram F) (diagonal K Spaces)))).2
  have r : diagonal K Spaces ≫ MappingCore.evaluate Spaces j = 𝟙 _ := by
    have a := uncurry_natural_left (diagonal K Spaces) (𝟙 (Mapping K Spaces))
    rw [Category.comp_id,diagonal,uncurry_curry] at a
    ext n x
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app a n)
      (show (K ⊗ Spaces).obj n from ((SSet.const j).app _ x,x))).symm
  change (b ≫ act (MappingCore.evaluate Spaces j)) ≫ evalAt _ 1 1 = _
  rw [ev,w,Category.assoc,r,Category.comp_id]

lemma piSquare {x y z : Vertex Spaces.{u}} (p : Edge x y) (q : Edge x z) (u : Edge y z)
    (s t : Spaces.{u} _⦋2⦌)
    (hp : Spaces.δ 2 s = p.edge) (hq : Spaces.δ 0 t = q.edge)
    (hl : Spaces.δ 2 t = Spaces.σ 0 x) (he : Spaces.δ 1 s = Spaces.δ 1 t)
    (hu : Spaces.δ 0 s = u.edge) (a : π₀ (Filtered.Obj x)) :
    mapπ₀ (Filtered.action u) (mapπ₀ (Filtered.action p) a) = mapπ₀ (Filtered.action q) a := by
  have d₂ (v : Spaces.{u} _⦋2⦌) : Spaces.δ 1 (Spaces.δ 2 v) = Spaces.δ 1 (Spaces.δ 1 v) :=
    δ_comp_δ_apply (i := 1) (j := 1) (by decide) v
  have d₀ (v : Spaces.{u} _⦋2⦌) : Spaces.δ 0 (Spaces.δ 1 v) = Spaces.δ 0 (Spaces.δ 0 v) :=
    δ_comp_δ_apply (i := 0) (j := 0) (by decide) v
  let r : Edge x z := Edge.mk (Spaces.δ 1 s)
    (by rw [← d₂,hp,p.src_eq]) (by rw [he,d₀,hq,q.tgt_eq])
  have f : Edge.CompStruct p u r := .mk s hp hu rfl
  have g : Edge.CompStruct (Edge.id x) q r := .mk t hl hq he.symm
  refine (piTriangle f a).symm.trans ((piTriangle g a).trans ?_)
  rw [actionId,mapπ₀_id_apply]

def apexEdge {c d : Vertex (Mot.cocones F)} (m : pt ⟶ mappingSpace c d) :
    Edge (apex F c) (apex F d) :=
  (MotMappingPointwise.edgeOf (x := c) (y := d) (m ≫ forgetEndpoints c d)
    (Mot.MappingUniversal.mem m).1 (Mot.MappingUniversal.mem m).2).map
      (base (fixedDiagram F) (diagonal K Spaces))

lemma piLegs (j : Vertex K) {c d : Vertex (Mot.cocones F)} (m : pt ⟶ mappingSpace c d)
    (p : Edge (F.app _ j) (apex F c)) (q : Edge (F.app _ j) (apex F d))
    (hp : Filtered.Leg c j p) (hq : Filtered.Leg d j q) (a : π₀ (Filtered.Obj (F.app _ j))) :
    mapπ₀ (Filtered.action (apexEdge F m)) (mapπ₀ (Filtered.action p) a) =
      mapπ₀ (Filtered.action q) a := by
  unfold Filtered.Leg at hp hq
  let u := m ≫ forgetEndpoints c d
  let e := u ≫ act (legAt F j)
  refine piSquare p q (apexEdge F m) (readSimplex (Square.tri e 0)) (readSimplex (Square.tri e 1))
    ?_ ?_ ?_ ?_ ?_ a
  · rw [readFace,Square.bottom,hp,← readLeg]
    unfold e
    rw [src,ev,(Mot.MappingUniversal.mem m).1]
  · rw [readFace,Square.top,hq,← readLeg]
    unfold e
    rw [tgt,ev,(Mot.MappingUniversal.mem m).2]
  · rw [readFace,Square.left,← MotMappingPointwise.readIdent]
    apply congrArg readSimplex
    apply uncurry_injective
    unfold e act
    rw [uncurry_natural_right,uncurry_natural_right,Category.assoc,legStart,SSet.comp_const,
      MotMappingPointwise.ident,uncurry_curry]
  · rw [readFace,readFace,Square.seam]
  · rw [readFace,Square.right]
    unfold e act
    rw [Category.assoc,← Functor.map_comp,legTarget]
    exact readAct _ _

include h in
theorem componentSurj (c : Vertex (Mot.cocones F)) (hc : Mot.IsColimit F c)
    (l : ∀ j : Vertex K, Edge (F.app _ j) (apex F c)) (hl : ∀ j, Filtered.Leg c j (l j))
    (a : π₀ (Filtered.Obj (apex F c))) :
    ∃ j x, mapπ₀ (Filtered.action (l j)) x = a := by
  have := MotMappingCore.spaces.{u}.1
  have := MotMappingCore.exponentials.2 K Spaces.{u}
  have : (Mot.cocones F).Quasicategory := Pointwise.pathsQuasi _ _
  obtain ⟨R,η,t⟩ := MotKan.replacement.{u}
  let B := rawColimit F h
  let X : Space.{u} := ⟨R.obj B,(t B).2.1⟩
  obtain ⟨d,hd,w,v⟩ := canonical F h X (η.app B) (t B).1
  obtain ⟨m,_⟩ := obtainArrow (hd c)
  have good : Pointwise.Good (apexEdge F m).edge :=
    Pointwise.good_map (base (fixedDiagram F) (diagonal K Spaces))
      (MotMappingPointwise.goodBetween 0 (x := d) (y := c) hd hc (m ≫ forgetEndpoints d c)
        (Mot.MappingUniversal.mem m).1 (Mot.MappingUniversal.mem m).2)
  obtain ⟨b,hb⟩ := ontoGood (apexEdge F m) good a
  suffices ∀ y : Vertex Spaces.{u}, apex F d = y →
      (∀ b' : π₀ (Filtered.Obj y), ∃ (j : Vertex K) (p : Edge (F.app _ j) y),
        p.edge = (Filtered.prism d).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),K.σ 0 j) ∧
        ∃ x, mapπ₀ (Filtered.action p) x = b') →
      ∃ j x, mapπ₀ (Filtered.action (l j)) x = a by
    apply this (vertex X) w
    intro b'
    obtain ⟨j,x,hx⟩ := rawComponents F h X (η.app B) (t B).1 b'
    obtain ⟨p,hp,r⟩ := v j
    exact ⟨j,p,hp,x,by erw [r]; exact hx⟩
  intro y hy h'
  subst y
  obtain ⟨j,p,hp,x,hx⟩ := h' b
  exact ⟨j,x,(piLegs F j m p (l j) hp (hl j) x).symm.trans (by rw [hx,hb])⟩

namespace Cover
variable {I : Type u} [Preorder I] [IsFiltered I] [IsDirectedOrder I]
  (A : Cover K I) {κ : Cardinal.{u}} [hκ : Fact κ.IsRegular] [IsCardinalFiltered I κ]

include hκ in
lemma localSphere (Y : Space.{u}) (q : rawColimit F h ⟶ Y.val) (hq : anodyneExtensions q)
    (j : Vertex K) {n : ℕ} (x : Vertex (Filtered.Obj (F.app _ j)))
    (a : sphereRep n ((insert F h j ≫ q).app _ x)) :
    ∃ (r : I) (hj : j ∈ (A.U r).obj (op ⦋0⦌)) (Z : Space.{u})
      (e : (A.diagram F).obj r ⟶ Z.val) (v : Z.val ⟶ Y.val)
      (b : sphereRep n ((A.localInsert F r ⟨j,hj⟩ ≫ e).app _ x))
      (H : Δ[n] ⊗ Δ[1] ⟶ Y.val),
      anodyneExtensions e ∧ e ≫ v = (A.cocone F h).ι.app r ≫ q ∧
      ι₀ ≫ H = a.val ∧ ι₁ ≫ H = b.val ≫ v ∧
      (∂Δ[n].ι ▷ _) ≫ H = SSet.const ((insert F h j ≫ q).app _ x) := by
  have : Y.val.KanComplex := Y.property
  obtain ⟨i,hi⟩ := A.mem j
  let t : Vertex (A.U i) := ⟨j,hi⟩
  let p := A.localInsert F i t
  have l : p ≫ (A.cocone F h).ι.app i = insert F h j :=
    move_insert F h (A.U i) (A.small i) t
  have w : SSet.const (p.app _ x) ≫ (A.cocone F h).ι.app i ≫ q = ∂Δ[n].ι ≫ a.val := by
    rw [a.property,SSet.const_comp,← l]
    rfl
  obtain ⟨r,f,Z,e,v,b,H,he,hv,hb,h₀,h₁,h₂⟩ := Strict.kanRealize (A.isColimit F h) q hq
    (κ := κ) (hasCardinalLT_of_finite _ κ hκ.out.aleph0_le)
    (hasCardinalLT_of_finite _ κ hκ.out.aleph0_le) ∂Δ[n].ι _ a.val w
  let hj := A.mono (leOfHom f) _ hi
  have m : p ≫ (A.diagram F).map f = A.localInsert F r ⟨j,hj⟩ :=
    move_part F _ _ _ _ (A.mono (leOfHom f)) t
  refine ⟨r,hj,Z,e,v,⟨b,?_⟩,H,he,hv,h₀,h₁,?_⟩
  · erw [hb,SSet.const_comp,← m]
    rfl
  · rw [h₂,a.property,SSet.comp_const]

omit [IsFiltered I] [IsDirectedOrder I] in
lemma sphereAtStage (r : I) (Z : Space.{u}) (e : (A.diagram F).obj r ⟶ Z.val)
    (he : anodyneExtensions e) (c : Vertex (Mot.cocones (A.U r).ι))
    (j : Vertex (A.U r)) {n : ℕ} (x : Vertex (Filtered.Obj ((A.part F r).app _ j)))
    (a : sphereRep n ((A.localInsert F r j ≫ e).app _ x)) :
    ∀ (f : Edge j.val (apex (A.U r).ι c)),
      f.edge = (uncurry (legs (A.U r).ι c)).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),(A.U r).toSSet.σ 0 j) →
    ∃ (p : Z.val ⟶ Filtered.Obj (F.app _ (apex (A.U r).ι c)))
      (b : sphereRep n ((Filtered.action (f.map F)).app _ x)),
      encode (coconeEquiv (A.part F r) (A.small r) ((F.app _ (apex (A.U r).ι c)).ob 0)
        (e ≫ p)) = stagePrism F (A.U r).ι c ∧
      b.val = a.val ≫ p ∧ Filtered.action (f.map F) = A.localInsert F r j ≫ e ≫ p := by
  intro f hf
  let y := F.app _ (apex (A.U r).ι c)
  obtain ⟨g,hg⟩ := (coconeEquiv (A.part F r) (A.small r) (y.ob 0)).surjective
    (decode (stagePrism F (A.U r).ι c))
  have : (y.ob 0).val.KanComplex := (y.ob 0).property
  obtain ⟨p,hp⟩ := MotMappingCore.extendKan _ he g
  have v : encode (coconeEquiv (A.part F r) (A.small r) (y.ob 0) (e ≫ p)) =
      stagePrism F (A.U r).ι c := by erw [hp,hg,encode_decode]
  have w : Filtered.action (f.map F) = A.localInsert F r j ≫ e ≫ p := by
    apply insert_action (A.part F r) (A.small r) j y (e ≫ p) (f.map F)
    refine Eq.trans ?_ (ConcreteCategory.congr_hom
      (NatTrans.congr_app (congrArg Subtype.val v) _) (vertical j)).symm
    erw [Edge.map_edge,hf]
    rfl
  refine ⟨p,⟨a.val ≫ p,?_⟩,v,rfl,w⟩
  erw [← Category.assoc,a.property,SSet.const_comp,w]
  rfl

end Cover
end GeoVolumeTwo.MotFiltered.Pieces

/-! ## Changing representatives along a prescribed path -/
namespace GeoVolumeTwo.MotFiltered.Pieces
open GeoVolumeTwo.Mot SSet CartesianMonoidalCategory MonoidalClosed MotMappingCore

lemma liftPath {A B Y : SSet.{u}} [Y.KanComplex] (i : A ⟶ B) (hi : anodyneExtensions i)
    (f g : B ⟶ Y) (p : A ⟶ Mapping Δ[1] Y)
    (l : p ≫ evalAt _ 1 0 = i ≫ f) (r : p ≫ evalAt _ 1 1 = i ≫ g) :
    ∃ q : B ⟶ Mapping Δ[1] Y, i ≫ q = p ∧ q ≫ evalAt _ 1 0 = f ∧ q ≫ evalAt _ 1 1 = g := by
  obtain ⟨q,hq,u,v⟩ := pathExtension i hi f g p ((end_uncurry p 0).trans l) ((end_uncurry p 1).trans r)
  exact ⟨q,hq,(end_uncurry q 0).symm.trans u,(end_uncurry q 1).symm.trans v⟩

lemma along_iff {Y : SSet.{u}} {n : ℕ} {p : Δ[1] ⟶ Y} {z a : Δ[n] ⟶ Y} :
    Filtered.Along p z a ↔
      ∃ q : Δ[n] ⟶ Mapping Δ[1] Y, q ≫ evalAt _ 1 0 = z ∧ q ≫ evalAt _ 1 1 = a ∧
        ∂Δ[n].ι ≫ q = SSet.const (Named p) := by
  constructor
  · rintro ⟨H,l,r,k⟩
    refine ⟨curry ((β_ _ _).hom ≫ H),?_,?_,?_⟩
    · rw [← end_uncurry,uncurry_curry]
      exact l
    · rw [← end_uncurry,uncurry_curry]
      exact r
    · apply uncurry_injective
      rw [constName,name,uncurry_natural_left,uncurry_natural_left,uncurry_curry,uncurry_curry]
      exact congrArg ((β_ _ _).hom ≫ ·) k
  · rintro ⟨q,l,r,k⟩
    refine ⟨(β_ _ _).hom ≫ uncurry q,?_,?_,?_⟩
    · exact (end_uncurry q 0).trans l
    · exact (end_uncurry q 1).trans r
    · have e := congrArg uncurry k
      rw [constName,name,uncurry_natural_left,uncurry_natural_left,uncurry_curry] at e
      exact congrArg ((β_ _ _).hom ≫ ·) e

private lemma along_move {Y : SSet.{u}} [Y.KanComplex] {n : ℕ} {y : Vertex Y}
    {a b : sphereRep n y} {p : Δ[1] ⟶ Y} {z : Δ[n] ⟶ Y} (h : Filtered.Along p z a.val)
    (i j : Fin 2) (H : Δ[n] ⊗ Δ[1] ⟶ Y)
    (l : MotKan.endpoint _ i ≫ H = a.val) (r : MotKan.endpoint _ j ≫ H = b.val)
    (k : (∂Δ[n].ι ▷ _) ≫ H = SSet.const y) : Filtered.Along p z b.val := by
  obtain ⟨q,h₀,h₁,hp⟩ := along_iff.mp h
  let d := ends (evalAt Y 1 0) (evalAt Y 1 1)
  have := endsFibration Y
  let V := ends (fst _ _ ≫ z) H
  have hq : q ≫ d = MotKan.endpoint _ i ≫ V :=
    CartesianMonoidalCategory.hom_ext _ _ h₀ (h₁.trans l.symm)
  have hs : (fst _ _ ≫ ∂Δ[n].ι ≫ q) ≫ d = (∂Δ[n].ι ▷ _) ≫ V := by
    apply CartesianMonoidalCategory.hom_ext
    · change (fst _ _ ≫ ∂Δ[n].ι ≫ q) ≫ evalAt _ 1 0 = fst _ _ ≫ ∂Δ[n].ι ≫ z
      rw [Category.assoc,Category.assoc,h₀]
    · change (fst _ _ ≫ ∂Δ[n].ι ≫ q) ≫ evalAt _ 1 1 = (∂Δ[n].ι ▷ _) ≫ H
      rw [Category.assoc,Category.assoc,h₁,a.property,SSet.comp_const,k]
  obtain ⟨M,_,m,v⟩ := MotKan.prism (SSet.boundary n) d i q _ V hq hs rfl
  apply along_iff.mpr
  have w := congrArg (MotKan.endpoint _ j ≫ ·) v
  refine ⟨MotKan.endpoint _ j ≫ M, congrArg (· ≫ fst _ _) w,
    (congrArg (· ≫ snd _ _) w).trans r,?_⟩
  change (MotKan.endpoint _ j ≫ (∂Δ[n].ι ▷ _)) ≫ M = _
  rw [Category.assoc,m]
  exact hp

lemma along_change {Y : SSet.{u}} [Y.KanComplex] {n : ℕ} {y : Vertex Y}
    {a b : sphereRep n y} (e : (Quot.mk _ a : homotopyGroup n y) = Quot.mk _ b)
    {p : Δ[1] ⟶ Y} {z : Δ[n] ⟶ Y} (h : Filtered.Along p z a.val) : Filtered.Along p z b.val := by
  let P : homotopyGroup n y → Prop :=
    Quot.lift (fun c : sphereRep n y => Filtered.Along p z c.val) (by
      intro c d w
      obtain ⟨H,l,r,k⟩ := w
      exact propext ⟨fun t => along_move t 0 1 H l r k, fun t => along_move t 1 0 H r l k⟩)
  exact (congrArg P e).mp h



lemma along_of_path {Z Y:SSet.{u}} {n:ℕ} {z:Vertex Z} (b:sphereRep n z)
    (q:Z ⟶ Mapping Δ[1] Y) (f g:Z ⟶ Y)
    (l:q ≫ evalAt _ 1 0 = f) (r:q ≫ evalAt _ 1 1 = g)
    (p:Δ[1] ⟶ Y) (hp:q.app _ z = Named p) :
    Filtered.Along p (b.val ≫ f) (b.val ≫ g) := by
  refine along_iff.mpr ⟨b.val ≫ q,?_,?_,?_⟩
  · rw [Category.assoc,l]
  · rw [Category.assoc,r]
  · rw [← Category.assoc,b.property,SSet.const_comp,hp]

open FilteredTriangle (side)

lemma diagonal_leg {K:SSet.{u+1}} {A:K ⟶ Spaces.{u}} {X Y:Vertex Spaces.{u}}
    (T:K ⊗ Δ[2] ⟶ Spaces.{u}) (h:Edge X Y) (H:FilteredTriangle.Leg A X)
    (h₁:H.val = side T 2)
    (h₂:side T 0 = snd _ _ ≫ fst _ _ ≫ SSet.yonedaEquiv.symm h.edge) :
    ∃ G:FilteredTriangle.Leg A Y, G.val = side T 1 := by
  have a : MappingCore.atEnd 0 (𝟙_ SSet.{u+1}) ≫ fst _ _ =
      SSet.const (stdSimplex.const 0 0 _) ≫ stdSimplex.δ (1 : Fin 2) := by
    rw [stdSimplex.δ_one_eq_const,SSet.comp_const]
    rfl
  have b : MappingCore.atEnd 1 (𝟙_ SSet.{u+1}) ≫ fst _ _ =
      SSet.const (stdSimplex.const 0 0 _) ≫ stdSimplex.δ (0 : Fin 2) := by
    rw [stdSimplex.δ_zero_eq_const,SSet.comp_const]
    rfl
  have c : stdSimplex.{u+1}.δ 1 ≫ stdSimplex.δ (1 : Fin 3) =
      stdSimplex.δ 1 ≫ stdSimplex.δ (2 : Fin 3) :=
    (stdSimplex.δ_comp_δ (i:=1) (j:=1) (by decide)).symm
  have d : stdSimplex.{u+1}.δ 0 ≫ stdSimplex.δ (1 : Fin 3) =
      stdSimplex.δ 0 ≫ stdSimplex.δ (0 : Fin 3) :=
    stdSimplex.δ_comp_δ (i:=0) (j:=0) (by decide)
  refine ⟨⟨side T 1,?_,?_⟩, rfl⟩
  · rw [← H.property.1,h₁]
    unfold side
    rw [← Category.assoc,← Category.assoc,← whiskerLeft_comp,← whiskerLeft_comp,
      ← Category.assoc,← Category.assoc,a,Category.assoc,Category.assoc,c]
  · have e : (K ◁ MappingCore.atEnd 1 (𝟙_ SSet)) ≫ side T 1 =
        (K ◁ MappingCore.atEnd 1 (𝟙_ SSet)) ≫ side T 0 := by
      unfold side
      rw [← Category.assoc,← Category.assoc,← whiskerLeft_comp,← whiskerLeft_comp,
        ← Category.assoc,← Category.assoc,b,Category.assoc,Category.assoc,d]
    rw [e,h₂]
    change snd K (𝟙_ SSet) ≫ (MappingCore.atEnd 1 _ ≫ fst _ _) ≫ SSet.yonedaEquiv.symm h.edge = _
    rw [b,Category.assoc,h.δ_zero_yonedaEquiv_symm,SSet.const_comp,SSet.comp_const,SSet.comp_const]
    have h₃ : stdSimplex.const 0 0 (Opposite.op ⦋0⦌) = stdSimplex.objEquiv.{u+1}.symm (𝟙 ⦋0⦌) := by
      apply stdSimplex.obj₀Equiv.injective
      exact Fin.ext (by omega)
    rw [h₃]
    exact congrArg (SSet.const (X := K ⊗ 𝟙_ SSet)) (SSet.yonedaEquiv.apply_symm_apply Y)
end GeoVolumeTwo.MotFiltered.Pieces

/-! ## The two triangles of the cocone on a stage transition -/

namespace GeoVolumeTwo.MotFiltered.Pieces
open GeoVolumeTwo.Mot SSet MonoidalClosed CartesianMonoidalCategory
open FilteredTriangle (side marked)
variable {J K : SSet.{u+1}} (F : K ⟶ Spaces.{u}) (G : J ⟶ K)
    (d : Vertex (Mot.cocones G)) (c : Vertex (Mot.cocones F))

private def tileFor {M : SSet.{u+1}} (a b : M ⟶ Δ[1]) : J ⊗ M ⟶ Spaces.{u} :=
  CartesianMonoidalCategory.lift (snd _ _ ≫ a)
    (CartesianMonoidalCategory.lift (snd _ _ ≫ b) (fst _ _) ≫ uncurry (legs G d)) ≫
        Filtered.prism c

private lemma sideTile (a b : Fin 2) (i : Fin 3) :
    side (tileFor F G d c (stdSimplex.σ a) (stdSimplex.σ b)) i =
      (J ◁ fst _ _) ≫ tileFor F G d c (stdSimplex.δ i ≫ stdSimplex.σ a)
        (stdSimplex.δ i ≫ stdSimplex.σ b) := by rfl

private lemma faceTick (a : Fin 2) (i : Fin 3)
    (v : ⦋1⦌ ⟶ ⦋1⦌) (h : SimplexCategory.δ i ≫ SimplexCategory.σ a = v) :
    stdSimplex.δ.{u} i ≫ stdSimplex.σ a = stdSimplex.map v := by
  rw [← h,Functor.map_comp]; rfl

private lemma tickConst (i : Fin 2) :
    stdSimplex.{u}.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ i) =
      SSet.const (X := Δ[1]) (stdSimplex.obj₀Equiv.symm i) := by
  rfl

private lemma tileMark (j : Vertex J) (f : Edge (G.app _ j) (apex G d))
    (hf : f.edge = (uncurry (legs G d)).app _
      (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),J.σ 0 j)) (a b : Fin 2) :
    marked (tileFor F G d c (stdSimplex.σ a) (stdSimplex.σ b)) j =
      (Filtered.prism c).app _ ((Δ[1] : SSet.{u+1}).σ a
        (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)),K.σ b f.edge) := by
  erw [hf,← SSet.σ_naturality_apply (uncurry (legs G d)) b]
  apply congrArg ((Filtered.prism c).app _)
  exact Prod.ext rfl (congrArg ((uncurry (legs G d)).app _) (Prod.ext rfl (by
    change J.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op j =
      J.map (SimplexCategory.σ b).op (J.map (SimplexCategory.σ (0 : Fin 1)).op j)
    have h : SimplexCategory.const ⦋2⦌ ⦋0⦌ 0 =
        SimplexCategory.σ b ≫ SimplexCategory.σ 0 := by fin_cases b <;> decide
    rw [h,op_comp,Functor.map_comp]; rfl)))

private lemma coconeSquaresAux (l : Edge (F.app _ (apex G d)) (apex F c))
    (hl : Filtered.Leg c (apex G d) l)
    (h₀ : MappingCore.atEnd 0 J ≫ uncurry (legs G d) = G)
    (h₁ : MappingCore.atEnd 1 J ≫ uncurry (legs G d) = SSet.const (apex G d))
    (k₀ : MappingCore.atEnd 0 K ≫ Filtered.prism c = F)
    (k₁ : MappingCore.atEnd 1 K ≫ Filtered.prism c = SSet.const (apex F c)) :
    ∃ U L : J ⊗ Δ[2] ⟶ Spaces.{u},
      side U 2 = (G ▷ _) ≫ FilteredTransfer.reordered F c ∧
      side L 2 = (J ◁ fst _ _) ≫ (β_ _ _).hom ≫ uncurry (legs G d) ≫ F ∧
      side U 1 = side L 1 ∧
      side U 0 = snd _ _ ≫ fst _ _ ≫ SSet.yonedaEquiv.symm (Edge.id (apex F c)).edge ∧
      side L 0 = snd _ _ ≫ fst _ _ ≫ SSet.yonedaEquiv.symm l.edge ∧
      ∀ (j : Vertex J) (f : Edge (G.app _ j) (apex G d)),
        f.edge = (uncurry (legs G d)).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),J.σ 0 j) →
        marked U j = (Filtered.prism c).app _
          ((Δ[1] : SSet.{u+1}).σ 1 (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)),K.σ 0 f.edge) ∧
        marked L j = (Filtered.prism c).app _
          ((Δ[1] : SSet.{u+1}).σ 0 (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)),K.σ 1 f.edge) := by
  refine ⟨tileFor F G d c (stdSimplex.σ 1) (stdSimplex.σ 0),
    tileFor F G d c (stdSimplex.σ 0) (stdSimplex.σ 1),?_,?_,?_,?_,?_,fun j f hf =>
    ⟨tileMark F G d c j f hf 1 0,tileMark F G d c j f hf 0 1⟩⟩
  · rw [sideTile, faceTick 1 2 (𝟙 _) (by decide),
      faceTick 0 2 (SimplexCategory.const _ _ 0) (by decide), CategoryTheory.Functor.map_id, tickConst]
    unfold tileFor
    have a : CartesianMonoidalCategory.lift (snd J Δ[1] ≫ SSet.const (stdSimplex.obj₀Equiv.symm 0))
        (fst _ _) ≫ uncurry (legs G d) = fst J Δ[1] ≫ G := by
      exact congrArg (fst J Δ[1] ≫ ·) h₀
    rw [a]; rfl
  · rw [sideTile, faceTick 0 2 (SimplexCategory.const _ _ 0) (by decide),
      faceTick 1 2 (𝟙 _) (by decide), CategoryTheory.Functor.map_id, tickConst]
    exact congrArg (fun p => (J ◁ fst Δ[1] (𝟙_ SSet)) ≫ (β_ _ _).hom ≫ uncurry (legs G d) ≫ p) k₀
  · rw [sideTile, sideTile, faceTick 0 1 (𝟙 _) (by decide),faceTick 1 1 (𝟙 _) (by decide)]
  · rw [sideTile,faceTick 1 0 (SimplexCategory.const _ _ 1) (by decide),
      faceTick 0 0 (𝟙 _) (by decide), CategoryTheory.Functor.map_id,tickConst]
    have a : SSet.yonedaEquiv.symm (Edge.id (apex F c)).edge =
        SSet.const (apex F c) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      have hσ : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 := by decide
      change _ = Spaces.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (apex F c)
      rw [hσ]; rfl
    rw [a]
    have e : tileFor F G d c (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) =
        SSet.const (apex F c) := by
      have b := congrArg (((β_ J Δ[1]).hom ≫ uncurry (legs G d)) ≫ ·) k₁
      rw [comp_const] at b
      exact b
    rw [e,comp_const,comp_const,comp_const]
  · rw [sideTile,faceTick 1 0 (SimplexCategory.const _ _ 1) (by decide),
      faceTick 0 0 (𝟙 _) (by decide), CategoryTheory.Functor.map_id,tickConst]
    have a : SSet.yonedaEquiv.symm l.edge =
        CartesianMonoidalCategory.lift (𝟙 Δ[1]) (SSet.const (apex G d)) ≫ Filtered.prism c := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply,SSet.yonedaEquiv_comp]
      have hσ : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 := by decide
      unfold Filtered.Leg at hl
      rw [hl,← show K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (apex G d) = K.σ 0 (apex G d)
        from by rw [hσ]; rfl]
      rfl
    unfold tileFor
    have b : CartesianMonoidalCategory.lift (snd J Δ[1] ≫ SSet.const (stdSimplex.obj₀Equiv.symm 1))
        (fst _ _) ≫ uncurry (legs G d) = fst J Δ[1] ≫ SSet.const (apex G d) := by
      rw [← h₁]; rfl
    rw [b,a]; rfl

lemma coconeSquares (l : Edge (F.app _ (apex G d)) (apex F c))
    (hl : Filtered.Leg c (apex G d) l) :
    ∃ U L : J ⊗ Δ[2] ⟶ Spaces.{u},
      side U 2 = (G ▷ _) ≫ FilteredTransfer.reordered F c ∧
      side L 2 = (J ◁ fst _ _) ≫ (β_ _ _).hom ≫ uncurry (legs G d) ≫ F ∧
      side U 1 = side L 1 ∧
      side U 0 = snd _ _ ≫ fst _ _ ≫ SSet.yonedaEquiv.symm (Edge.id (apex F c)).edge ∧
      side L 0 = snd _ _ ≫ fst _ _ ≫ SSet.yonedaEquiv.symm l.edge ∧
      ∀ (j : Vertex J) (f : Edge (G.app _ j) (apex G d)),
        f.edge = (uncurry (legs G d)).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),J.σ 0 j) →
        marked U j = (Filtered.prism c).app _
          ((Δ[1] : SSet.{u+1}).σ 1 (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)),K.σ 0 f.edge) ∧
        marked L j = (Filtered.prism c).app _
          ((Δ[1] : SSet.{u+1}).σ 0 (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)),K.σ 1 f.edge) := by
  exact coconeSquaresAux F G d c l hl
    (legSide d 0 G (congrArg Prod.fst d.property).symm)
    (legSide d 1 (SSet.const (X := J) (apex G d))
      ((show (evalAt _ 1 1).app _ d.val.2 = (diagonal J _).app _ d.val.1 from
        (congrArg Prod.snd d.property).symm).trans (MotMappingCore.diagonalNamed _ _)))
    (legSide c 0 F (congrArg Prod.fst c.property).symm)
    (legSide c 1 (SSet.const (X := K) (apex F c))
      ((show (evalAt _ 1 1).app _ c.val.2 = (diagonal K _).app _ c.val.1 from
        (congrArg Prod.snd c.property).symm).trans (MotMappingCore.diagonalNamed _ _)))

end GeoVolumeTwo.MotFiltered.Pieces


/-! ## Reading the triangle comparison on the weight -/

namespace GeoVolumeTwo.MotFiltered.Pieces
open GeoVolumeTwo.Mot MotMappingExistence MotMappingExistence.Crossing
open SSet Opposite Coend MonoidalClosed CartesianMonoidalCategory
open MotMappingEnriched (edgeFlag)
variable {K J : SSet.{u+1}} {F : K ⟶ Spaces.{u}} {h : Small.{u} K.N}
  {X Y : Vertex Spaces.{u}}

/-- The full coherent prism classified by a map on the weight. -/
def encoded (p : rawColimit F h ⟶ Filtered.Obj X) : FilteredTriangle.Cell K ⟶ Spaces.{u} :=
  (encode (coconeEquiv F h (X.ob 0) p)).val

lemma classifyLeg (h : Small.{u} K.N) (H : FilteredTriangle.Leg F X) :
    ∃ p : rawColimit F h ⟶ Filtered.Obj X, encoded (X := X) p = H.val := by
  revert H
  rw [MotMappingEnriched.vertex_eq X]
  intro H
  obtain ⟨p,e⟩ := (coconeEquiv F h (X.ob 0)).surjective (decode H)
  exact ⟨p,congrArg Subtype.val (show encode (coconeEquiv F h (X.ob 0) p) = H by
    rw [e,encode_decode])⟩

lemma legEncoded (p : rawColimit F h ⟶ Filtered.Obj X) :
    ∃ H : FilteredTriangle.Leg F X, encoded (X := X) p = H.val := by
  have e := MotMappingEnriched.vertex_eq X
  let H := encode (coconeEquiv F h (X.ob 0) p)
  refine ⟨⟨H.val,H.property.1,?_⟩,rfl⟩
  exact H.property.2.trans (congrArg (fun a => fst K pt ≫ SSet.const (X := K) a) e.symm)

lemma encoded_at (p : rawColimit F h ⟶ Filtered.Obj X) (H : FilteredTriangle.Leg F X)
    (w : encoded (X := X) p = H.val) {n} (z : At K pt n) {a b : Index n} {m} {s : Flag n m}
    (d : Admissible a b s) (i : time z a = 0) (j : time z b = 1) :
    HEq ((coconeEquiv F h (X.ob 0) p).send z d i j)
      (run ((H.val.app _ z).act a b m s d)) := by
  rw [← w]
  exact (cross _ z d i j).symm

lemma encoded_same (p : rawColimit F h ⟶ Filtered.Obj X) (q : rawColimit F h ⟶ Filtered.Obj Y)
    (H : FilteredTriangle.Leg F X) (G : FilteredTriangle.Leg F Y)
    (w : encoded (X := X) p = H.val) (v : encoded (X := Y) q = G.val)
    {B : SSet.{u}} (f : Filtered.Obj X ⟶ B) (g : Filtered.Obj Y ⟶ B) :
    FilteredTriangle.SameAfter H f G g ↔ p ≫ f = q ≫ g := by
  constructor
  · intro e
    ext m y
    obtain ⟨n,z,a,b,s,d,i,j,x,rfl⟩ := tokens (F := F) (m := m.unop) h y
    obtain ⟨l,r,hl,hr,u⟩ := e z d i j
    have eq₁ := eq_of_heq (hl.trans (encoded_at p H w z d i j).symm)
    have eq₂ := eq_of_heq (hr.trans (encoded_at q G v z d i j).symm)
    have t := u x
    erw [eq₁,eq₂,read_token,read_token] at t
    exact t
  · intro e n z a b m s d i j
    refine ⟨_,_,encoded_at p H w z d i j,encoded_at q G v z d i j,fun x => ?_⟩
    erw [read_token,read_token]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e _) (token F h z d i j x)

lemma restrict_encoded (p : rawColimit F h ⟶ Filtered.Obj X)
    (G : J ⟶ K) (l : Small.{u} J.N) :
    encoded (F := G ≫ F) (X := X) (move F h G l ≫ p) = (G ▷ _) ≫ encoded (X := X) p := by
  have e : coconeEquiv (G ≫ F) l (X.ob 0) (move F h G l ≫ p) =
      restrict G (coconeEquiv F h (X.ob 0) p) := by
    apply Bridge.ext
    intro n z a b m s d i j x
    refine (read_token (X := X.ob 0) l (move F h G l ≫ p) z d i j x).trans ?_
    refine (congrArg (p.app _) (move_token (F := F) h G l z d i j x)).trans ?_
    exact (read_token (X := X.ob 0) h p (push G z) d i j x).symm
  unfold encoded
  erw [e]
  ext n x
  rfl

lemma encoded_action (p : rawColimit F h ⟶ Filtered.Obj X)
    (j : Vertex K) (v : Edge (F.app _ j) X)
    (hv : v.edge = (encoded (X := X) p).app _ (vertical j)) :
    Filtered.action v = insert F h j ≫ p := insert_action F h j X p v hv

lemma coconeMap (h : Small.{u} K.N) (c : Vertex (Mot.cocones F)) :
    ∃ g : rawColimit F h ⟶ Filtered.Obj (apex F c),
      encoded (X := apex F c) g = FilteredTransfer.reordered F c := by
  apply classifyLeg h (X := apex F c) (F := F) ⟨FilteredTransfer.reordered F c,?_⟩
  have a := legSide c 0 F (congrArg Prod.fst c.property).symm
  have b := legSide c 1 (SSet.const (X := K) (apex F c))
    ((show (evalAt _ 1 1).app _ c.val.2 = (diagonal K _).app _ c.val.1 from
      (congrArg Prod.snd c.property).symm).trans (MotMappingCore.diagonalNamed _ _))
  constructor
  · exact congrArg (fst K pt ≫ ·) a
  · exact congrArg (fst K pt ≫ ·) b

lemma colimitTransfer {c d : Vertex (Mot.cocones F)} (hc : Mot.IsColimit F c)
    (hd : Mot.IsColimit F d) (h : Small.{u} K.N) (u : apex F d = X)
    (p : rawColimit F h ⟶ Filtered.Obj X) (hp : encoded (X := X) p = FilteredTransfer.reordered F d)
    (t : Filtered.Obj X ⟶ Filtered.Obj (apex F c))
    (ht : encoded (X := apex F c) (p ≫ t) = FilteredTransfer.reordered F c)
    (n : ℕ) (x : Vertex (Filtered.Obj X)) :
    Function.Bijective (onGroup t (n+1) x) := by
  subst X
  obtain ⟨H,r⟩ := legEncoded (X := apex F d) p
  obtain ⟨G,s⟩ := legEncoded (X := apex F c) (p ≫ t)
  apply MotFilteredTransfer.transfer h F d c hd hc H G (r.symm.trans hp) (s.symm.trans ht) t _ n x
  exact (encoded_same p (p ≫ t) H G r s t (𝟙 _)).mpr (Category.comp_id _).symm

open FilteredTriangle (side marked)

set_option maxHeartbeats 650000 in
/-- Apply the pointed composition theorem and extend the resulting path in
the weight to a path between prescribed extensions of its endpoints. -/
lemma triangleAlong {Z : SSet.{u}} (i : rawColimit F h ⟶ Z) (hi : anodyneExtensions i)
    (T : K ⊗ Δ[2] ⟶ Spaces.{u}) (u : Edge X Y)
    (f : Z ⟶ Filtered.Obj X) (g : Z ⟶ Filtered.Obj Y)
    (l : encoded (X := X) (i ≫ f) = side T 2)
    (r : encoded (X := Y) (i ≫ g) = side T 1)
    (a : side T 0 = snd _ _ ≫ fst _ _ ≫ SSet.yonedaEquiv.symm u.edge)
    (j : Vertex K) (x : Vertex (Filtered.Obj (F.app _ j))) {n : ℕ}
    (b : sphereRep n ((insert F h j ≫ i).app _ x)) :
    ∃ (p : Δ[1] ⟶ Filtered.Obj Y) (z : Vertex ((marked T j).ob 0).val),
      HEq z x ∧ HEq p (Filtered.track (marked T j) z) ∧
        Filtered.Along p (b.val ≫ g) (b.val ≫ f ≫ Filtered.action u) := by
  obtain ⟨H,v⟩ := legEncoded (X := X) (i ≫ f)
  obtain ⟨G,w⟩ := legEncoded (X := Y) (i ≫ g)
  obtain ⟨W,e,R,m₀,m₁,vx,z,p,hv,hz,hp,hx⟩ :=
    MotFilteredTriangle.triangle h T u H G (v.symm.trans l) (w.symm.trans r) a j x
  obtain ⟨d,hd⟩ := classifyLeg h R
  have t₀ := (encoded_same d (i ≫ g) R G hd w (eqToHom e ≫ evalAt _ 1 0) (𝟙 _)).mp m₀
  have t₁ := (encoded_same d (i ≫ f) R H hd v (eqToHom e ≫ evalAt _ 1 1)
    (Filtered.action u)).mp m₁
  have : (Filtered.Obj Y).KanComplex := (Y.ob 0).property
  obtain ⟨q,hq,q₀,q₁⟩ := liftPath i hi g (f ≫ Filtered.action u) (d ≫ eqToHom e)
    (by rw [Category.assoc,t₀,Category.comp_id]) (by rw [Category.assoc,t₁,Category.assoc])
  refine ⟨p,z,hz,hp,along_of_path b q g _ q₀ q₁ p ?_⟩
  have k := encoded_action d j vx (hv.trans (congrArg (fun y => y.app (op ⦋1⦌) (vertical j)) hd.symm))
  have eq : (insert F h j ≫ i) ≫ q = Filtered.action vx ≫ eqToHom e := by
    rw [k,Category.assoc,hq,Category.assoc]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app eq _) x).trans hx

lemma squareRep (G : J ⟶ K) (s : Small.{u} J.N)
    (d : Vertex (Mot.cocones G)) (c : Vertex (Mot.cocones F))
    (l : Edge (F.app _ (apex G d)) (apex F c)) (hl : Filtered.Leg c (apex G d) l)
    {Z : SSet.{u}} (i : rawColimit (G ≫ F) s ⟶ Z) (hi : anodyneExtensions i)
    (u : Z ⟶ Filtered.Obj (apex F c)) (v : Z ⟶ Filtered.Obj (F.app _ (apex G d)))
    (hu : encoded (X := apex F c) (i ≫ u) = (G ▷ _) ≫ FilteredTransfer.reordered F c)
    (hv : encoded (X := F.app _ (apex G d)) (i ≫ v) = (stagePrism F G d).val)
    (j : Vertex J) (e : Edge (G.app _ j) (apex G d))
    (he : e.edge = (uncurry (legs G d)).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), J.σ 0 j))
    (x : Vertex (Filtered.Obj ((G ≫ F).app _ j))) {n : ℕ}
    (b : sphereRep n ((insert (G ≫ F) s j ≫ i).app _ x)) :
    Filtered.Represents c e x (b.val ≫ u) ((b.val ≫ v) ≫ Filtered.action l) := by
  obtain ⟨U,L,u₂,l₂,diag,u₀,l₀,mark⟩ := coconeSquares F G d c l hl
  obtain ⟨H,w⟩ := legEncoded (X := apex F c) (i ≫ u)
  have top : encoded (X := apex F c) (i ≫ u) = side U 2 := hu.trans u₂.symm
  have bot : encoded (X := F.app _ (apex G d)) (i ≫ v) = side L 2 := hv.trans l₂.symm
  obtain ⟨D,hD⟩ := diagonal_leg U (Edge.id (apex F c)) H (w.symm.trans top) u₀
  obtain ⟨p,hp⟩ := classifyLeg s D
  have : (Filtered.Obj (apex F c)).KanComplex := ((apex F c).ob 0).property
  obtain ⟨g,hg⟩ := MotMappingCore.extendKan _ hi p
  have mid : encoded (X := apex F c) (i ≫ g) = side U 1 :=
    (congrArg (encoded (X := apex F c)) hg).trans (hp.trans hD)
  obtain ⟨a,r,hr,ha,h₁⟩ := triangleAlong i hi U (Edge.id (apex F c)) u g top mid u₀ j x b
  obtain ⟨a',r',hr',ha',h₂⟩ := triangleAlong i hi L l v g bot (mid.trans diag) l₀ j x b
  obtain ⟨mu,ml⟩ := mark j e he
  rw [actionId,Category.comp_id] at h₁
  dsimp only [Filtered.Represents]
  rw [← mu,← ml,Category.assoc]
  exact ⟨b.val ≫ g,a,a',r,r',hr,hr',ha,ha',h₁,h₂⟩

lemma represents_change {c : Vertex (Mot.cocones F)} {j k : Vertex K} {e : Edge j k}
    {x : Vertex (Filtered.Obj (F.app _ j))} {n : ℕ} {y : Vertex (Filtered.Obj (apex F c))}
    {a b : sphereRep n y} {f : Δ[n] ⟶ Filtered.Obj (apex F c)}
    (eq : (Quot.mk _ a : homotopyGroup n y) = Quot.mk _ b)
    (r : Filtered.Represents c e x a.val f) : Filtered.Represents c e x b.val f := by
  have : (Filtered.Obj (apex F c)).KanComplex := ((apex F c).ob 0).property
  obtain ⟨z,p,q,r,s,hr,hs,hp,hq,hz,hf⟩ := r
  exact ⟨z,p,q,r,s,hr,hs,hp,hq,along_change eq hz,hf⟩

lemma repAfterDescent {c : Vertex (Mot.cocones F)} {Y Z : SSet.{u}} (t : Y ⟶ Filtered.Obj (apex F c))
    {j k : Vertex K} {e : Edge j k} {x : Vertex (Filtered.Obj (F.app _ j))}
    {n : ℕ} {y : Vertex Y} (a : sphereRep n y)
    (f : Δ[n] ⟶ Filtered.Obj (apex F c)) (b : Δ[n] ⟶ Z) (v : Z ⟶ Y)
    (H : Δ[n] ⊗ Δ[1] ⟶ Y) (h₀ : ι₀ ≫ H = a.val) (h₁ : ι₁ ≫ H = b ≫ v)
    (h₂ : (∂Δ[n].ι ▷ _) ≫ H = SSet.const y)
    (r : Filtered.Represents c e x (b ≫ v ≫ t) f) :
    Filtered.Represents c e x (a.val ≫ t) f := by
  have d : ∂Δ[n].ι ≫ b ≫ v = SSet.const y := by
    rw [← h₁,← ι₁_comp_assoc,h₂,SSet.comp_const]
  let a' : sphereRep n y := ⟨b ≫ v,d⟩
  have w : (Quot.mk _ a : homotopyGroup n y) = Quot.mk _ a' := Quot.sound ⟨H,h₀,h₁,h₂⟩
  exact represents_change (a := onRep t a') (b := onRep t a)
    (congrArg (onGroup t n y) w.symm) r

lemma descendToStage (κ : Cardinal.{u}) [Fact κ.IsRegular] (hf : FilteredAt κ K)
    (c : Vertex (Mot.cocones F)) (l : ∀ j : Vertex K, Edge (F.app _ j) (apex F c))
    (hl : ∀ j, Filtered.Leg c j (l j))
    (Y : Space.{u}) (q : rawColimit F h ⟶ Y.val) (hq : anodyneExtensions q)
    (t : Y.val ⟶ Filtered.Obj (apex F c))
    (ht : encoded (X := apex F c) (q ≫ t) = FilteredTransfer.reordered F c)
    (j : Vertex K) (x : Vertex (Filtered.Obj (F.app _ j))) {n : ℕ}
    (a : sphereRep n ((insert F h j ≫ q).app _ x)) :
    ∃ (k : Vertex K) (e : Edge j k) (b : sphereRep n ((Filtered.action (e.map F)).app _ x)),
      Filtered.Represents c e x (a.val ≫ t) (b.val ≫ Filtered.action (l k)) := by
  have := h
  have : IsFiltered (Stage K κ) := isFiltered_of_isCardinalFiltered _ κ
  have := IsFiltered.isDirectedOrder (Stage K κ)
  let A := pieces K κ
  obtain ⟨r,hj,Z,i,v,b,H,hi,hv,h₀,h₁,h₂⟩ :=
    Cover.localSphere F h A (κ := κ) Y q hq j x a
  let w : Vertex (A.U r) := ⟨j,hj⟩
  obtain ⟨d⟩ := stageCone κ hf r
  obtain ⟨e,he⟩ := generalLegs d
  obtain ⟨p,b',hp,hb',_⟩ := Cover.sphereAtStage F A r Z i hi d w x b (e w) (he w)
  refine ⟨_,e w,b',repAfterDescent t a _ b.val v H h₀ h₁ h₂ ?_⟩
  rw [hb']
  have hu : encoded (F := A.part F r) (h := A.small r) (X := apex F c) (i ≫ v ≫ t) =
      ((A.U r).ι ▷ (Δ[1] ⊗ pt)) ≫ FilteredTransfer.reordered F c := by
    have rel : i ≫ v ≫ t = move F h (A.U r).ι (A.small r) ≫ q ≫ t :=
      (Category.assoc i v t).symm.trans ((congrArg (· ≫ t) hv).trans (Category.assoc _ _ _))
    erw [rel,← ht]
    exact restrict_encoded (X := apex F c) (q ≫ t) (A.U r).ι (A.small r)
  exact squareRep (A.U r).ι (A.small r) d c _ (hl _) i hi (v ≫ t) p hu
    (congrArg Subtype.val hp) w (e w) (he w) x b

/-- Lift a pointed class through the canonical colimit and descend a finite
sphere, retaining the basepoint paths of the specified cocone. -/
theorem positiveRepresentatives (h : Small.{u} K.N) (hf : FilteredAt Cardinal.aleph0.{u} K)
    (c : Vertex (Mot.cocones F)) (hc : Mot.IsColimit F c)
    (l : ∀ j : Vertex K, Edge (F.app _ j) (apex F c)) (hl : ∀ j, Filtered.Leg c j (l j))
    (j : Vertex K) (x : Vertex (Filtered.Obj (F.app _ j))) (n : ℕ)
    (a : sphereRep (n+1) ((Filtered.action (l j)).app _ x)) :
    ∃ (k : Vertex K) (e : Edge j k) (b : sphereRep (n+1) ((Filtered.action (e.map F)).app _ x)),
      Filtered.Represents c e x a.val (b.val ≫ Filtered.action (l k)) := by
  have : (Filtered.Obj (apex F c)).KanComplex := ((apex F c).ob 0).property
  obtain ⟨f,hf'⟩ := coconeMap h c
  obtain ⟨R,η,w⟩ := MotKan.replacement.{u}
  let A := rawColimit F h
  let Y : Space.{u} := ⟨R.obj A,(w A).2.1⟩
  let q : A ⟶ Y.val := η.app A
  have hq : anodyneExtensions q := (w A).1
  obtain ⟨d,hd,hy,he⟩ := canonicalMap F h Y q hq
  obtain ⟨t,rfl⟩ := MotMappingCore.extendKan q hq f
  have surj := (colimitTransfer hc hd h hy q he t hf' n ((insert F h j ≫ q).app _ x)).2
  have eq : Filtered.action (l j) = insert F h j ≫ q ≫ t := by
    apply encoded_action
    rw [hf']
    exact hl j
  revert a
  rw [eq]
  intro a
  obtain ⟨z,hz⟩ := surj (Quot.mk _ a)
  obtain ⟨a',rfl⟩ := Quot.exists_rep z
  have : Fact Cardinal.aleph0.{u}.IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  obtain ⟨k,e,b,r⟩ := descendToStage Cardinal.aleph0 hf c l hl Y q hq t hf' j x a'
  exact ⟨k,e,b,represents_change (a := onRep t a') (b := a) hz r⟩

end GeoVolumeTwo.MotFiltered.Pieces

namespace GeoVolumeTwo.MotFiltered
open GeoVolumeTwo.Mot

theorem groups : Filtered.Expected.groups.{u} := by
  intro K h hf F c hc
  have : Fact Cardinal.aleph0.{u}.IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  obtain ⟨l,hl⟩ := coconeLegs c
  refine ⟨l,hl,Pieces.componentSurj F h c hc l hl,fun j => ⟨?_,fun x n => ⟨?_,?_⟩⟩⟩
  · exact Pieces.eventualComponents F h Cardinal.aleph0 hf c hc j (l j) (hl j)
  · exact Pieces.eventualEquality F h Cardinal.aleph0 hf c hc j (l j) (hl j)
  · exact Pieces.positiveRepresentatives h hf c hc l hl j x n

theorem interchange : Filtered.Expected.interchange.{u} := by
  intro κ reg J small fil
  exact ⟨spaceColimitFunctor J small, MotFilteredLimits.preservation κ reg J small fil⟩

universe v

theorem compactClosure : Filtered.Expected.compactClosure.{u,v} :=
  MotFilteredCompactClosure.compactClosure.{u,v}

end GeoVolumeTwo.MotFiltered
