import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotExtension
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotExtensionFiniteApproximation
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotExtensionStrongRestriction
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCompact

import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCompactSmash
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotExtensionCompactInclusion
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotExtensionFiniteApproximation
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotExtensionStrongRestriction
/-!
# Extending functors on the compact pointed motivic spaces

The compact objects are used as a full simplicial subset, without assuming
that this particular model or its slices are small. The filtered presentations
compute the needed comma colimits. Relative Kan extensions then control the
whole functor category, including transformations.

Finite subcomplexes give the two preservation results needed for the
criterion. The final theorem takes compact generation, compact inclusion,
finite approximation and strong restriction as explicit premises.
-/

open CategoryTheory MonoidalCategory
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotExtension
open Mot Mot.Extension Mot.CompactSmash Mot.Pointed Mot.Motivic
open MotYonedaFree MotMappingCore MotMappingCore.Pointwise MotMappingPointwise
variable {C D : SSet.{u+1}}

theorem inclusionFullyFaithful [C.Quasicategory] :
    Mot.Yoneda.fullyFaithful (compacts C).ι := by
  have : (compacts C : SSet).Quasicategory := fullQuasi _
  intro x y
  obtain ⟨e,h⟩ := fullMapping _ x y
  refine ⟨e.inv,?_,?_⟩
  · erw [← cancel_epi e.hom, Iso.hom_inv_id_assoc, ← Category.assoc]
    exact h.symm
  · have := mappingKan x y
    have := mappingKan x.val y.val
    exact (MotKan.weakIso e.inv).mpr (MotKan.anodyneIso _ (SSet.anodyneExtensions.of_isIso _))

variable {k : Type u} [Field k] {M : Model k} {p : Construction M}

/-- Compact presentations with the diagram actually landing in the full
subcategory. No choices of representatives in a skeleton are required. -/
theorem presentation (h : Result p) (x : Vertex (category p)) :
    ∃ J : SSet.{u+1}, Small.{u} J.N ∧ FilteredAt Cardinal.aleph0.{u} J ∧
      ∃ f : J ⟶ (compacts (category p) : SSet),
        ∃ c, IsColimit (f ≫ (compacts (category p)).ι) c ∧
          apex (f ≫ (compacts (category p)).ι) c = x := by
  obtain ⟨J,s,t,g,hg,c,hc,e⟩ := h.presentation x
  have hg' : ∀ j : Vertex J, Compact.{u+1,u} (g.app _ j) := by
    intro j
    obtain ⟨K,b,f,hf,d,hd,a⟩ := hg j
    rw [← a]
    apply h.finite K b f _ d hd
    intro i
    obtain ⟨z,r⟩ := hf i
    rw [r]
    exact h.freeCompact z
  exact ⟨J,s,t,intoPart g hg',c,hc,e⟩

theorem finiteColimit [C.Quasicategory] (hc : HasSmallColimits.{u+1,u} C)
    (hf : FiniteClosed C) (J : SSet.{u+1}) (s : Filtered.Below Cardinal.aleph0.{u} J)
    (f : J ⟶ (compacts C : SSet)) :
    (∃ d, IsColimit f d) ∧ ∀ d, IsColimit f d →
      IsColimit (f ≫ (compacts C).ι) ((mapCocone f (compacts C).ι).app _ d) := by
  have : (compacts C : SSet).Quasicategory := fullQuasi _
  let i := (compacts C).ι
  obtain ⟨c,h⟩ := hc J (HasCardinalLT.small s) (f ≫ i)
  have ha := hf J s (f ≫ i) (fun j => onPart (f.app _ j)) c h
  let y : Vertex (compacts C : SSet) := ⟨apex _ c,by
    intro a
    rw [show a = 𝟙 _ from Subsingleton.elim _ _, CategoryTheory.Functor.map_id,
      ConcreteCategory.id_apply]
    exact ha⟩
  have e : apex _ c = i.app _ y := by rfl
  have ff := inclusionFullyFaithful (C := C)
  obtain ⟨d,hd,_⟩ := MotCompact.Reflect.imageInitial i ff f c h y e
  exact ⟨⟨d,hd⟩,MotCompact.Reflect.preserve i ff f c h y (eqToIso (congrArg _ e))⟩

theorem restrictFinite (hc : Presentable.{u+1,u} C) (hf : FiniteClosed C)
    (F : C ⟶ D) (h : Relations.Preserves.{u+1,u} F) :
    FinitePreserving ((compacts C).ι ≫ F) := by
  obtain ⟨⟨κ,hq,_⟩,col⟩ := hc
  intro J s f c hfc
  have m := (finiteColimit col hf J s f).2 c hfc
  obtain ⟨d,⟨a,b⟩,hd⟩ := h J (HasCardinalLT.small s) _ _ m
  refine ⟨d,⟨a,?_⟩,hd⟩
  rw [Functor.map_comp,Functor.map_comp]
  exact b


open MotYonedaFree.Transport MotCompact.Tests
section Families
variable {A B : SSet.{u+1}}

lemma ambientMaps (P : Vertex A → Prop) (Q : Vertex B → Prop)
    (g : A ⟶ B) (r : (fullPart A P : SSet) ⟶ (fullPart B Q : SSet))
    (comm : r ≫ (fullPart B Q).ι = (fullPart A P).ι ≫ g)
    (ff : Mot.Yoneda.fullyFaithful r)
    (x y : Vertex (fullPart A P : SSet)) :
    ∃ p : mappingSpace x.val y.val ⟶ mappingSpace (g.app _ x.val) (g.app _ y.val),
      p ≫ forgetEndpoints _ _ = forgetEndpoints _ _ ≫ (ihom Δ[1]).map g ∧ WeakEquivalence p := by
  suffices ∃ p : mappingSpace x.val y.val ⟶
      mappingSpace (r.app _ x).val (r.app _ y).val,
      p ≫ forgetEndpoints _ _ = forgetEndpoints _ _ ≫ (ihom Δ[1]).map g ∧ WeakEquivalence p by
    have ev (z : Vertex (fullPart A P : SSet)) : (r.app _ z).val = g.app _ z.val :=
      congrArg (fun t : (fullPart A P : SSet) ⟶ B => t.app _ z) comm
    rwa [ev,ev] at this
  obtain ⟨i,hi⟩ := fullMapping P x y
  obtain ⟨j,hj⟩ := fullMapping Q (r.app _ x) (r.app _ y)
  obtain ⟨f,hf,w⟩ := ff x y
  refine ⟨i.hom ≫ f ≫ j.inv,?_,?_⟩
  · have h : j.inv ≫ forgetEndpoints _ _ =
        forgetEndpoints (r.app _ x) (r.app _ y) ≫ (ihom Δ[1]).map (fullPart B Q).ι := by
      rw [← cancel_epi j.hom,Iso.hom_inv_id_assoc,← Category.assoc]
      exact hj.symm
    rw [Category.assoc,Category.assoc,h,← Category.assoc f,hf,Category.assoc,
      ← Functor.map_comp,comm,Functor.map_comp,← Category.assoc,← Category.assoc]
    rw [hi]
  · rw [← weak, cancelLeft _ _ (anodyne _ (SSet.anodyneExtensions.of_isIso _)),
      cancelRight _ _ (anodyne _ (SSet.anodyneExtensions.of_isIso _)),weak]
    exact w

/-- A lifting problem for compatible families of functors. Only vertices
of the prescribed boundary need to preserve all colimits. -/
def Families (i : A ⟶ C) (D : SSet.{u+1}) : Prop :=
  ∀ (n : ℕ) (a : (∂Δ[n] : SSet) ⟶ Mapping C D) (b : Δ[n] ⟶ Mapping A D),
    (∀ x : Vertex (∂Δ[n] : SSet), Relations.Preserves.{u+1,u} (unname (a.app _ x))) →
    (∀ x : Vertex Δ[n], FinitePreserving (unname (b.app _ x))) →
    a ≫ (MonoidalClosed.pre i).app D = ∂Δ[n].ι ≫ b →
    ∃ d : Δ[n] ⟶ Mapping C D, ∂Δ[n].ι ≫ d = a ∧ d ≫ (MonoidalClosed.pre i).app D = b ∧
      ∀ x : Vertex Δ[n], Relations.Preserves.{u+1,u} (unname (d.app _ x))

lemma ontoVertex (r : A ⟶ B) (ht : Kan.Trivial r) (y : Vertex B) :
    ∃ x : Vertex A, r.app _ x = y := by
  have : HasLiftingProperty (Limits.initial.to B) r :=
    ht _ (MorphismProperty.monomorphisms.infer_property _)
  let sq : CommSq (Limits.initial.to _) (Limits.initial.to B) r (𝟙 _) := ⟨by simp⟩
  exact ⟨sq.lift.app _ y, congrArg (fun t : B ⟶ B => t.app _ y) sq.fac_right⟩

set_option maxHeartbeats 400000 in
theorem ordinaryOfFamilies [D.Quasicategory] (i : A ⟶ C)
    (res : ∀ F : C ⟶ D, Relations.Preserves.{u+1,u} F → FinitePreserving (i ≫ F))
    (lift : Families i D) : Ordinary i D := by
  let P := fun x : Vertex (Mapping C D) => Relations.Preserves.{u+1,u} (unname x)
  let Q := fun x : Vertex (Mapping A D) => FinitePreserving (unname x)
  let X := fullPart _ P
  let Y := fullPart _ Q
  let g := (MonoidalClosed.pre i).app D
  let r : (X : SSet) ⟶ (Y : SSet) := intoPart (P := Q) (X.ι ≫ g) (by
    intro x
    change FinitePreserving (unname (g.app _ x.val))
    rw [← namedUnname x.val,namedPre,unnameNamed]
    exact res _ (onPart x))
  have comm : r ≫ Y.ι = X.ι ≫ g := rfl
  have ht : Kan.Trivial r := by
    apply (MotKan.boundary _).mp
    intro n
    refine ⟨fun {a b} w => ?_⟩
    obtain ⟨d,s,t,v⟩ := lift n (a ≫ X.ι) (b ≫ Y.ι)
      (fun x => onPart (P := P) (a.app _ x)) (fun x => onPart (P := Q) (b.app _ x))
      (by rw [Category.assoc,← comm,← Category.assoc,w.w,Category.assoc])
    let l := intoPart (P := P) d v
    have hl : l ≫ X.ι = d := rfl
    refine ⟨⟨l,?_,?_⟩⟩
    · apply (cancel_mono X.ι).mp
      rw [Category.assoc,hl,s]
    · apply (cancel_mono Y.ι).mp
      rw [Category.assoc,comm,← Category.assoc,hl,t]
  have : (Mapping C D).Quasicategory := MotMappingCore.exponentials.2 _ _
  have : (Mapping A D).Quasicategory := MotMappingCore.exponentials.2 _ _
  have : (X : SSet).Quasicategory := fullQuasi P
  have : (Y : SSet).Quasicategory := fullQuasi Q
  have vertex {T : SSet.{u+1}} {H : Vertex T → Prop} (x : Vertex T) (hx : H x) :
      x ∈ (fullPart T H).obj _ := by
    intro a
    rw [show a = 𝟙 _ from Subsingleton.elim _ _,CategoryTheory.Functor.map_id,ConcreteCategory.id_apply]
    exact hx
  refine ⟨res,?_,?_⟩
  · intro f hf
    let y : Vertex (Y : SSet) := ⟨Named f,vertex (H := Q) _ (by unfold Q; rwa [unnameNamed])⟩
    obtain ⟨x,hxy⟩ := ontoVertex r ht y
    refine ⟨unname x.val,onPart (P := P) x,?_⟩
    have he : g.app _ x.val = Named f :=
      congrArg (fun t : Vertex (Y : SSet) => t.val) hxy
    unfold NaturallyEquivalent
    rw [← namedPre i (unname x.val),namedUnname]
    change Nonempty (SSet.HomotopyCategory.mk (g.app _ x.val) ≅ _)
    rw [he]
    exact ⟨Iso.refl _⟩
  · intro F G hF hG
    let x : Vertex (X : SSet) := ⟨Named F,vertex (H := P) _ (by unfold P; rwa [unnameNamed])⟩
    let y : Vertex (X : SSet) := ⟨Named G,vertex (H := P) _ (by unfold P; rwa [unnameNamed])⟩
    unfold Relations.FullyFaithfulOn
    rw [← namedPre i F,← namedPre i G]
    exact ambientMaps P Q g r comm (fullyFaithfulOfCategorical (categoricalOfTrivial r ht)) x y
end Families

open CartesianMonoidalCategory
open MotCompact.Reflect

lemma finiteOfPostInclusion [C.Quasicategory] {A : SSet.{u+1}}
    (F : A ⟶ (compacts C : SSet)) (h : FinitePreserving (F ≫ (compacts C).ι)) :
    FinitePreserving F := by
  have : (compacts C : SSet).Quasicategory := fullQuasi _
  intro J s f c hc
  let i := (compacts C).ι
  let d := (mapCocone f F).app _ c
  have hd : IsColimit ((f ≫ F) ≫ i) ((mapCocone _ i).app _ d) := by
    apply (imageCocone_iff _ _ _).mp
    obtain ⟨z,⟨a,b⟩,hz⟩ := h J s f c hc
    refine ⟨z,⟨a,?_⟩,hz⟩
    rw [Functor.map_comp,Functor.map_comp] at b
    exact b
  refine ⟨d,⟨rfl,rfl⟩,(bestIff _ _).mpr fun y => ?_⟩
  exact descend i inclusionFullyFaithful _ d y ((bestIff _ _).mp hd (i.app _ y))

abbrev A (p : Construction M) := (compacts (category p) : SSet)

/-- Binary part of the inherited tensor, with strict compatibility under inclusion. -/
def compactSmash (h : Result p) : A p ⊗ A p ⟶ A p :=
  let i := (compacts (category p)).ι
  intoPart (P := Compact.{u+1,u}) ((i ⊗ₘ i) ≫ p.sm)
    (fun z => h.smash _ (onPart z.1) _ (onPart z.2))

theorem compactSmash_finite (h : Result p) (x : Vertex (A p)) :
    FinitePreserving (lift (SSet.const x) (𝟙 _) ≫ compactSmash h) ∧
    FinitePreserving (lift (𝟙 _) (SSet.const x) ≫ compactSmash h) := by
  have : (category p).Quasicategory := p.presentable.1.choose_spec.1
  let i := (compacts (category p)).ι
  obtain ⟨l,r⟩ := p.preserves (i.app _ x)
  constructor
  · apply finiteOfPostInclusion
    have e : (lift (SSet.const x) (𝟙 (A p)) ≫ compactSmash h) ≫ i =
        i ≫ lift (SSet.const (i.app _ x)) (𝟙 _) ≫ p.sm := by
      change (lift (SSet.const x) (𝟙 (A p)) ≫ (i ⊗ₘ i)) ≫ p.sm = _
      rw [← Category.assoc i]
      congr 1
    rw [e]
    exact restrictFinite p.presentable h.finite _ l
  · apply finiteOfPostInclusion
    have e : (lift (𝟙 (A p)) (SSet.const x) ≫ compactSmash h) ≫ i =
        i ≫ lift (𝟙 _) (SSet.const (i.app _ x)) ≫ p.sm := by
      change (lift (𝟙 (A p)) (SSet.const x) ≫ (i ⊗ₘ i)) ≫ p.sm = _
      rw [← Category.assoc i]
      congr 1
    rw [e]
    exact restrictFinite p.presentable h.finite _ r

/-- At a compact object the comma diagram computes the desired value
for every functor, without any smallness assumption on the comma category. -/
theorem atCompact [D.Quasicategory] (F : C ⟶ D) (x : Vertex (compacts C : SSet)) :
    let i := (compacts C).ι
    let y := i.app _ x
    ∃ c : Vertex (cocones ((objects i y ≫ i) ≫ F)),
      c.val.1 = F.app _ y ∧ legs _ c = arrows i y ≫ (ihom Δ[1]).map F ∧ IsColimit _ c := by
  let i := (compacts C).ι
  have hi : Contraction.FullOnVertices i := by
    intro T f hf
    have h (z : Vertex T) : Compact.{u+1,u} (f.app _ z) := by
      obtain ⟨w,e⟩ := hf z
      rw [← e]
      exact onPart w
    exact ⟨intoPart (P := Compact.{u+1,u}) f h,rfl⟩
  obtain ⟨d,c,t,v,l,h⟩ := Contraction.atImage i hi x (i ≫ F)
  refine ⟨c,v,?_,h⟩
  change legs _ c = arrows i _ ≫ _
  rw [l,← t,Category.assoc]
  unfold Mot.MappingUniversal.act
  rw [Functor.map_comp]

/-- The two directions of the preservation criterion and the unrestricted
relative Kan extension construction suffice for all transformation simplices. -/
theorem familiesOfKan {B : SSet.{u+1}} (i : B ⟶ C) (kan : KanFamilies i D)
    (forward : ∀ f : C ⟶ D, Relations.Preserves.{u+1,u} f → PointwiseExtension i f)
    (back : ∀ f : C ⟶ D, PointwiseExtension i f → FinitePreserving (i ≫ f) →
      Relations.Preserves.{u+1,u} f) : Families i D := by
  intro n a b ha hb w
  obtain ⟨d,s,t,v⟩ := kan n a b (fun x => forward _ (ha x)) w
  refine ⟨d,s,t,fun x => back _ (v x) ?_⟩
  have eq := congrArg (fun z : Δ[n] ⟶ Mapping B D => z.app _ x) t
  change ((MonoidalClosed.pre i).app D).app _ (d.app _ x) = b.app _ x at eq
  have q := hb x
  rw [← eq,← namedUnname (d.app _ x),namedPre,unnameNamed] at q
  exact q

theorem ordinaryOfKan (h : Result p) (hd : Presentable.{u+1,u} D)
    (kan : KanFamilies (compacts (category p)).ι D)
    (forward : ∀ f : category p ⟶ D, Relations.Preserves.{u+1,u} f →
      PointwiseExtension (compacts (category p)).ι f)
    (back : ∀ f : category p ⟶ D, PointwiseExtension (compacts (category p)).ι f →
      FinitePreserving ((compacts (category p)).ι ≫ f) → Relations.Preserves.{u+1,u} f) :
    Ordinary (compacts (category p)).ι D := by
  have : D.Quasicategory := hd.1.choose_spec.1
  exact ordinaryOfFamilies _ (restrictFinite p.presentable h.finite)
    (familiesOfKan _ kan forward back)


namespace Approximation
open Mot.MappingUniversal MotMappingCore.Pointwise.Comparison
open MotMappingPointwise.Family MotYonedaFree.Transport MonoidalClosed
open SSet.HomotopyCategory
variable {B J : SSet.{u+1}}

/-- A morphism of cocones gives a commuting triangle in the functor
quasicategory with the two specified legs, including the exact diagonal. -/
lemma triangleOfSquare [C.Quasicategory] {x y z : Vertex C}
    (a b c : pt ⟶ Arr C)
    (asrc : a ≫ src C = SSet.const x) (atgt : a ≫ tgt C = SSet.const y)
    (bsrc : b ≫ src C = SSet.const y) (btgt : b ≫ tgt C = SSet.const z)
    (csrc : c ≫ src C = SSet.const x) (ctgt : c ≫ tgt C = SSet.const z)
    (w : pt ⟶ Arr (Arr C)) (h₀ : w ≫ src _ = a) (h₁ : w ≫ tgt _ = c)
    (hl : w ≫ act (src C) = ident x) (hr : w ≫ act (tgt C) = b) :
    ∃ t : C _⦋2⦌, C.δ 2 t = readSimplex a ∧ C.δ 0 t = readSimplex b ∧
      C.δ 1 t = readSimplex c := by
  let d := SSet.Edge.mk (readSimplex (Square.tri w 0 ≫ edgeRestriction _ 1))
    (readEnd _ x 0 (by rw [(faceEnds _).1,Square.bottom,h₀,asrc]))
    (readEnd _ z 1 (by rw [(faceEnds _).2.1,Square.right,hr,btgt]))
  have p := homMk_comp_homMk (SSet.Edge.CompStruct.mk
    (e₀₁ := edgeOf a asrc atgt) (e₁₂ := edgeOf b bsrc btgt) (e₀₂ := d)
    (readSimplex (Square.tri w 0))
    (by rw [readFace,Square.bottom,h₀]; rfl)
    (by rw [readFace,Square.right,hr]; rfl) (readFace _ 1))
  have q := homMk_comp_homMk (SSet.Edge.CompStruct.mk
    (e₀₁ := SSet.Edge.id x) (e₁₂ := edgeOf c csrc ctgt) (e₀₂ := d)
    (readSimplex (Square.tri w 1))
    (by rw [readFace,Square.left,hl,readIdent]; rfl)
    (by rw [readFace,Square.top,h₁]; rfl)
    (by rw [readFace,← Square.seam]; rfl))
  rw [homMk_id,Category.id_comp] at q
  obtain ⟨t⟩ := triangle _ _ _ (p.trans q.symm)
  exact ⟨t.simplex,t.d₂,t.d₀,t.d₁⟩

lemma flipLeg (f : J ⟶ C) (c : Vertex (cocones f)) :
    Pointwise.flip J C 1 (readSimplex (SSet.const c.val.2)) = legs f c := by
  rw [Pointwise.flip_def,readSimplex,Equiv.symm_apply_apply]
  rfl

lemma flipDiag (J : SSet.{u+1}) (e : pt ⟶ Arr C) :
    Pointwise.flip J C 1 (readSimplex (e ≫ act (diagonal J C))) =
      SSet.const (e.app _ PUnit.unit) := by
  rw [Pointwise.flip_def,readSimplex,Equiv.symm_apply_apply,act,uncurry_natural_right,
    ← Category.assoc,uncurry_natural_left,diagonal,uncurry_curry]
  apply uncurry_injective
  rw [uncurry_curry,← SSet.comp_const (SemiCartesianMonoidalCategory.toUnit J)
    (e.app _ PUnit.unit),← constPt e,uncurry_natural_left]
  rfl

lemma pointEq (a : pt ⟶ B) (g : B ⟶ C) (x : Vertex C) (h : a ≫ g = SSet.const x) :
    g.app _ (a.app _ PUnit.unit) = x := by
  change (a ≫ g).app _ PUnit.unit = x
  rw [h,constVertex]

set_option maxHeartbeats 400000 in
lemma factor [C.Quasicategory] (f : J ⟶ C) (c d : Vertex (cocones f))
    (hc : IsColimit f c) :
    ∃ (a : Vertex (Arr C)) (t : J ⟶ Tri C),
      (src C).app _ a = apex _ c ∧ (tgt C).app _ a = apex _ d ∧
      t ≫ edgeRestriction _ 2 = legs f c ∧ t ≫ edgeRestriction _ 0 = SSet.const a ∧
      t ≫ edgeRestriction _ 1 = legs f d := by
  have : (Mapping J C).Quasicategory := MotMappingCore.exponentials.2 _ _
  obtain ⟨m,_⟩ := obtainArrow (hc d)
  let v : pt ⟶ Arr (paths (fixedDiagram f) (diagonal J C)) := m ≫ forgetEndpoints c d
  let e := v ≫ act (Mot.MappingUniversal.base (fixedDiagram f) (diagonal J C))
  let w := v ≫ act (leg (fixedDiagram f) (diagonal J C))
  have s : v ≫ src _ = SSet.const (Y := paths (fixedDiagram f) (diagonal J C)) c := (mem m).1
  have r : v ≫ tgt _ = SSet.const (Y := paths (fixedDiagram f) (diagonal J C)) d := (mem m).2
  have es : e ≫ src C = SSet.const (apex _ c) := by
    unfold e; erw [src,ev,s,SSet.const_comp]; rfl
  have et : e ≫ tgt C = SSet.const (apex _ d) := by
    unfold e; erw [tgt,ev,r,SSet.const_comp]; rfl
  obtain ⟨t,l,k,h⟩ := triangleOfSquare _ (e ≫ act (diagonal J C)) _
    (barS f c pt) (barT f c pt)
    (by rw [src,ev,es,SSet.const_comp]) (by rw [tgt,ev,et,SSet.const_comp])
    (barS f d pt) (barT f d pt) w
    (by unfold w; erw [src,ev,s,SSet.const_comp]; rfl)
    (by unfold w; erw [tgt,ev,r,SSet.const_comp]; rfl)
    (by
      unfold w
      rw [(arrSides v).1]
      change e ≫ act (fixedDiagram f) = _
      rw [show fixedDiagram f = SSet.const (Named f) from (constName _ f).symm]
      apply uncurry_injective
      rw [act,uncurry_natural_right,SSet.comp_const,ident,uncurry_curry])
    (arrSides v).2
  refine ⟨e.app _ PUnit.unit,Pointwise.flip J C 2 t,?_,?_,?_,?_,?_⟩
  · exact pointEq e (src C) _ es
  · exact pointEq e (tgt C) _ et
  · erw [← Pointwise.flip_face _ t,l,flipLeg]
  · erw [← Pointwise.flip_face _ t,k,flipDiag]
  · erw [← Pointwise.flip_face _ t,h,flipLeg]


open Interchange (legEnds)

/-- Lift a cocone from the domain category into the comma category when
its image is colimiting. The projected legs remain exactly as prescribed. -/
lemma liftOver [C.Quasicategory] (i : B ⟶ C) (x : Vertex C)
    (f : J ⟶ elements i x) (c : Vertex (cocones (f ≫ objects i x)))
    (hc : IsColimit ((f ≫ objects i x) ≫ i) ((mapCocone _ i).app _ c)) :
    ∃ z : Vertex (cocones f),
      (objects i x).app _ (apex f z) = apex _ c ∧
      legs f z ≫ act (objects i x) = legs _ c := by
  let a := f ≫ arrows i x
  let g := SSet.const (X := B) x
  have ha : a ≫ tgt C = SSet.const x := (endsOf f).2.trans (SSet.comp_const _ _)
  obtain ⟨d,dx,dl⟩ := realizeCocone ((f ≫ objects i x) ≫ i) x a (endsOf f).1 ha
  obtain ⟨b,t,bs,bt,l,r,h⟩ := factor _ _ d hc
  have ll : t ≫ edgeRestriction _ 2 = legs _ c ≫ act i :=
    l.trans (legsImage (p := i) (c := c) (d := (mapCocone _ i).app _ c) ⟨rfl,rfl⟩)
  have bx : (tgt C).app _ b = x := bt.trans dx
  let y : Vertex (elements i x) := ⟨(apex _ c,b),by
    apply Prod.ext
    · exact bs.symm
    · exact (constVertex x (apex _ c)).trans bx.symm⟩
  obtain ⟨w,w₀,w₁⟩ := Square.glue (deg 1 a) t
    ((degId 1 a 1 (.inl rfl)).trans (h.trans dl).symm)
  obtain ⟨e,u,v⟩ := bundle (f := i) (g := g) (legs _ c) w
    (by rw [← Square.left,w₁,ll])
    (by rw [← Square.right,w₀,Contraction.deg1 a x ha]; exact (Contraction.constantArrow _ x).symm)
  have s : e ≫ src _ = f := by
    apply over_ext
    · change (e ≫ src _) ≫ Mot.MappingUniversal.base i g = _
      rw [src,← ev,u]; exact (legEnds _ c).1
    · change (e ≫ src _) ≫ leg i g = _
      rw [src,← ev,v,← Square.bottom,w₀,degId 1 a 2 (.inr rfl)]; rfl
  have q : e ≫ tgt _ = SSet.const y := by
    apply over_ext
    · change (e ≫ tgt _) ≫ Mot.MappingUniversal.base i g = SSet.const y ≫ Mot.MappingUniversal.base i g
      rw [tgt,← ev,u,SSet.const_comp]; exact (legEnds _ c).2
    · change (e ≫ tgt _) ≫ leg i g = SSet.const y ≫ leg i g
      rw [tgt,← ev,v,← Square.top,w₁,r,SSet.const_comp]; rfl
  obtain ⟨z,hz,hz'⟩ := realizeCocone f y e s q
  exact ⟨z,congrArg ((objects i x).app _) hz,by rw [hz']; exact u⟩

theorem filtered [C.Quasicategory] (hc : HasSmallColimits.{u+1,u} C)
    (hf : FiniteClosed C) (x : Vertex C) :
    FilteredAt Cardinal.aleph0.{u} (elements (compacts C).ι x) := by
  have : (compacts C : SSet).Quasicategory := fullQuasi _
  refine ⟨pathsQuasi _ _,?_⟩
  intro K s f
  obtain ⟨⟨c,h⟩,m⟩ := finiteColimit hc hf K s (f ≫ objects _ x)
  obtain ⟨z,_⟩ := liftOver _ x f c (m c h)
  exact ⟨z⟩


open scoped SSet.modelCategoryQuillen
open HomotopicalAlgebra

/-- A vertex predicate invariant under edges defines a union of components.
The inclusion lifts all horns, including either one-dimensional horn. -/
lemma partFibration (P : Vertex B → Prop)
    (h : ∀ {a b : Vertex B}, SSet.Edge a b → (P a ↔ P b)) :
    Fibration (fullPart B P).ι := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro _ _ _ hf
  simp only [SSet.modelCategoryQuillen.J,MorphismProperty.iSup_iff] at hf
  obtain ⟨n,⟨i⟩⟩ := hf
  refine ⟨fun {a b} sq => ?_⟩
  have hb (x : Vertex Δ[n+1]) : P (b.app _ x) := by
    have atHorn (y : Vertex (Λ[n+1,i] : SSet)) : P (b.app _ y.val) := by
      have e : (a.app _ y).val = b.app _ y.val :=
        congrArg (fun t : (Λ[n+1,i] : SSet) ⟶ B => t.app _ y) sq.w
      rw [← e]
      exact onPart _
    cases n with
    | succ m => exact atHorn ⟨x,by rw [SSet.horn_obj_zero]; trivial⟩
    | zero =>
      have hh := atHorn (MotKan.hornPoint i)
      have all (y : Vertex Δ[1]) :
          P (b.app _ (SSet.stdSimplex.obj₀Equiv.symm 0)) ↔ P (b.app _ y) := by
        let e : SSet.Edge (SSet.stdSimplex.obj₀Equiv.symm 0) y :=
          SSet.Edge.mk (SSet.stdSimplex.edge 1 0 (SSet.stdSimplex.obj₀Equiv y) (Fin.zero_le _))
            (by apply SSet.stdSimplex.obj₀Equiv.injective; rfl)
            (by apply SSet.stdSimplex.obj₀Equiv.injective; rfl)
        exact h (e.map b)
      exact (all x).mp ((all _).mpr hh)
  refine ⟨⟨intoPart b hb,?_,rfl⟩⟩
  apply (cancel_mono (fullPart B P).ι).mp
  rw [Category.assoc]
  exact sq.w.symm

/-- Descend an edge-invariant property along a weak equivalence into a
space. No fibrancy of the domain is required. -/
lemma descendVertices [B.KanComplex] (p : J ⟶ B) (w : Mot.WeakEquivalence p)
    (P : Vertex B → Prop) (h : ∀ {a b : Vertex B}, SSet.Edge a b → (P a ↔ P b))
    (hp : ∀ j : Vertex J, P (p.app _ j)) (b : Vertex B) : P b := by
  have fib := partFibration P h
  obtain ⟨R,i,k⟩ := MotKan.replacement.{u+1}
  have := (k J).2.1
  obtain ⟨q,hq⟩ := extendKan (i.app J) (k J).1 p
  have wq : Mot.WeakEquivalence q := by
    rw [← weak,← cancelLeft _ _ (anodyne _ (k J).1),hq,weak]
    exact w
  have : HasLiftingProperty (i.app J) (fullPart B P).ι :=
    (k J).1 _ ((HomotopicalAlgebra.fibration_iff _).mp fib)
  let sq : CommSq (intoPart p hp) (i.app J) (fullPart B P).ι q := ⟨hq.symm⟩
  have surj : Function.Surjective (SSet.mapπ₀ (fullPart B P).ι) := by
    have e := ((MotKan.weakIso q).mp wq).1.surjective
    rw [← sq.fac_right,MotKan.compZero] at e
    exact Function.Surjective.of_comp e
  obtain ⟨z,hz⟩ := MotKan.vertexLift _ surj b
  rw [← hz]
  exact onPart z


section Stage
variable {x y : Vertex C}

def asEdge (a : Vertex (mappingSpace x y)) : SSet.Edge x y :=
  edgeOf (SSet.const a ≫ forgetEndpoints _ _) (mem (SSet.const a)).1 (mem (SSet.const a)).2

lemma asEdge_eq (a : Vertex (mappingSpace x y)) :
    (asEdge a).edge = simplex a.val.2 := by
  change readSimplex (SSet.const a ≫ forgetEndpoints _ _) = _
  rw [SSet.const_comp]
  rfl

lemma encode {a b : Vertex B} (e : SSet.Edge a b) :
    ∃ k : pt ⟶ Arr B, k ≫ src B = SSet.const a ∧ k ≫ tgt B = SSet.const b ∧
      readSimplex k = e.edge := by
  let k := Named (SSet.yonedaEquiv.symm e.edge)
  have he : simplex k = e.edge := (simplexNamed _).trans (Equiv.apply_symm_apply _ _)
  refine ⟨SSet.const k,?_,?_,he⟩
  · rw [SSet.const_comp,show (src B).app _ k = B.δ 1 (simplex k) from (simplexEnd k 1).symm,
      he,e.src_eq]
  · rw [SSet.const_comp,show (tgt B).app _ k = B.δ 0 (simplex k) from (simplexEnd k 0).symm,
      he,e.tgt_eq]

lemma sameClass [C.Quasicategory] {a b : Vertex (mappingSpace x y)} (e : SSet.Edge a b) :
    homMk (asEdge a) = homMk (asEdge b) := by
  obtain ⟨p,s,t,_⟩ := encode e
  let q := forgetEndpoints x y
  let w := p ≫ act q
  have ws : w ≫ src _ = SSet.const a ≫ q := by unfold w; rw [src,ev,s]
  have wt : w ≫ tgt _ = SSet.const b ≫ q := by unfold w; rw [tgt,ev,t]
  have l := mem (𝟙 (mappingSpace x y))
  rw [Category.id_comp] at l
  have left : w ≫ act (src C) = ident x := by
    unfold w q act
    rw [Category.assoc,← Functor.map_comp,l.1]
    apply uncurry_injective
    rw [uncurry_natural_right,SSet.comp_const,ident,uncurry_curry]
  have right : w ≫ act (tgt C) = ident y := by
    unfold w q act
    rw [Category.assoc,← Functor.map_comp,l.2]
    apply uncurry_injective
    rw [uncurry_natural_right,SSet.comp_const,ident,uncurry_curry]
  obtain ⟨u,h₂,h₀,h₁⟩ := triangleOfSquare _ _ _ (mem (SSet.const a)).1 (mem (SSet.const a)).2
    (identEnd y 0) (identEnd y 1) (mem (SSet.const b)).1 (mem (SSet.const b)).2 w ws wt left right
  rw [readIdent] at h₀
  have eq := homMk_comp_homMk (SSet.Edge.CompStruct.mk (e₀₁ := asEdge a)
    (e₁₂ := SSet.Edge.id y) (e₀₂ := asEdge b) u h₂ h₀ h₁)
  rwa [homMk_id,Category.comp_id] at eq

/-- Factorization through a stage with the actual leg as second edge.
The given arrow is the exact long edge of the resulting triangle. -/
theorem throughStage [C.Quasicategory] (f : J ⟶ C) (c : Vertex (cocones f))
    (hp : PreservesAt x f c) (a : Vertex (mappingSpace x (apex _ c))) :
    ∃ (j : Vertex J) (t : C _⦋2⦌), C.δ 0 t = simplex ((legs f c).app _ j) ∧
      C.δ 1 t = simplex a.val.2 := by
  let P := fun b : Vertex (mappingSpace x (apex _ c)) =>
    ∃ (j : Vertex J) (i : SSet.Edge x (f.app _ j)) (r : SSet.Edge (f.app _ j) (apex _ c)),
      r.edge = simplex ((legs f c).app _ j) ∧ homMk i ≫ homMk r = homMk (asEdge b)
  obtain ⟨p,h,w⟩ := hp
  have := mappingKan x (apex f c)
  have step (z : Vertex (triangles x f c)) : P (p.app _ z) := by
    let t := SSet.const (X := pt) z.val.2
    have r : t ≫ edgeRestriction _ 0 = SSet.const ((legs f c).app _ z.val.1) := by
      rw [SSet.const_comp]; exact congrArg (fun v => SSet.const (X := pt) v)
        (congrArg Prod.snd z.property.symm)
    have d : t ≫ edgeRestriction _ 1 = SSet.const (p.app _ z) ≫ forgetEndpoints _ _ := by
      rw [← SSet.const_comp,Category.assoc,h]
      unfold compositeEdge
      erw [← Category.assoc,SSet.const_comp]
    have rs : (t ≫ edgeRestriction _ 0) ≫ src C = SSet.const (f.app _ z.val.1) := by
      rw [r,← SSet.const_comp,Category.assoc,(legEnds _ _).1,SSet.const_comp]
    have rt : (t ≫ edgeRestriction _ 0) ≫ tgt C = SSet.const (apex _ c) := by
      rw [← (faceEnds t).2.1,d,(mem _).2]
    have is : (t ≫ edgeRestriction _ 2) ≫ src C = SSet.const x := by
      rw [← (faceEnds t).1,d,(mem _).1]
    refine ⟨z.val.1,edgeOf _ is ((faceEnds t).2.2.trans rs),edgeOf _ rs rt,?_,?_⟩
    · change readSimplex _ = _
      rw [r]; rfl
    · exact homMk_comp_homMk ⟨readSimplex t,readFace _ 2,readFace _ 0,
        (readFace t 1).trans (congrArg readSimplex d)⟩
  obtain ⟨j,i,r,e,k⟩ := descendVertices p w P (by intro b b' v; unfold P; rw [sameClass v]) step a
  obtain ⟨t⟩ := triangle i r (asEdge a) k
  exact ⟨j,t.simplex,t.d₀.trans e,t.d₁.trans (asEdge_eq a)⟩
end Stage

abbrev inc (C : SSet.{u+1}) := (compacts C).ι
abbrev over (x : Vertex C) := elements (inc C) x

def stages (f : J ⟶ (compacts C : SSet)) (c : Vertex (cocones (f ≫ inc C))) :
    J ⟶ over (apex _ c) :=
  pack f (legs _ c) (legEnds _ c).1 ((legEnds _ c).2.trans (SSet.comp_const _ _).symm)

lemma readConst {n : ℕ} (t : pt ⟶ Mapping Δ[n] C) (a : Vertex (Mapping Δ[n] C))
    (h : readSimplex t = simplex a) : t = SSet.const a := by
  have eq : unname (t.app _ PUnit.unit) = unname a := by
    apply SSet.yonedaEquiv.injective
    change simplex _ = simplex a
    rw [← h]
    unfold simplex
    rw [← constPt t]
    rfl
  exact (constPt t).trans (congrArg (fun z => SSet.const (X := pt) z)
    ((namedUnname _).symm.trans ((congrArg Named eq).trans (namedUnname _))))

lemma commaEdge {x : Vertex C} (a b : Vertex (over x))
    (t : C _⦋2⦌) (r : C.δ 0 t = simplex b.val.2) (h : C.δ 1 t = simplex a.val.2) :
    ∃ e : pt ⟶ Arr (over x), e ≫ src _ = SSet.const a ∧ e ≫ tgt _ = SSet.const b := by
  let i := inc C
  let g := SSet.const (X := (compacts C : SSet)) x
  let u : pt ⟶ Tri C := SSet.const (Named (SSet.yonedaEquiv.symm t))
  have hu : readSimplex u = t := (simplexNamed _).trans (Equiv.apply_symm_apply _ _)
  have u₀ : u ≫ edgeRestriction _ 0 = SSet.const b.val.2 :=
    readConst _ _ (by rw [← readFace,hu,r])
  have u₁ : u ≫ edgeRestriction _ 1 = SSet.const a.val.2 :=
    readConst _ _ (by rw [← readFace,hu,h])
  have bars (z : Vertex (over x)) :
      SSet.const (X := pt) z.val.2 ≫ src C = SSet.const (i.app _ z.val.1) ∧
      SSet.const (X := pt) z.val.2 ≫ tgt C = SSet.const x := by
    have k := barEnds (f := i) (g := g) z pt
    exact ⟨k.1.trans (SSet.const_comp _ _),k.2.trans (SSet.comp_const _ _)⟩
  let l := u ≫ edgeRestriction C 2
  have s : l ≫ src C = SSet.const (i.app _ a.val.1) := by
    unfold l; rw [← (faceEnds u).1,u₁,(bars a).1]
  have q : l ≫ tgt C = SSet.const (i.app _ b.val.1) := by
    unfold l; rw [(faceEnds u).2.2,u₀,(bars b).1]
  let d := curry (intoPart (P := Compact.{u+1,u}) (uncurry l)
    (vertexOfArrow (onPart a.val.1) (onPart b.val.1) l s q))
  have di : d ≫ act i = l := by
    apply uncurry_injective
    unfold d act; rw [uncurry_natural_right,uncurry_curry]; rfl
  have ds : d ≫ src _ = SSet.const a.val.1 := by
    apply (cancel_mono i).mp
    rw [src,← ev,di,SSet.const_comp]; exact s
  have dt : d ≫ tgt _ = SSet.const b.val.1 := by
    apply (cancel_mono i).mp
    rw [tgt,← ev,di,SSet.const_comp]; exact q
  let v := SSet.const (X := pt) a.val.2
  obtain ⟨w,w₀,w₁⟩ := Square.glue (deg 1 v) u ((degId 1 v 1 (.inl rfl)).trans u₁.symm)
  obtain ⟨e,m,n⟩ := bundle (f := i) (g := g) d w
    (by rw [← Square.left,w₁,di])
    (by rw [← Square.right,w₀,Contraction.deg1 v x (bars a).2]; exact (Contraction.constantArrow _ x).symm)
  refine ⟨e,?_,?_⟩
  · apply over_ext
    · change (e ≫ src _) ≫ Mot.MappingUniversal.base i g = SSet.const a ≫ Mot.MappingUniversal.base i g
      erw [src,← ev,m,ds,SSet.const_comp]; rfl
    · change (e ≫ src _) ≫ leg i g = SSet.const a ≫ leg i g
      erw [src,← ev,n,← Square.bottom,w₀,degId 1 v 2 (.inr rfl),SSet.const_comp]; rfl
  · apply over_ext
    · change (e ≫ tgt _) ≫ Mot.MappingUniversal.base i g = SSet.const b ≫ Mot.MappingUniversal.base i g
      erw [tgt,← ev,m,dt,SSet.const_comp]; rfl
    · change (e ≫ tgt _) ≫ leg i g = SSet.const b ≫ leg i g
      erw [tgt,← ev,n,← Square.top,w₁,u₀,SSet.const_comp]; rfl


/-- Every compact approximation maps, over the given object, to an
actual stage of any small filtered presentation. -/
lemma dominates [C.Quasicategory] (s : Small.{u} J.N)
    (t : FilteredAt Cardinal.aleph0.{u} J) (f : J ⟶ (compacts C : SSet))
    (c : Vertex (cocones (f ≫ inc C))) (hc : IsColimit _ c)
    (z : Vertex (over (apex _ c))) :
    ∃ (j : Vertex J) (e : pt ⟶ Arr (over (apex _ c))),
      e ≫ src _ = SSet.const z ∧ e ≫ tgt _ = SSet.const ((stages f c).app _ j) := by
  let a : Vertex (mappingSpace (z.val.1.val) (apex _ c)) :=
    ⟨(PUnit.unit,z.val.2),by
      apply Prod.ext
      · exact (constVertex (A := pt) _ (PUnit.unit : Vertex pt)).trans (congrArg Prod.fst z.property)
      · exact (constVertex (A := pt) _ (PUnit.unit : Vertex pt)).trans
          ((constVertex (A := (compacts C : SSet)) (apex _ c) z.val.1).symm.trans (congrArg Prod.snd z.property))⟩
  have hz : Compact.{u+1,u} z.val.1.val := onPart z.val.1
  obtain ⟨j,b,r,h⟩ := throughStage _ c (hz J s t _ c hc) a
  exact ⟨j,commaEdge z ((stages f c).app _ j) b r h⟩

/-- A whole finite diagram over the object, including the specified
compatibilities, admits a cocone whose tip is a presentation stage. -/
theorem commonStage [C.Quasicategory] (col : HasSmallColimits.{u+1,u} C)
    (closed : FiniteClosed C) (s : Small.{u} J.N) (t : FilteredAt Cardinal.aleph0.{u} J)
    (f : J ⟶ (compacts C : SSet)) (c : Vertex (cocones (f ≫ inc C)))
    (hc : IsColimit _ c) (K : SSet.{u+1}) (fin : Filtered.Below Cardinal.aleph0.{u} K)
    (a : K ⟶ over (apex _ c)) :
    ∃ (j : Vertex J) (d : Vertex (cocones a)), apex a d = (stages f c).app _ j := by
  obtain ⟨hq,h⟩ := filtered col closed (apex _ c)
  obtain ⟨b⟩ := h K fin a
  obtain ⟨j,e,l,r⟩ := dominates s t f c hc (apex _ b)
  let p := SemiCartesianMonoidalCategory.toUnit K
  obtain ⟨u,i,k⟩ := Comparison.compose (legs a b) (p ≫ e)
    (by rw [Category.assoc,l,SSet.comp_const,(legEnds _ _).2]; rfl)
  obtain ⟨d,m,_⟩ := realizeCocone a ((stages f c).app _ j) (u ≫ edgeRestriction _ 1)
    (by rw [(faceEnds u).1,i,(legEnds _ _).1])
    (by rw [(faceEnds u).2.1,k,Category.assoc,r,SSet.comp_const])
  exact ⟨j,d,m⟩

end Approximation

namespace FilteredExtension
open Mot.MappingUniversal MotMappingCore.Pointwise.Comparison
open MotMappingPointwise.Family MotYonedaFree.Transport MonoidalClosed
open Interchange Approximation
variable {B J : SSet.{u+1}}

/-- Compactness supplies exactly the fiberwise comparisons required for
descent over the object coordinate of the category of elements. -/
theorem restriction [C.Quasicategory] [D.Quasicategory] (s : Small.{u} J.N)
    (t : FilteredAt Cardinal.aleph0.{u} J) (f : J ⟶ C) (c : Vertex (cocones f))
    (hc : IsColimit f c) (q : ComparisonData (Approximation.inc C) f c)
    (g : (compacts C : SSet) ⟶ D) :
    RestrictionTest q.restrict (objects (Approximation.inc C) (apex _ c) ≫ g) := by
  apply Restriction.objectDescentOfStep Restriction.Transformations.relativeStep _ f c q _ g
  intro a
  exact Restriction.componentWeak q a ((onPart (P := Compact.{u+1,u}) a) J s t f c hc)

theorem preservesFiltered [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D)
    (h : PointwiseExtension (Approximation.inc C) F) :
    CompactGeneration.PreservesFiltered F := by
  intro K s t f c hc
  obtain ⟨q⟩ := comparison (Approximation.inc C) f c
  exact imageOfTests _ f F h c q (restriction s t f c hc q (Approximation.inc C ≫ F))
    (assembly _ F h f)

open Interchange.LocalData Interchange.Assembly
open scoped SSet.modelCategoryQuillen

def along (i : B ⟶ C) (V : LocalData.Spaces C) : LocalData.Spaces B where
  val b := V.val (b ≫ i)
  res b j := V.res (b ≫ i) j
  unit b := V.unit (b ≫ i)
  comp b j k := V.comp (b ≫ i) j k

lemma alongDescent (i : B ⟶ C) {V : LocalData.Spaces C} (h : DescentProperty V) :
    DescentProperty (along i V) := by
  intro T
  constructor
  · intro K b x y he
    exact (h T).sep (b ≫ i) x y he
  · intro K b d hd
    exact (h T).glue (b ≫ i) d hd

def alongMap (i : B ⟶ C) {V W : LocalData.Spaces C} (m : LocalData.Transformation V W) :
    LocalData.Transformation (along i V) (along i W) where
  app b := m.app (b ≫ i)
  nat b j := m.nat (b ≫ i) j

lemma assemblyAtSimplex [C.Quasicategory] [D.Quasicategory] (n : ℕ)
    (d : Δ[n] ⟶ (compacts C : SSet)) (F : C ⟶ D) :
    let i := Approximation.inc C
    let f := d ≫ i
    AssemblyTest (index i f) (diagram i f F) (f ≫ F) (structureEdge i f F) := by
  intro i f y
  let L := simplexTerminal.{u+1} n
  obtain ⟨b,s,sl,sr,sm⟩ := assemblyMap i f F y
  obtain ⟨a,e,l,h⟩ := atCompact F (d.app _ L.vertex)
  refine ⟨b,s,?_,sl,sr,sm⟩
  refine assemblyWeak L _ _ (fiberIndex i f L.vertex) _ _ (restrictToTerminal i f F L)
    _ a e ?_ h y b s sl sr sm
  rw [← legsName _ a,l]
  unfold structureEdge
  rw [act,namedPost,← turnPre]
  rfl

/-- On compact-valued diagrams the assembly comparison is available
before establishing the pointwise extension formula at arbitrary objects. -/
theorem assemblyOnCompacts [C.Quasicategory] [D.Quasicategory]
    (d : J ⟶ (compacts C : SSet)) (F : C ⟶ D) :
    let i := Approximation.inc C
    let f := d ≫ i
    AssemblyTest (index i f) (diagram i f F) (f ≫ F) (structureEdge i f F) := by
  intro i f
  apply (test_iff i f F).mpr
  intro y
  refine LocalData.descent (alongMap i (comparisonMap i F y))
    (alongDescent i ((triangleSides i F y).descent ((plainEnds F y).descent ((plain C).expDescent D))
      ((elementsShape i).expDescent D)))
    (alongDescent i ((totalEnds i F y).descent ((elementsShape i).expDescent D))) ?_ ?_ ?_ ?_ ?_ d
  · intro K b
    exact choicesKan i (b ≫ i) F y
  · intro K b
    exact mappingKan (Named (diagram i (b ≫ i) F)) ((diagonal _ D).app _ y)
  · intro K L b a h
    exact pullChoicesFibration i (b ≫ i) F y a
  · intro K L b a h
    have := pullMono i (b ≫ i) a
    exact preNatFibration y (pull i (b ≫ i) a) (diagram i (b ≫ i) F)
  · intro n a
    exact (test_iff i (a ≫ i) F).mp (assemblyAtSimplex n a F) y


/-- Detect a colimit by comparing two diagrams on a common indexing
category. One side is restriction and the other is assembly along the
given structure edge. -/
lemma detectAssembly [D.Quasicategory] {K : SSet.{u+1}}
    (r : K ⟶ J) (s : K ⟶ B) (g : B ⟶ D) (h : J ⟶ D)
    (e : Vertex (Arr (Mapping K D))) (hs : RestrictionTest s g)
    (hr : AssemblyTest r (s ≫ g) h e)
    (c : Vertex (cocones h)) (d : Vertex (cocones g)) (hx : apex h c = apex g d)
    (hc : IsColimit h c)
    (z : Vertex (Tri (Mapping K D))) (zl : (edgeRestriction _ 2).app _ z = e)
    (zr : (edgeRestriction _ 0).app _ z = (act ((MonoidalClosed.pre r).app D)).app _ c.val.2)
    (zm : (edgeRestriction _ 1).app _ z = (act ((MonoidalClosed.pre s).app D)).app _ d.val.2) :
    IsColimit g d := by
  apply (bestIff _ _).mpr
  intro y
  obtain ⟨b,t,l,m,n⟩ := MotCompact.Reflect.solve g d y
  refine ⟨b,t,?_,l,m,n⟩
  have H := (bestIff h c).mp hc y
  rw [hx] at H
  obtain ⟨a,u,wa,al,am,an⟩ := H
  obtain ⟨v,w,wv,vl,vm,vn⟩ := hr y
  let R := (MonoidalClosed.pre r).app D
  let S := (MonoidalClosed.pre s).app D
  obtain ⟨q,ql,qm,qn⟩ := Interchange.paste (u ≫ (ihom Δ[2]).map R) (a ≫ w)
    (SSet.const z) (by rw [postFace,an,Category.assoc,Category.assoc,vm])
    (by rw [postFace,al,SSet.const_comp,SSet.const_comp,zr])
    (by rw [Category.assoc,vl,SSet.comp_const,SSet.const_comp,zl])
  have hv : Mot.WeakEquivalence (a ≫ v) :=
    (weak _).mp ((cancelRight _ _ ((weak _).mpr wv)).mpr ((weak _).mpr wa))
  have qn' : q ≫ edgeRestriction _ 1 = (a ≫ v) ≫ forgetEndpoints _ _ := by
    rw [qn,Category.assoc,vn,Category.assoc]
  have Hq : ∃ m : mappingSpace (apex g d) y ⟶ mappingSpace (Named (s ≫ g)) ((diagonal K D).app _ y),
      Mot.WeakEquivalence m ∧ q ≫ edgeRestriction _ 1 = m ≫ forgetEndpoints _ _ :=
    ⟨a ≫ v,hv,qn'⟩
  rw [← namedPre s g,← preDiagApp s y] at Hq
  obtain ⟨w',hw',qw⟩ := Hq
  rw [← weak,← cancelRight _ _ ((weak _).mpr (hs y)),weak]
  apply weakRelated (b := w') _ hw'
  refine MotCompact.Reflect.same (t ≫ (ihom Δ[2]).map S) q ?_ qw ?_ ?_
  · rw [postFace,n,Category.assoc,Category.assoc b,onMaps_eq]
  · rw [postFace,m,qm,postFace,am,Category.assoc,Category.assoc,act,act,
      ← CategoryTheory.Functor.map_comp,← CategoryTheory.Functor.map_comp]
    rw [show diagonal B D ≫ S = _ from preDiag s D,show diagonal J D ≫ R = _ from preDiag r D]
  · rw [postFace,l,ql,SSet.const_comp,SSet.const_comp,zm]

/-- Any functor preserving the presenting colimit has the required
pointwise extension value at its apex. The comma category need not be small. -/
theorem atPresentation [C.Quasicategory] [D.Quasicategory]
    (s : Small.{u} J.N) (t : FilteredAt Cardinal.aleph0.{u} J)
    (d : J ⟶ (compacts C : SSet)) (F : C ⟶ D)
    (c : Vertex (cocones (d ≫ Approximation.inc C))) (hc : IsColimit _ c)
    (b : Vertex (cocones ((d ≫ Approximation.inc C) ≫ F)))
    (hb : Diagram.imageCocone F _ c b) (col : IsColimit _ b) :
    let i := Approximation.inc C
    let x := apex _ c
    ∃ a : Vertex (cocones ((objects i x ≫ i) ≫ F)),
      a.val.1 = F.app _ x ∧ legs _ a = arrows i x ≫ act F ∧ IsColimit _ a := by
  intro i x
  let f := d ≫ i
  let g := (objects i x ≫ i) ≫ F
  obtain ⟨q⟩ := comparison i f c
  have ends := endsOf (𝟙 (elements i x))
  rw [Category.id_comp,Category.id_comp,SSet.comp_const] at ends
  obtain ⟨a,ax,al⟩ := realizeCocone g (F.app _ x) (arrows i x ≫ act F)
    (by rw [src,ev,show arrows i x ≫ evalAt C 1 0 = _ from ends.1])
    (by rw [tgt,ev,show arrows i x ≫ evalAt C 1 1 = _ from ends.2,SSet.const_comp])
  have eq : q.restrict ≫ g = diagram i f F := by
    unfold g x apex
    rw [← Category.assoc,← Category.assoc,q.over]
  refine ⟨a,ax,al,detectAssembly (index i f) q.restrict g (f ≫ F) (structureEdge i f F)
    (restriction s t f c hc q (i ≫ F)) (by rw [eq]; exact assemblyOnCompacts d F)
    b a (hb.1.trans ax.symm) col (Named (turn (q.triangle ≫ (ihom Δ[2]).map F))) ?_ ?_ ?_⟩
  · rw [transposeFace,postFace,q.left]
  · rw [transposeFace,postFace,q.right,Category.assoc,← legsImage hb,turnPre,
      ← namedPost,legsName]
  · erw [transposeFace,postFace,q.composite,Category.assoc,← al,turnPre,← namedPost,legsName]

theorem pointwiseIff (h : Result p) [D.Quasicategory] (F : category p ⟶ D) :
    PointwiseExtension (Approximation.inc (category p)) F ↔ CompactGeneration.PreservesFiltered F := by
  have : (category p).Quasicategory := p.presentable.1.choose_spec.1
  refine ⟨preservesFiltered F,?_⟩
  intro hf x
  obtain ⟨K,s,t,d,c,hc,rfl⟩ := presentation h x
  obtain ⟨b,hb,col⟩ := hf K s t _ c hc
  exact atPresentation s t d F c hc b hb col

end FilteredExtension

theorem ordinaryOfFiltered (h : Result p) (hd : Presentable.{u+1,u} D)
    (kan : KanFamilies (compacts (category p)).ι D)
    (back : ∀ f : category p ⟶ D, CompactGeneration.PreservesFiltered f →
      FinitePreserving ((compacts (category p)).ι ≫ f) → Relations.Preserves.{u+1,u} f) :
    Ordinary (compacts (category p)).ι D := by
  have : D.Quasicategory := hd.1.choose_spec.1
  exact ordinaryOfKan h hd kan
    (fun f hf => (FilteredExtension.pointwiseIff h f).mpr (fun J s _ => hf J s))
    (fun f hf => back f ((FilteredExtension.pointwiseIff h f).mp hf))


namespace FilteredExtension
open Mot.MappingUniversal MotMappingCore.Pointwise.Comparison
open MotMappingPointwise.Family MotYonedaFree.Transport MonoidalClosed
open Interchange
open scoped SSet.modelCategoryQuillen
variable {B J : SSet.{u+1}}

open MotCompact.Sections SSet
lemma existsOfRestriction [D.Quasicategory] (s : J ⟶ B) (g : B ⟶ D)
    (hs : RestrictionTest s g) (c : Vertex (cocones (s ≫ g))) (hc : IsColimit _ c) :
    ∃ d, IsColimit g d := by
  let S := (MonoidalClosed.pre s).app D
  let x := apex _ c
  have liftTest : ∃ e : Maps x g ⟶ Maps x (s ≫ g),
      Mot.WeakEquivalence e ∧ e ≫ forgetEndpoints _ _ = forgetEndpoints _ _ ≫ act S := by
    unfold Maps
    rw [← namedPre s g,← preDiagApp s x]
    exact ⟨_,hs x,onMaps_eq _ _ _⟩
  obtain ⟨e,w,k⟩ := liftTest
  have : (Maps x g).KanComplex := mappingKan _ _
  have : (Maps x (s ≫ g)).KanComplex := mappingKan _ _
  obtain ⟨b,H,l,r⟩ := MotMappingCopowers.onto e w
    (restrictTo _ (barS _ c pt) (barT _ c pt))
  let a : pt ⟶ cocones g := pack (SSet.const x) (b ≫ forgetEndpoints _ _)
    (by rw [(Mot.MappingUniversal.mem b).1,show fixedDiagram g = SSet.const (Named g)
      from (constName _ g).symm,SSet.comp_const])
    (by rw [(Mot.MappingUniversal.mem b).2,SSet.const_comp])
  let d : Vertex (cocones g) := a.app _ (PUnit.unit : Vertex pt)
  have hd : apex g d = x := constVertex (A := pt) x PUnit.unit
  let p : Vertex (cocones (s ≫ g)) :=
    (mapPaths (k := diagonal J D) (𝟙 D) S
      (by rw [Category.id_comp,fixedDiagram,fixedDiagram,← constName,← constName,
          SSet.const_comp,namedPre])
      (by rw [Category.id_comp]; exact (preDiag s D).symm)).app _ d
  have hp : apex _ p = apex _ d := rfl
  have ht : IsColimit _ p := by
    apply (bestIff _ _).mpr
    intro y
    have u : ι₀ ≫ H ≫ forgetEndpoints _ _ = SSet.const c.val.2 := by rw [← Category.assoc,l]; rfl
    have v : ι₁ ≫ H ≫ forgetEndpoints _ _ = SSet.const p.val.2 := by
      rw [← Category.assoc,r,Category.assoc,k,← Category.assoc]
      exact constPt _
    have h : Best (s ≫ g) x y c.val.2 := (bestIff _ _).mp hc y
    have he := hp.trans hd
    clear l r
    generalize x = z at he H u v h
    subst z
    exact moveBest _ p y _ h H u v
  refine ⟨d,(bestIff _ _).mpr ?_⟩
  intro y
  obtain ⟨m,t,l',r',n⟩ := MotCompact.Reflect.solve g d y
  refine ⟨m,t,?_,l',r',n⟩
  have h := (bestIff _ _).mp ht y
  unfold Best Maps at h
  rw [hp,← namedPre s g,← preDiagApp s y] at h
  obtain ⟨v,q,hv,ql,qr,qn⟩ := h
  rw [← weak,← cancelRight _ _ ((weak _).mpr (hs y)),weak]
  apply weakRelated (b := v) _ hv
  refine MotCompact.Reflect.same (t ≫ (ihom Δ[2]).map S) q ?_ qn ?_ ?_
  · rw [postFace,n,Category.assoc,Category.assoc m,onMaps_eq]
  · rw [postFace,r',qr,Category.assoc,act,act,← CategoryTheory.Functor.map_comp]
    rw [show diagonal B D ≫ S = _ from preDiag s D]
  · rw [postFace,l',ql,SSet.const_comp]; rfl


open Border Contraction
open MotMappingCopowers hiding turn
open Approximation

lemma liftCompactArrow {T : SSet.{u+1}} (a : T ⟶ Arr C)
    (f g : T ⟶ (compacts C : SSet)) (l : a ≫ src C = f ≫ Approximation.inc C)
    (r : a ≫ tgt C = g ≫ Approximation.inc C) :
    ∃ b : T ⟶ Arr (compacts C : SSet), b ≫ src _ = f ∧ b ≫ tgt _ = g ∧
      b ≫ act (Approximation.inc C) = a := by
  have hv (z : Vertex (Δ[1] ⊗ T)) : Compact.{u+1,u} ((uncurry a).app _ z) := by
    let p := SSet.const (X := pt) z.2
    have h := vertexOfArrow (P := Compact.{u+1,u}) (onPart (f.app _ z.2))
      (onPart (g.app _ z.2)) (p ≫ a)
      (by rw [Category.assoc,l,← Category.assoc]; unfold p; rw [SSet.const_comp,SSet.const_comp]; rfl)
      (by rw [Category.assoc,r,← Category.assoc]; unfold p; rw [SSet.const_comp,SSet.const_comp]; rfl)
      (z.1,PUnit.unit)
    rw [uncurry_natural_left] at h
    change Compact.{u+1,u} ((uncurry a).app _ (z.1,p.app _ (PUnit.unit : Vertex pt))) at h
    unfold p at h
    rw [constVertex] at h
    exact h
  let b := curry (intoPart _ hv)
  have e : b ≫ act (Approximation.inc C) = a := by
    unfold b
    rw [act,← curry_natural_right]
    exact curry_uncurry a
  refine ⟨b,?_,?_,e⟩
  · apply (cancel_mono (Approximation.inc C)).mp
    rw [src,← ev,e,l]
  · apply (cancel_mono (Approximation.inc C)).mp
    rw [tgt,← ev,e,r]

lemma stageRetraction (d : J ⟶ (compacts C : SSet)) :
    let i := Approximation.inc C
    let f := d ≫ i
    ∃ (s : J ⟶ TotalElements i f) (R : Retraction (index i f) s),
      s ≫ obj i f = d ∧ s ≫ R.hom ≫ act (obj i f) = still d := by
  intro i f
  let A := (compacts C : SSet)
  let U := TotalElements i f
  let G := fst A J ≫ i
  let K := snd A J ≫ f
  let a := Interchange.arrow i f
  have l : a ≫ src C = obj i f ≫ i := (endsOf (𝟙 U)).1
  have r : a ≫ tgt C = index i f ≫ f := (endsOf (𝟙 U)).2
  obtain ⟨b,bs,bt,bi⟩ := liftCompactArrow a (obj i f) (index i f ≫ d) l r
  let s : J ⟶ U := pack (lift d (𝟙 J)) (still f)
    (by rw [src,stillEnd]; rfl) (by rw [tgt,stillEnd]; rfl)
  obtain ⟨w,w₀,w₁⟩ := Square.glue (deg 1 a) (deg 1 a) rfl
  obtain ⟨v,vo,vj⟩ := pairArrow b (still (index i f))
  obtain ⟨H,hv,hl⟩ := bundle (f := G) (g := K) v w
    (by unfold G; rw [← Square.left,w₁,degId 1 a 2 (.inr rfl),← actComp,vo,bi])
    (by
      unfold K
      rw [← Square.right,w₀,MotMappingExistence.degOther 1 a 0 (.inr ⟨rfl,rfl⟩),← actComp,vj,stillPost]
      exact congrArg still r)
  have ho : H ≫ act (obj i f) = b := by
    change H ≫ act (Mot.MappingUniversal.base G K ≫ fst _ _) = _
    rw [← actComp,hv,vo]
  have hj : H ≫ act (index i f) = still (index i f) := by
    change H ≫ act (Mot.MappingUniversal.base G K ≫ snd _ _) = _
    rw [← actComp,hv,vj]
  refine ⟨s,⟨rfl,H,?_,?_⟩,rfl,?_⟩
  · apply over_ext
    · apply CartesianMonoidalCategory.hom_ext
      · change (H ≫ src U) ≫ obj i f = obj i f
        rw [src,← ev,ho]; exact bs
      · change (H ≫ src U) ≫ index i f = index i f
        rw [src,← ev,hj,stillEnd]
    · change (H ≫ src U) ≫ leg G K = a
      rw [src,← ev,hl,← Square.bottom,w₀,degId 1 a 2 (.inr rfl)]
  · apply over_ext
    · apply CartesianMonoidalCategory.hom_ext
      · change (H ≫ tgt U) ≫ obj i f = index i f ≫ d
        rw [tgt,← ev,ho]; exact bt
      · change (H ≫ tgt U) ≫ index i f = index i f
        rw [tgt,← ev,hj,stillEnd]
    · change (H ≫ tgt U) ≫ leg G K = index i f ≫ still f
      rw [tgt,← ev,hl,← Square.top,w₁,MotMappingExistence.degOther 1 a 0 (.inr ⟨rfl,rfl⟩),stillPre]
      exact congrArg still r
  · change s ≫ H ≫ act (obj i f) = still d
    rw [ho]
    have eq : (s ≫ b) ≫ act i = still d ≫ act i := by
      rw [Category.assoc,bi,stillPost]; rfl
    apply uncurry_injective
    apply (cancel_mono i).mp
    rw [← uncurry_natural_right,← uncurry_natural_right]
    exact congrArg uncurry eq


lemma testSection [D.Quasicategory] (s : J ⟶ B) (r : B ⟶ J) (R : Retraction r s)
    (f : B ⟶ D) (h : s ≫ R.hom ≫ act f = still (s ≫ f)) :
    RestrictionTest s f := by
  let P := (MonoidalClosed.pre s).app D
  let Q := (MonoidalClosed.pre r).app D
  let H : Retraction P Q := by
    refine ⟨?_,induced D R.hom,?_,?_⟩
    · simpa only [pre_map,pre_id,NatTrans.comp_app,NatTrans.id_app] using
        congrArg (fun k => (MonoidalClosed.pre k).app D) R.section_eq
    · rw [src,inducedEnd,show R.hom ≫ evalAt _ 1 0 = _ from R.start,pre_id]; rfl
    · rw [tgt,inducedEnd,show R.hom ≫ evalAt _ 1 1 = _ from R.finish,pre_map]; rfl
  intro y
  rw [← preDiagApp r y]
  apply H.maps
  · change (induced D R.hom).app _ (((MonoidalClosed.pre r).app D).app _ _) = _
    rw [preDiagApp,inducedConstant]
  · change (act P).app _ ((induced D R.hom).app _ _) = _
    unfold P
    rw [inducedAt,act,namedPost,← turnPre,h,namedPre,frozen,diagonalNamed]
    congr 1
    apply uncurry_injective
    rw [turn,still,uncurry_curry,uncurry_curry,constName,uncurry_natural_left,name,uncurry_curry]
    rfl

theorem commaColimit (h : Result p) (hd : Presentable.{u+1,u} D)
    (g : (compacts (category p) : SSet) ⟶ D) (x : Vertex (category p)) :
    ∃ c, IsColimit (objects (Approximation.inc (category p)) x ≫ g) c := by
  have : D.Quasicategory := hd.1.choose_spec.1
  have : (category p).Quasicategory := p.presentable.1.choose_spec.1
  obtain ⟨K,kS,kF,d,c,hc,rfl⟩ := presentation h x
  let i := Approximation.inc (category p)
  let f := d ≫ i
  obtain ⟨q⟩ := comparison i f c
  suffices a : ∃ b, IsColimit (q.restrict ≫ objects i (apex f c) ≫ g) b by
    obtain ⟨b,hb⟩ := a
    exact existsOfRestriction _ _ (restriction kS kF f c hc q g) b hb
  have eq : q.restrict ≫ objects i (apex f c) ≫ g = obj i f ≫ g := by
    exact (Category.assoc q.restrict (objects i (apex f c)) g).symm.trans (congrArg (· ≫ g) q.over)
  apply (congrArg (fun t : TotalElements i f ⟶ D => ∃ b, IsColimit t b) eq).mpr
  obtain ⟨s,R,so,sh⟩ := stageRetraction d
  obtain ⟨b,hb⟩ := hd.2 K kS (s ≫ obj i f ≫ g)
  refine existsOfRestriction _ _ (testSection s _ R _ ?_) b hb
  erw [← actComp,← Category.assoc s,sh,stillPost,← Category.assoc s,so]

end FilteredExtension
end GeoVolumeTwo.MotExtension

namespace GeoVolumeTwo.MotExtension.RelativeKan
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open Mot Mot.MappingUniversal MotMappingCore MotMappingCore.Pointwise MotMappingPointwise
open MotYonedaFree MotYonedaFree.Transport Family Border SSet
open MotMappingCore.Pointwise.Comparison
open MotYonedaFree.Coherence MotYonedaFree.Coherence.Patch
variable {A B E Y K : SSet.{u}} {i : A ⟶ B} {S : Y.Subcomplex} {b : A ⊗ Y ⟶ E}

/-- Existence is required only for diagrams induced from the source. -/
def ComputableAt (i : A ⟶ B) (E : SSet.{u}) : Prop :=
  ∀ (x : Vertex B) (g : A ⟶ E), ∃ c, IsColimit (objects i x ≫ g) c

abbrev familyAt (i : A ⟶ B) (x : Vertex B) (b : A ⊗ Y ⟶ E) :=
  (objects i x ▷ Y) ≫ b

/-- Encode a partial system of cones over one base vertex by a single
map to the total category of cocones. -/
lemma encode {x : Vertex B} (p : Patch i (SSet.const x) b S) :
    ∃ z : (S : SSet) ⟶ Total 0 (elements i x) E,
      z ≫ Frame.proj = S.ι ≫ curry (familyAt i x b) ∧ z ≫ Frame.tip = p.obj ∧
      (∀ {n} (y : Y.obj n) (h : y ∈ S.obj n) a e,
        (Border.swap (z ≫ Frame.line)).app n (toElements x a e,⟨y,h⟩) = p.leg y h a e) ∧
      ∀ y : Vertex (S : SSet), p.UniversalAt y.val y.property → Relative.Initial (z.app _ y) := by
  obtain ⟨k,hk,kt,kl⟩ := Coherence.fiber i x
  let J := elements i x
  let legs : J ⊗ (S : SSet) ⟶ Arr E := {
    app n := ↾fun a => p.leg a.2.val a.2.property (k.app n a.1) (evalEq hk a.1)
    naturality := by
      intro n m f
      ext a
      symm
      refine (p.ln f _ _ _ _).trans (p.atEqual rfl ?_)
      exact (NatTrans.naturality_apply k f a.1).symm }
  obtain ⟨w,hw⟩ := swapSurj legs
  obtain ⟨z,u,v,l⟩ := Frame.make 0 (diagonal J E) (S.ι ≫ curry (familyAt i x b)) p.obj w
    (by
      apply uncurry_injective
      change uncurry (w ≫ evalAt _ 1 0) = _
      rw [← swapEnd,hw,uncurry_natural_left,uncurry_curry]
      ext n a
      exact (p.left _ a.2.property _ (evalEq hk a.1)).trans
        (congrArg (fun t => b.app n (t,a.2.val)) (evalEq kt a.1)))
    (by
      apply uncurry_injective
      change uncurry (w ≫ evalAt _ 1 1) = _
      rw [← swapEnd,hw,diagonal,uncurry_natural_left,uncurry_curry]
      ext n a
      exact p.right _ a.2.property _ (evalEq hk a.1))
  refine ⟨z,u,v,?_,?_⟩
  · rw [l,hw]
    intro n y h a e
    let t := toElements x a e
    exact p.atEqual rfl (lineExt ((evalEq hk t).trans e.symm) (evalEq kt t) (evalEq kl t))
  · intro y hy
    obtain ⟨L,hL,eq⟩ := hy x k hk kt kl (constVertex _ _)
    have d : atParam J y ≫ legs = L := by
      ext n a
      exact (eq a _ rfl _ _).symm
    have proj : Frame.proj.app _ (z.app _ y) = Named (objects i x ≫ atParam A y.val ≫ b) := by
      change (z ≫ Frame.proj).app _ y = _
      rw [u,NatTrans.comp_app,ConcreteCategory.comp_apply,paramName,familyAt,atWhisker]
      rfl
    apply (conePin _ _ proj).mpr
    change ConeAt _ ((z ≫ Frame.tip).app _ y) (turn (unname ((z ≫ Frame.line).app _ y)))
    rwa [v,l,← paramSwap,hw,d]

lemma realizeFiber {x : Vertex B} (p : Patch i (SSet.const x) b S)
    {P : Vertex Y → Prop} (d : Y ⟶ E) (L : elements i x ⊗ Y ⟶ Arr E)
    (left : L ≫ src E = familyAt i x b) (right : L ≫ tgt E = snd _ _ ≫ d)
    (tip : S.ι ≫ d = p.obj)
    (line : ∀ {n} (y : Y.obj n) (h : y ∈ S.obj n) a e,
      L.app n (toElements x a e,y) = p.leg y h a e)
    (hc : ∀ y, P y → ConeAt (objects i x ≫ atParam A y ≫ b) (d.app _ y)
      (atParam (elements i x) y ≫ L)) :
    ∃ q : Patch i (SSet.const x) b ⊤, p.Extends q ∧
      ∀ y, P y → q.UniversalAt y trivial := by
  let J := elements i x
  let q : Patch i (SSet.const x) b ⊤ := {
    apex y _ := d.app _ y
    leg y _ a h := L.app _ (toElements x a h,y)
    an := fun g y _ => (NatTrans.naturality_apply d g y).symm
    ln := fun g y _ a h => (NatTrans.naturality_apply L g ((toElements x a h,y) : (J ⊗ Y : SSet).obj _)).symm
    left := fun y _ a h => evalEq left (toElements x a h,y)
    right := fun y _ a h => evalEq right (toElements x a h,y) }
  refine ⟨q,⟨le_top,?_,?_⟩,?_⟩
  · intro n y h
    exact evalEq tip (⟨y,h⟩ : (S : SSet).obj n)
  · exact fun y h a e => line y h a e
  · intro y py t k _ kt kl eq
    rw [constVertex] at eq
    subst t
    refine ⟨_,hc y py,?_⟩
    rintro n a _ rfl _ h
    have ha : a = toElements x (k.app _ a) h :=
      Subtype.ext (Prod.ext (evalEq kt a).symm (evalEq kl a).symm)
    exact congrArg (fun z => L.app n (z,(SSet.const (X := J) y).app _ a)) ha

lemma fillFiber [E.Quasicategory] (col : ComputableAt i E) {x : Vertex B}
    (p : Patch i (SSet.const x) b S) {P : Vertex Y → Prop} (st : Start S P)
    (init : ∀ y h, P y → p.UniversalAt y h) :
    ∃ q : Patch i (SSet.const x) b ⊤, p.Extends q ∧
      ∀ y, P y → q.UniversalAt y trivial := by
  let J := elements i x
  let f := familyAt i x b
  obtain ⟨z,proj,tip,line,univ⟩ := encode p
  obtain ⟨w,hw,e,u⟩ := Relative.extend J (curry f) S z proj P (fun n => st (n+1))
    (fun t h => univ t (init _ _ h)) (by
      intro t _
      rw [paramName,unnameNamed]
      unfold f familyAt
      rw [atWhisker]
      exact col x _)
  let L := Border.swap (w ≫ Frame.line)
  have left : L ≫ src E = f := by
    unfold L
    rw [src,swapEnd,show (w ≫ Frame.line) ≫ evalAt _ 1 0 = _ from (Frame.sides w).1,hw,
      uncurry_curry]
  have right : L ≫ tgt E = snd J Y ≫ w ≫ Frame.tip := by
    unfold L
    rw [tgt,swapEnd,show (w ≫ Frame.line) ≫ evalAt _ 1 1 = _ from (Frame.sides w).2]
    change uncurry ((w ≫ Frame.tip) ≫ curry (snd J E)) = _
    rw [uncurry_natural_left,uncurry_curry]
    rfl
  refine realizeFiber p (w ≫ Frame.tip) L left right ?_ ?_ ?_
  · rw [← Category.assoc,e,tip]
  · rw [← e,Category.assoc,swapLeft] at line
    intro n y h a ha
    exact line y h a ha
  · intro y py
    have hc := (coneFamily w f hw y).mp (u y py)
    unfold f familyAt at hc
    rwa [atWhisker] at hc

/-- Universality is carried at every vertex over the chosen parameters.
This stronger inductive conclusion avoids a separate validity argument
after filling the simplex. -/
theorem fillCell [B.Quasicategory] [E.Quasicategory] (col : ComputableAt i E)
    (n : ℕ) (α : Δ[n] ⟶ B) (f : A ⊗ K ⟶ E) (T : K.Subcomplex)
    (P : Vertex K → Prop) (st : Start T P)
    (p : Patch i (along K α) (family n f) (rim n T))
    (hp : ∀ y h, P y.2 → p.UniversalAt y h) :
    ∃ q : Patch i (along K α) (family n f) ⊤, p.Extends q ∧
      ∀ y : Vertex (domain K n), P y.2 → q.UniversalAt y trivial := by
  induction n generalizing K with
  | zero =>
    have eq : along K α = SSet.const (SSet.yonedaEquiv α) := by
      unfold along
      conv_lhs => rhs; rw [← SSet.yonedaEquiv.symm_apply_apply α,yonedaEquiv_symm_zero]
      rw [SSet.comp_const]
    revert p
    rw [eq]
    intro p hp
    refine fillFiber col p (P := fun y => P y.2) ?_ hp
    intro d z h
    apply st d z.2
    exact fun k => h ((Subcomplex.mem_unionProd_iff _ _ z).mpr (.inl k))
  | succ n ih =>
    obtain ⟨q,m⟩ := deform p (fixed K n) (old n T) (collapse K n)
      (by apply NatTrans.ext; funext l; ext a; refine Prod.ext ?_ rfl; apply stdSimplex.ext; intro j; rfl)
      collapseFix (lands T) (by intros; rfl)
    suffices e : p.Solves by
      obtain ⟨w,u⟩ := e
      exact ⟨w,u,fun y hy => u.univ (hp y (rimAll T y) hy)⟩
    apply finish m
    let pullback := q.pull (front K n) (R := rim n (rim 1 T))
      (fun _ _ h => (frontRim T _).mpr h)
    suffices h : ∀ y h, nextP P y.2 → pullback.UniversalAt y h by
      obtain ⟨a,k,_⟩ := ih (stdSimplex.δ (Fin.last (n+1)) ≫ α) ((A ◁ snd I K) ≫ f)
        (rim 1 T) (nextP P) (nextStart st) pullback h
      exact ⟨a,k⟩
    rintro ⟨v,t,y⟩ h ⟨ht,hy⟩
    change t = time 0 _ at ht
    subst t
    apply pullUniv
    let z : Vertex (domain K (n+1)) := ((stdSimplex.δ (Fin.last (n+1))).app _ v,y)
    exact m.univ z (hp z (rimAll T z) hy) _

/-- Away from its boundary a nondegenerate cell has unique lifts. -/
lemma cellUnique {n : ℕ} (a : B.nonDegenerate n) {m : SimplexCategoryᵒᵖ}
    (z w : (Δ[n] : SSet.{u}).obj m) (hz : z ∉ (∂Δ[n]).obj m)
    (e : (SSet.yonedaEquiv.symm a.val).app m z = (SSet.yonedaEquiv.symm a.val).app m w) :
    z = w := by
  apply stdSimplex.objEquiv.injective
  have : Epi (stdSimplex.objEquiv z) :=
    SimplexCategory.epi_iff_surjective.mpr (not_not.mp hz)
  exact B.unique_nonDegenerate_map _ _ a rfl _ a e

variable {f : A ⊗ K ⟶ E} {T : K.Subcomplex}

/-- A maximal stage must contain the image of every cell for which
it already contains exactly the boundary. -/
lemma adjoin [B.Quasicategory] [E.Quasicategory] (col : ComputableAt i E)
    (p : Stage i f T) {n : ℕ} (a : B.nonDegenerate n)
    (h : p.region.preimage (SSet.yonedaEquiv.symm a.val) = ∂Δ[n]) :
    ∃ q, p ≤ q ∧ q.region = p.region ⊔ Subcomplex.range (SSet.yonedaEquiv.symm a.val) := by
  let α := SSet.yonedaEquiv.symm a.val
  let r := α ▷ K
  let U := p.region ⊔ Subcomplex.range α
  have eq : (p.region.unionProd T).preimage r = rim n T := by
    change (p.region.preimage α).unionProd T = _
    rw [show p.region.preimage α = _ from h]
  obtain ⟨g,e,v⟩ := fillCell col n α f T (fun _ => True) (fun _ _ _ => trivial)
    (p.data.pull r eq.ge) (fun y hy _ => pullUniv _ _ _ y hy (p.valid _ _))
  have glue := attachValid p.data p.valid r eq.ge eq.le (U := U.unionProd T)
  have unique : ∀ {m} (z w : (domain K n).obj m), z ∉ (rim n T).obj m →
      r.app m z = r.app m w → z = w := by
    intro m z w hz he
    apply Prod.ext
    · apply cellUnique a _ _ _ (congrArg Prod.fst he)
      exact fun k => hz ((Subcomplex.mem_unionProd_iff _ _ z).mpr (.inr k))
    · exact congrArg (fun t : (B ⊗ K : SSet).obj m => t.2) he
  have old : p.region.unionProd T ≤ U.unionProd T := by
    intro m y
    erw [Subcomplex.mem_unionProd_iff,Subcomplex.mem_unionProd_iff]
    exact Or.imp_right Or.inl
  have inside : ∀ {m} (z : (domain K n).obj m), r.app _ z ∈ (U.unionProd T).obj m :=
    fun z => (Subcomplex.mem_unionProd_iff _ _ _).mpr (.inr (.inr ⟨z.1,rfl⟩))
  have cover : ∀ {m} (y : (B ⊗ K : SSet).obj m), y ∈ (U.unionProd T).obj m →
      y ∉ (p.region.unionProd T).obj m → ∃ z, r.app m z = y := by
    intro m y
    erw [Subcomplex.mem_unionProd_iff,Subcomplex.mem_unionProd_iff]
    rintro (k|k|⟨z,hz⟩) no
    · exact (no (.inl k)).elim
    · exact (no (.inr k)).elim
    · exact ⟨(z,y.2),Prod.ext hz rfl⟩
  obtain ⟨d,ext,valid,_⟩ := glue unique old inside cover g e (fun y _ => v y trivial)
  exact ⟨⟨U,d,valid⟩,⟨le_sup_left,ext⟩,rfl⟩

lemma globalPatch [B.Quasicategory] [E.Quasicategory] (col : ComputableAt i E)
    (p : Stage i f T) :
    ∃ q : Patch i (fst B K) (input B f) ⊤, p.data.Extends q ∧ q.Valid := by
  obtain ⟨q,pq,maximal⟩ := zorn_le_nonempty_Ici₀ p (fun c _ => Stage.bound c) p le_rfl
  have full : ⊤ ≤ q.region := by
    by_contra h
    obtain ⟨n,a,ha⟩ := Stage.missing q.region h
    obtain ⟨r,qr,hr⟩ := adjoin col q a ha
    have incl := (maximal qr).1
    rw [hr,sup_le_iff] at incl
    have absurd := Subcomplex.preimage_monotone (SSet.yonedaEquiv.symm a.val) incl.2
    dsimp only at absurd
    rw [ha,Subcomplex.preimage_range] at absurd
    exact (boundary_lt_top n).not_ge absurd
  have eq : q.region.unionProd T = ⊤ :=
    top_unique (fun _ y _ => (Subcomplex.mem_unionProd_iff _ _ y).mpr (.inr (full _ trivial)))
  have goal : ∃ d : Patch i (fst B K) (input B f) (q.region.unionProd T),
      p.data.Extends d ∧ d.Valid := ⟨q.data,pq.2,q.valid⟩
  rwa [eq] at goal

theorem kan [B.Quasicategory] [E.Quasicategory] [Mono i]
    (full : Contraction.FullOnVertices i) (col : ComputableAt i E) :
    KanFamilies i E := by
  apply ofExtension i full
  intro m hm Z U g a H G spec
  obtain ⟨stage,bd,inside,values,edges⟩ := startStage hm spec
  obtain ⟨q,e,v⟩ := globalPatch col stage
  have agree : (prescribed spec.boundary).Extends q :=
    ⟨bd.le.trans e.le,fun y h => (e.obj _ _).trans (bd.obj y h),
      fun y h z w => (e.line _ _ _ _).trans (bd.line y h z w)⟩
  refine ⟨_,_,resultCones q v,?_,?_,?_,?_⟩
  · ext n t
    exact agree.obj (t.1,t.2.val) t.2.property
  · ext n t
    exact (e.obj _ (inside t)).trans (values t)
  · ext n t
    exact agree.line ((Coherence.over i).app n t.1,t.2.val) t.2.property t.1 rfl
  · ext n t
    let y : (A ⊗ Z : SSet).obj n := ((tgt A).app n t.1,t.2)
    let z := m.app n t.1
    have w : (Coherence.over i).app n z = i.app n y.1 := evalEq hm.proj t.1
    have step := (e.line _ (inside y) z w).trans (edges y z w)
    refine Eq.trans ?_ (step.trans (imageLeg hm spec y z w t.1 rfl))
    exact q.atEqual (Prod.ext w rfl) rfl

end GeoVolumeTwo.MotExtension.RelativeKan

namespace GeoVolumeTwo.MotExtension
open Mot Mot.Extension Mot.CompactSmash Mot.Pointed Mot.Motivic MotYonedaFree
variable {k : Type u} [Field k] {M : Model k} {p : Construction M} {D : SSet.{u+1}}

theorem compactKanFamilies (h : Result p) (hd : Presentable.{u+1,u} D) :
    KanFamilies (compacts (category p)).ι D := by
  have : D.Quasicategory := hd.1.choose_spec.1
  have : (category p).Quasicategory := p.presentable.1.choose_spec.1
  apply RelativeKan.kan _ (fun x g => FilteredExtension.commaColimit h hd g x)
  intro T f hf
  refine ⟨intoPart (P := Compact.{u+1,u}) f ?_,rfl⟩
  intro z
  obtain ⟨a,ha⟩ := hf z
  rw [← ha]
  exact onPart a

theorem ordinaryOfPreservation (h : Result p) (hd : Presentable.{u+1,u} D)
    (back : ∀ f : category p ⟶ D, CompactGeneration.PreservesFiltered f →
      FinitePreserving ((compacts (category p)).ι ≫ f) → Relations.Preserves.{u+1,u} f) :
    Ordinary (compacts (category p)).ι D :=
  ordinaryOfFiltered h hd (compactKanFamilies h hd) back

end GeoVolumeTwo.MotExtension

namespace GeoVolumeTwo.MotExtension
open Mot Mot.Extension Mot.CompactSmash Mot.Pointed Mot.Motivic MotYonedaFree
open MotYonedaFree.Transport MotCompact.Tests
variable {k : Type u} [Field k] {M : Model k} {p : Construction M} {D : SSet.{u+1}}

abbrev filteredFunctors (C D : SSet.{u+1}) :=
  fullPart (Mapping C D) (fun v => CompactGeneration.PreservesFiltered (unname v))

/-- Restriction of filtered-colimit-preserving functors to the compact
objects is a trivial fibration, with the entire functor category as target. -/
theorem filteredRestriction (h : Result p) (hd : Presentable.{u+1,u} D) :
    Kan.Trivial ((filteredFunctors (category p) D).ι ≫
      (MonoidalClosed.pre (compacts (category p)).ι).app D) := by
  have : D.Quasicategory := hd.1.choose_spec.1
  apply (MotKan.boundary _).mp
  intro n
  refine ⟨fun {a b} sq => ?_⟩
  let X := filteredFunctors (category p) D
  obtain ⟨d,s,t,u⟩ := compactKanFamilies h hd n (a ≫ X.ι) b
    (fun y => (FilteredExtension.pointwiseIff h _).mpr (onPart (a.app _ y)))
    (by rw [Category.assoc]; exact sq.w)
  let l := intoPart (P := fun v => CompactGeneration.PreservesFiltered (unname v)) d
    (fun y => (FilteredExtension.pointwiseIff h _).mp (u y))
  have hl : l ≫ X.ι = d := rfl
  exact ⟨⟨l,(cancel_mono X.ι).mp (by rw [Category.assoc,hl,s]),
    by rw [← Category.assoc,hl]; exact t⟩⟩

theorem extendFiltered (h : Result p) (hd : Presentable.{u+1,u} D)
    (g : (compacts (category p) : SSet) ⟶ D) :
    ∃ F : category p ⟶ D, CompactGeneration.PreservesFiltered F ∧
      (compacts (category p)).ι ≫ F = g := by
  obtain ⟨x,hx⟩ := ontoVertex _ (filteredRestriction h hd) (Named g)
  refine ⟨unname x.val,onPart x,?_⟩
  rw [← unnameNamed ((compacts (category p)).ι ≫ unname x.val),← namedPre,namedUnname]
  exact (congrArg unname hx).trans (unnameNamed _)

theorem transformations (h : Result p) (hd : Presentable.{u+1,u} D)
    (F G : category p ⟶ D) (hf : CompactGeneration.PreservesFiltered F)
    (hg : CompactGeneration.PreservesFiltered G) :
    Relations.FullyFaithfulOn (compacts (category p)).ι F G := by
  have : D.Quasicategory := hd.1.choose_spec.1
  have : (Mapping (compacts (category p) : SSet) D).Quasicategory :=
    MotMappingCore.exponentials.2 _ _
  let P := fun v : Vertex (Mapping (category p) D) => CompactGeneration.PreservesFiltered (unname v)
  let X := fullPart _ P
  have mem (f : category p ⟶ D) (w : CompactGeneration.PreservesFiltered f) :
      Named f ∈ X.obj _ := by
    intro a
    rw [show a = 𝟙 _ from Subsingleton.elim _ _,CategoryTheory.Functor.map_id,ConcreteCategory.id_apply]
    unfold P
    rwa [unnameNamed]
  let x : Vertex (X : SSet) := ⟨Named F,mem F hf⟩
  let y : Vertex (X : SSet) := ⟨Named G,mem G hg⟩
  obtain ⟨e,he⟩ := fullMapping P x y
  have : (Mapping (category p) D).Quasicategory := MotMappingCore.exponentials.2 _ _
  have : (filteredFunctors (category p) D : SSet).Quasicategory := fullQuasi P
  obtain ⟨a,ha,wa⟩ := fullyFaithfulOfCategorical
    (categoricalOfTrivial _ (filteredRestriction h hd)) x y
  unfold Relations.FullyFaithfulOn
  rw [← namedPre _ F,← namedPre _ G]
  refine ⟨e.hom ≫ a,?_,?_⟩
  · erw [Category.assoc,ha,CategoryTheory.Functor.map_comp,← Category.assoc,← Category.assoc]
    exact congrArg (· ≫ _) he
  · erw [← weak,cancelLeft _ _ (anodyne _ (SSet.anodyneExtensions.of_isIso _)),weak]
    exact wa

end GeoVolumeTwo.MotExtension

namespace GeoVolumeTwo.MotExtension.FiniteAssembly
open Mot Mot.MappingUniversal MotMappingCore MotMappingCore.Pointwise MotMappingPointwise
open MotYonedaFree MotYonedaFree.Transport Family Border SSet
open MotCompactAssembly MotCompactAssembly.Cover MotCompactAssembly.Assembly
open MotMappingCore.Pointwise.Comparison
open CategoryTheory CartesianMonoidalCategory MonoidalCategory MonoidalClosed
variable {K C D : SSet.{u+1}} {f : K ⟶ C}

lemma cofinalTest [C.Quasicategory] (f : K ⟶ C) :
    Interchange.RestrictionTest (π K) f := by
  intro y
  let p := (MonoidalClosed.pre (π K)).app C
  have h : ∃ e : Legs f y ⟶ Legs (π K ≫ f) y, Mot.WeakEquivalence e ∧
      e ≫ forgetEndpoints _ _ = forgetEndpoints _ _ ≫ act p :=
    ⟨pull (π K) f y,cofinal f y,rfl⟩
  unfold Legs frozen at h
  rw [← namedPre,← preDiagApp (π K) y] at h
  obtain ⟨e,w,l⟩ := h
  have eq : e = onMaps p _ _ := mapExt (l.trans (onMaps_eq p _ _).symm)
  rwa [eq] at w

lemma assemblyTest [C.Quasicategory] (x : Vertex (Left f)) (hx : Optimal x)
    (r : index K ⟶ C) (hr : x.val.1 = Named r) :
    Interchange.AssemblyTest (ρ K) (π K ≫ f) r x.val.2 := by
  have h := Compose.initialRep (G K C) (Named (π K ≫ f)) x (leftInitial hx)
  change x.val.1 = _ at hr
  change Compose.Rep _ _ x.val.1 x.val.2 at h
  rw [hr] at h
  intro y
  have e := h ((diagonal _ _).app _ y)
  unfold G at e
  rw [preDiagApp] at e
  exact e

/-- Factor the original cocone through the coherent family of finite
colimits, retaining the triangle witnessing the factorization. -/
lemma throughPieces [C.Quasicategory] (x : Vertex (Left f)) (hx : Optimal x)
    (r : index K ⟶ C) (hr : x.val.1 = Named r)
    (c : Vertex (Mot.cocones f)) (hc : IsColimit f c) :
    ∃ (d : Vertex (Mot.cocones r)) (w : Vertex (Tri (Mapping (W K) C))),
      IsColimit r d ∧ apex r d = apex f c ∧ (edgeRestriction _ 2).app _ w = x.val.2 ∧
      (edgeRestriction _ 0).app _ w = (act (G K C)).app _ d.val.2 ∧
      (edgeRestriction _ 1).app _ w =
        (act ((MonoidalClosed.pre (π K)).app C)).app _ c.val.2 := by
  obtain ⟨u,hu,lu,cu⟩ := Interchange.restrictColimit _ _ (cofinalTest f) c hc
  have eu : u.val.2 = (act ((MonoidalClosed.pre (π K)).app C)).app _ c.val.2 := by
    rw [← legsName,lu,turnPre,act,← namedPost,legsName]
  have endu := MotCompact.Reflect.barT _ u pt
  rw [← preDiagApp (ρ K) (apex _ u)] at endu
  obtain ⟨a,v,sa,ta,l,m,n⟩ := Compose.factor (G K C) (Named (π K ≫ f)) x
    (leftInitial hx) ((diagonal (index K) C).app _ (apex _ u)) u.val.2
    (MotCompact.Reflect.barS _ u pt) endu
  change SSet.const (X := pt) a ≫ src _ = SSet.const x.val.1 at sa
  rw [hr] at sa
  let p : pt ⟶ Mot.cocones r := pack (SSet.const (apex _ u)) (SSet.const a)
    (by rw [sa,show fixedDiagram r = SSet.const (Named r) from (constName _ _).symm,
      SSet.comp_const]) (by rw [ta,SSet.const_comp])
  let d : Vertex (Mot.cocones r) := p.app _ PUnit.unit
  let w : Vertex (Tri (Mapping (W K) C)) := v.app _ PUnit.unit
  have ad : apex _ d = apex _ u := constVertex (A := pt) _ PUnit.unit
  have wl : (edgeRestriction _ 2).app _ w = x.val.2 :=
    (Coherence.Patch.evalEq l PUnit.unit).trans (constVertex _ _)
  have wm : (edgeRestriction _ 0).app _ w = (act (G K C)).app _ d.val.2 :=
    Coherence.Patch.evalEq m PUnit.unit
  have wn : (edgeRestriction _ 1).app _ w = u.val.2 :=
    (Coherence.Patch.evalEq n PUnit.unit).trans (constVertex _ _)
  exact ⟨d,w,Interchange.assemble _ _ _ _ (assemblyTest x hx r hr) d u ad.symm cu w wl wm wn,
    ad.trans hu,wl,wm,wn.trans eu⟩

def post (F : C ⟶ D) (f : K ⟶ C) : Left f ⟶ Left (f ≫ F) :=
  mapPaths ((ihom (index K)).map F) ((ihom (W K)).map F)
    (by rw [Assembly.start,Assembly.start,comp_const,const_comp,namedPost,Category.assoc (π K) f F])
    ((MonoidalClosed.pre (ρ K)).naturality F)

abbrev piece (z : Vertex (index K)) := (z.obj 0).val

lemma restrictPiece (x : Vertex (Left f)) (z : Vertex (index K)) :
    ∃ c : pt ⟶ Mot.cocones ((piece z).ι ≫ f), At (SSet.const x) z c := by
  let p := SSet.const (X := pt) x
  let b := lift (SSet.const z) (𝟙 pt) ≫ value p
  let e := (spot z ▷ pt) ≫ Assembly.arrows p
  obtain ⟨c,t,l⟩ := makeCone ((piece z).ι ≫ f) b e
    (by unfold e; rw [Category.assoc,arrSrc]; rfl)
    (by
      unfold e b
      rw [Category.assoc,arrTgt,← Category.assoc,← Category.assoc]
      congr 1)
  refine ⟨c,t,?_⟩
  rw [arm,← Category.assoc,l,Category.assoc]

lemma postAt (F : C ⟶ D) (x : Vertex (Left f)) (z : Vertex (index K))
    (c : pt ⟶ Mot.cocones ((piece z).ι ≫ f)) (h : At (SSet.const x) z c) :
    At (SSet.const ((post F f).app _ x)) z (c ≫ mapCocone _ F) := by
  let a := SSet.const (X := pt) x
  have v : value (a ≫ post F f) = value a ≫ F := by
    unfold Assembly.value
    rw [← uncurry_natural_right]
    rfl
  have w : Assembly.arrows (a ≫ post F f) = Assembly.arrows a ≫ act F := by
    unfold Assembly.arrows
    rw [← swapRight]
    rfl
  rw [← SSet.const_comp]
  constructor
  · change (c ≫ tip _) ≫ F = _ ≫ value (a ≫ post F f)
    rw [v,h.1,Category.assoc]
  · have := monoEmbed (Arr C)
    have l : ((piece z : SSet) ◁ c) ≫ evaluateLeg _ = (spot z ▷ pt) ≫ Assembly.arrows a := by
      apply (cancel_mono (embed _)).mp
      rw [Category.assoc,Category.assoc]
      exact h.2
    unfold arm evaluateLeg
    erw [← Category.assoc,← swapLeft _ (c ≫ mapCocone _ F)]
    change Border.swap ((c ≫ leg _ _) ≫ act ((ihom (piece z : SSet)).map F)) ≫ embed _ =
      (spot z ▷ pt) ≫ Assembly.arrows (a ≫ post F f) ≫ embed _
    erw [swapRight,swapLeft _ c,w]
    unfold evaluateLeg at l
    rw [l,Category.assoc,Category.assoc,Category.assoc]

lemma postOptimal (F : C ⟶ D) (x : Vertex (Left f)) (hx : Optimal x)
    (hf : ∀ (z : Vertex (index K)) c, IsColimit ((piece z).ι ≫ f) c →
      IsColimit (((piece z).ι ≫ f) ≫ F) ((mapCocone _ F).app _ c)) :
    Optimal ((post F f).app _ x) := by
  intro z d hd
  obtain ⟨c,hc⟩ := restrictPiece x z
  have h := postAt F x z c hc
  have eq : d = c ≫ mapCocone _ F :=
    coneExt (hd.1.trans h.1.symm) (hd.2.trans h.2.symm)
  rw [eq]
  exact hf z _ (hx z c hc)


lemma faceMap {A B : SSet.{u+1}} (v : Vertex (Tri A)) (F : A ⟶ B) (j : Fin 3) :
    (edgeRestriction _ j).app _ (((ihom Δ[2]).map F).app _ v) =
      (act F).app _ ((edgeRestriction _ j).app _ v) := by
  exact Coherence.Patch.evalEq ((MonoidalClosed.pre (stdSimplex.δ j)).naturality F) v

lemma interchange {J : SSet.{u+1}} (s : J ⟶ K) (F : C ⟶ D)
    (v : Vertex (Arr (Mapping K C))) :
    (act ((ihom J).map F)).app _ ((act ((MonoidalClosed.pre s).app C)).app _ v) =
    (act ((MonoidalClosed.pre s).app D)).app _ ((act ((ihom K).map F)).app _ v) := by
  have e := congrArg ((ihom Δ[1]).map) ((MonoidalClosed.pre s).naturality F).symm
  rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp] at e
  exact Coherence.Patch.evalEq e v

theorem preserveByPieces [C.Quasicategory] [D.Quasicategory]
    (F : C ⟶ D) (c : Vertex (Mot.cocones f)) (hc : IsColimit f c)
    (localCol : ∀ a : FinitePieces K, ∃ z, IsColimit (a.val.ι ≫ f) z)
    (finite : ∀ (a : FinitePieces K) z, IsColimit (a.val.ι ≫ f) z →
      IsColimit ((a.val.ι ≫ f) ≫ F) ((mapCocone _ F).app _ z))
    (filtered : ∀ (r : index K ⟶ C) d, IsColimit r d →
      IsColimit (r ≫ F) ((mapCocone r F).app _ d)) :
    IsColimit (f ≫ F) ((mapCocone f F).app _ c) := by
  choose d hd using localCol
  obtain ⟨r,x,hx,hr,_⟩ := optimal f d hd
  obtain ⟨b,w,hb,eq,l,m,n⟩ := throughPieces x hx r hr c hc
  let x' := (post F f).app _ x
  have hx' : Optimal x' := postOptimal F x hx (fun z => finite (z.obj 0))
  have hr' : x'.val.1 = Named (r ≫ F) := by
    change ((ihom (index K)).map F).app _ x.val.1 = _
    rw [hr,namedPost]
  refine FilteredExtension.detectAssembly (ρ K) (π K) _ _ x'.val.2
    (cofinalTest (f ≫ F)) (assemblyTest x' hx' _ hr')
    ((mapCocone r F).app _ b) ((mapCocone f F).app _ c) (congrArg (F.app _) eq) (filtered r b hb)
    (((ihom Δ[2]).map ((ihom (W K)).map F)).app _ w) ?_ ?_ ?_
  · rw [faceMap,l]; rfl
  · rw [faceMap,m,G,interchange]; rfl
  · rw [faceMap,n,interchange]; rfl

end GeoVolumeTwo.MotExtension.FiniteAssembly

namespace GeoVolumeTwo.MotExtension
open Mot Mot.Extension Mot.CompactSmash Mot.Pointed Mot.Motivic
open MotMappingPointwise MotMappingCore.Pointwise
variable {C D K : SSet.{u+1}}

/-- The diagram of finite subcomplexes is small and filtered. It suffices
to check preservation on the restrictions of this particular diagram. -/
theorem preserveFromPieces (hc : Presentable.{u+1,u} C) [D.Quasicategory]
    (F : C ⟶ D) (h : CompactGeneration.PreservesFiltered F)
    (s : Small.{u} K.N) (f : K ⟶ C) (c : Vertex (cocones f)) (col : IsColimit f c)
    (pieces : ∀ (a : MotCompactAssembly.FinitePieces K) d, IsColimit (a.val.ι ≫ f) d →
      IsColimit ((a.val.ι ≫ f) ≫ F) ((mapCocone _ F).app _ d)) :
    ∃ d, Diagram.imageCocone F f c d ∧ IsColimit _ d := by
  have : C.Quasicategory := hc.1.choose_spec.1
  apply (imageCocone_iff _ _ _).mpr
  refine FiniteAssembly.preserveByPieces F c col ?_ pieces ?_
  · intro a
    exact hc.2 _ (HasCardinalLT.small ((MotCompact.finiteBelow _).mpr a.property)) _
  · intro r d hd
    exact (imageCocone_iff _ _ _).mp
      (h _ (MotCompact.nerveSmall (MotCompact.piecesSmall s)) (MotCompact.piecesFiltered K) r d hd)

/-- Finite colimits and small filtered colimits suffice for all small colimits. -/
theorem allOfFiniteFiltered (hc : Presentable.{u+1,u} C) [D.Quasicategory]
    (F : C ⟶ D) (h : CompactGeneration.PreservesFiltered F)
    (hf : FinitePreserving F) : Relations.Preserves.{u+1,u} F := by
  intro K s f c col
  apply preserveFromPieces hc F h s f c col
  intro a d hd
  exact (imageCocone_iff _ _ _).mp
    (hf _ ((MotCompact.finiteBelow _).mpr a.property) _ d hd)

/-- First take a colimit in the compact subcategory. Its image in the ambient
category is initial among cocones, so preservation for this image transfers
to every colimit cocone on the same diagram. -/
lemma finiteCompactDiagram (hc : Presentable.{u+1,u} C) (closed : FiniteClosed C)
    [D.Quasicategory] (F : C ⟶ D) (hf : FinitePreserving ((compacts C).ι ≫ F))
    (s : Filtered.Below Cardinal.aleph0.{u} K) (f : K ⟶ (compacts C : SSet))
    (c : Vertex (cocones (f ≫ (compacts C).ι))) (col : IsColimit _ c) :
    IsColimit ((f ≫ (compacts C).ι) ≫ F) ((mapCocone _ F).app _ c) := by
  have : C.Quasicategory := hc.1.choose_spec.1
  let i := (compacts C).ι
  obtain ⟨⟨d,hd⟩,inc⟩ := finiteColimit hc.2 closed K s f
  have : (cocones (f ≫ i)).Quasicategory := pathsQuasi _ _
  have : (cocones ((f ≫ i) ≫ F)).Quasicategory := pathsQuasi _ _
  refine MotCompact.Reflect.allInitial (mapCocone (f ≫ i) F) _ c (inc d hd) col ?_
  apply (imageCocone_iff _ _ _).mp
  obtain ⟨z,⟨a,b⟩,hz⟩ := hf K s f d hd
  refine ⟨z,⟨a,?_⟩,hz⟩
  rw [Functor.map_comp,Functor.map_comp] at b
  exact b

/-- A small diagram of compact objects can have a noncompact colimit.
Only the finite pieces require colimits inside the compact subcategory. -/
theorem compactDiagram (hc : Presentable.{u+1,u} C) (closed : FiniteClosed C)
    [D.Quasicategory] (F : C ⟶ D) (h : CompactGeneration.PreservesFiltered F)
    (hf : FinitePreserving ((compacts C).ι ≫ F))
    (s : Small.{u} K.N) (f : K ⟶ (compacts C : SSet))
    (c : Vertex (cocones (f ≫ (compacts C).ι))) (col : IsColimit _ c) :
    ∃ d, Diagram.imageCocone F _ c d ∧ IsColimit _ d := by
  apply preserveFromPieces hc F h s _ c col
  intro a d hd
  exact finiteCompactDiagram hc closed F hf ((MotCompact.finiteBelow _).mpr a.property)
    (a.val.ι ≫ f) d hd

variable {k : Type u} [Field k] {M : Model k} {p : Construction M}

/-- The finite approximation implication is applied only after verifying
its premise for every small compact-valued diagram. -/
theorem preservationCriterion (approximation : Mot.ExtensionFiniteApproximation.Expected.preservation.{u})
    (h : Result p) (hd : Presentable.{u+1,u} D) (F : category p ⟶ D) :
    Relations.Preserves.{u+1,u} F ↔ CompactGeneration.PreservesFiltered F ∧
      FinitePreserving ((compacts (category p)).ι ≫ F) := by
  have : D.Quasicategory := hd.1.choose_spec.1
  constructor
  · intro hf
    exact ⟨fun J s _ => hf J s, restrictFinite p.presentable h.finite F hf⟩
  · rintro ⟨filtered,finite⟩
    apply allOfFiniteFiltered p.presentable F filtered
    exact approximation k M p h D hd F filtered
      (fun _ s => compactDiagram p.presentable h.finite F filtered finite s)

/-- Restriction from pointed motivic spaces to the compact objects, with
the same model and pointed construction in both universal properties. -/
theorem extension_conditional
    (compactness : Mot.CompactSmash.Expected.compacts.{u})
    (inclusion : Mot.CompactInclusion.Expected.inclusion.{u})
    (approximation : Mot.ExtensionFiniteApproximation.Expected.preservation.{u})
    (restriction : Mot.StrongRestriction.Expected.restriction.{u}) :
    Mot.Extension.Expected.extension.{u} := by
  intro k inst
  obtain ⟨M,p,h⟩ := compactness k
  have criterion := fun D (hd : Presentable.{u+1,u} D) => preservationCriterion approximation h hd
  refine ⟨M,p,h,?_,?_⟩
  · intro D hd
    exact ordinaryOfPreservation h hd (fun F ht hf => (criterion D hd F).mpr ⟨ht,hf⟩)
  · intro F e tensor
    obtain ⟨B,i,a,b,realizes⟩ := inclusion k M p h F e tensor.1 tensor.2
    refine ⟨B,i,a,b,realizes.1,realizes.2.1,realizes.2.2,?_⟩
    exact restriction k M p h (fun _ hd => filteredRestriction h hd) criterion
      F e tensor B i a b realizes

end GeoVolumeTwo.MotExtension

universe v8_closure_03e2c0e0df531755_u0
theorem _root_.«GeoVolumeTwo».«MotExtension».«extension» : _root_.«GeoVolumeTwo».«Mot».«Extension».«Expected».«extension».{v8_closure_03e2c0e0df531755_u0} :=
  @_root_.«GeoVolumeTwo».«MotExtension».«extension_conditional».{v8_closure_03e2c0e0df531755_u0} (@_root_.«GeoVolumeTwo».«MotCompactSmash».«compacts».{v8_closure_03e2c0e0df531755_u0}) (@_root_.«GeoVolumeTwo».«MotExtensionCompactInclusion».«inclusion».{v8_closure_03e2c0e0df531755_u0}) (@_root_.«GeoVolumeTwo».«MotExtensionFiniteApproximation».«preservation».{v8_closure_03e2c0e0df531755_u0}) (@_root_.«GeoVolumeTwo».«MotExtensionStrongRestriction».«restriction».{v8_closure_03e2c0e0df531755_u0})
