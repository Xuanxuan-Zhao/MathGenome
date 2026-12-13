import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MOT03
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotCoherentDetection
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCoherentGenerators
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCompact
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingPointwise
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSite
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperProjectiveSpace
import Mathlib.AlgebraicTopology.SimplicialSet.Finite
import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal

import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCoherentDetection
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotPointed
/-!
# Nisnevich localization and the pointed projective line

For each marked point, restrict a presheaf to its neighborhood diagram
and take the colimit in spaces. Both operations preserve small colimits.
The calculation on the generators thus lets the germ functor factor through
the first reflection. In particular it inverts the unit. By naturality,
the converse test for an arbitrary arrow reduces to detection between
local objects (`germCriterion`, `Stalk.nisnevichOfDetection`).

The two affine charts give an elementary square (`Charts.existsCover`).
After localization, the section at infinity is an equivalence onto the
second chart. Replacing that chart by the point in the span gives the
cofiber. The comparison of cocones tracks the leg from the point, so
`pointedQuotient` gives an equivalence in the category under the point.
-/

open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MOT03
open Mot MotSite MotGerms Mot.Motivic Mot.Relations SSet SSet.HomotopyCategory
open MotMappingCore MotMappingCore.Pointwise Mot.MappingCore

variable {A C D : SSet.{u+1}}

lemma single (F : C ⟶ D) (a : Arrow C) :
    Inverts {a} F ↔ Good (F.app _ a) :=
  ⟨fun h => h a rfl, fun h _ e => (Set.mem_singleton_iff.mp e).symm ▸ h⟩

lemma verticalEdge (η : A ⟶ Mapping Δ[1] C) (x : Vertex A) :
    component η x = (uncurry η).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), A.σ 0 x) := by
  unfold component
  rw [← SSet.const_comp, uncurry_natural_left]
  change (uncurry η).app _ (_, A.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) = _
  rw [show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 from Subsingleton.elim _ _]
  rfl


lemma across {B : SSet.{u+1}} (F : B ⊗ A ⟶ C)
    {s t : Vertex B} (i : Edge s t) {x y : Vertex A} (e : Edge x y)
    (l : Good (F.app _ (i.edge,A.σ 0 x))) (r : Good (F.app _ (i.edge,A.σ 0 y))) :
    Good (F.app _ (B.σ 0 s,e.edge)) ↔ Good (F.app _ (B.σ 0 t,e.edge)) := by
  let pair {a b : Vertex B} {c d : Vertex A} (p : Edge a b) (q : Edge c d) :=
    Edge.ofTruncated (X := B ⊗ A) (x₀ := (a,c)) (x₁ := (b,d))
      (p.toTruncated.tensor q.toTruncated)
  have h : homMk (pair i (.id x)) ≫ homMk (pair (.id t) e) =
      homMk (pair (.id s) e) ≫ homMk (pair i (.id y)) :=
    Truncated.HomotopyCategory.BinaryProduct.square i.toTruncated e.toTruncated
  have w := congrArg (mapHomotopyCategory F).map h
  rw [Functor.map_comp,Functor.map_comp] at w
  change homMk ((pair i (.id x)).map F) ≫ homMk ((pair (.id t) e).map F) =
    homMk ((pair (.id s) e).map F) ≫ homMk ((pair i (.id y)).map F) at w
  have hx := (good_iff ((pair i (.id x)).map F)).mp l
  have hy := (good_iff ((pair i (.id y)).map F)).mp r
  change Good ((pair (.id s) e).map F).edge ↔ Good ((pair (.id t) e).map F).edge
  rw [good_iff,good_iff]
  constructor
  · intro a
    exact IsIso.of_isIso_fac_left w
  · intro a
    exact IsIso.of_isIso_fac_right w.symm

lemma natural (η : A ⟶ Mapping Δ[1] C) (G : C ⟶ D) (a : Arrow A)
    (h : ∀ x, Inverts {component η x} G) :
    Inverts {a} ((η ≫ evalAt _ 1 0) ≫ G) ↔ Inverts {a} ((η ≫ evalAt _ 1 1) ≫ G) := by
  rw [single,single,← end_uncurry,← end_uncurry]
  simp only [single,verticalEdge] at h
  let i := Edge.mk' (X := Δ[1]) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  have w := across (uncurry η ≫ G) i (Edge.mk' a) (h _) (h _)
  let c (j : Fin 2) : Δ[1] _⦋1⦌ :=
    (SSet.const (X := A) (stdSimplex.const 1 j _)).app _ a
  change Good ((uncurry η ≫ G).app _ (c 0,a)) ↔ Good ((uncurry η ≫ G).app _ (c 1,a))
  have hc (j : Fin 2) : c j = (Δ[1] : SSet.{u+1}).σ 0
      ((Δ[1] : SSet.{u+1}).δ j.rev i.edge) := by
    change (Δ[1] : SSet.{u+1}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (stdSimplex.const 1 j _) = _
    apply stdSimplex.objEquiv.injective
    fin_cases j <;> decide
  rw [hc,hc]
  exact w

lemma goodBySplitting (R : D ⟶ C) (a : Arrow D) (ha : Good (R.app _ a))
    (split : ∀ v : Arrow D, Good (R.app _ v) →
      ∃ e : Edge (D.δ 0 v) (D.δ 1 v), homMk (Edge.mk' v) ≫ homMk e = 𝟙 _) :
    Good a := by
  obtain ⟨e,w⟩ := split a ha
  have he : Good (R.app _ e.edge) := by
    have hi := (good_iff ((Edge.mk' a).map R)).mp ha
    have r := congrArg (mapHomotopyCategory R).map w
    rw [Functor.map_comp,CategoryTheory.Functor.map_id,mapHomotopyCategory_map_homMk,
      mapHomotopyCategory_map_homMk] at r
    exact (good_iff (e.map R)).mpr (by
      exact @IsIso.of_isIso_fac_left _ _ _ _ _ _ _ _ hi ⟨𝟙 _,Category.id_comp _,Category.id_comp _⟩ r)
  have split' {x y : Vertex D} (v : Edge x y) (hv : Good (R.app _ v.edge)) :
      ∃ f : Edge y x, homMk v ≫ homMk f = 𝟙 _ := by
    obtain ⟨z,rfl,rfl⟩ := v
    exact split z hv
  obtain ⟨f,k⟩ := split' e he
  have eq : homMk (Edge.mk' a) = homMk f := by
    rw [← Category.comp_id (homMk (Edge.mk' a)),← k,← Category.assoc,w,Category.id_comp]
  exact ⟨homMk e,w,by rw [eq,k]⟩

section Full
variable {S : Set (Arrow C)} {R : D ⟶ C}

lemma injective (h : LocalImage S R) (n : ℕ) : Function.Injective (R.app (Opposite.op ⦋n⦌)) := by
  intro a b hab
  let f := SSet.yonedaEquiv.symm a
  have hf : f ≫ R = SSet.yonedaEquiv.symm b ≫ R := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_comp,yonedaEquiv_comp,Equiv.apply_symm_apply,Equiv.apply_symm_apply,hab]
  apply SSet.yonedaEquiv.symm.injective
  exact (h.2 _ (f ≫ R) (fun x => h.1 (f.app _ x))).unique rfl hf.symm

lemma liftSplit (h : LocalImage S R) (a b : Arrow D) (t : C _⦋2⦌)
    (l : C.δ 2 t = R.app _ a) (d : C.δ 1 t = R.app _ b) :
    ∃ u : D _⦋2⦌, D.δ 2 u = a ∧ D.δ 1 u = b := by
  let f := SSet.yonedaEquiv.symm t
  have mem (i : Fin 3) (v : Arrow D) (hv : C.δ i t = R.app _ v)
      (x : Vertex Δ[1]) : Local S (f.app _ ((stdSimplex.δ i).app _ x)) := by
    have eq : stdSimplex.δ i ≫ f = SSet.yonedaEquiv.symm v ≫ R := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp,yonedaEquiv_comp,Equiv.apply_symm_apply]
      rw [Equiv.apply_symm_apply,hv]
    change Local S ((stdSimplex.δ i ≫ f).app _ x)
    rw [eq]
    exact h.1 _
  have all : ∀ x : Vertex Δ[2], Local S (f.app _ x) := by
    intro x
    obtain ⟨i,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    fin_cases i
    · exact mem 2 a l (stdSimplex.obj₀Equiv.symm 0)
    · exact mem 2 a l (stdSimplex.obj₀Equiv.symm 1)
    · exact mem 1 b d (stdSimplex.obj₀Equiv.symm 1)
  obtain ⟨g,hg,_⟩ := h.2 _ f all
  have ht : R.app _ (SSet.yonedaEquiv g) = t := by
    rw [← SSet.yonedaEquiv_comp,hg]
    exact Equiv.apply_symm_apply _ _
  refine ⟨SSet.yonedaEquiv g,injective h 1 ?_,injective h 1 ?_⟩
  · rw [δ_naturality_apply,ht,l]
  · rw [δ_naturality_apply,ht,d]

lemma reflectsGood [C.Quasicategory] (h : LocalImage S R) (a : Arrow D)
    (ha : Good (R.app _ a)) : Good a := by
  have split (v : Arrow D) (hv : Good (R.app _ v)) :
      ∃ e : Edge (D.δ 0 v) (D.δ 1 v), homMk (Edge.mk' v) ≫ homMk e = 𝟙 _ := by
    obtain ⟨t,l,d⟩ := outerTwo (g := R.app _ (D.σ 0 (D.δ 1 v))) hv
      (by rw [← δ_naturality_apply,← δ_naturality_apply]; exact congrArg (R.app _ ·) (δ_comp_σ_succ_apply 0 _))
    obtain ⟨u,s,w⟩ := liftSplit h _ _ t l d
    exact splitTriangle (Edge.mk' v) u s w
  exact goodBySplitting R a ha split
end Full

variable {k : Type u} [Field k]

/-- Detection is only needed on local objects. Naturality and conservativity
of the full inclusion then identify the entire inverted class. -/
lemma germCriterion (M : Model k) (G : ∀ X : Site k, (obj X).left → (P k ⟶ Spaces.{u}))
    (hg : ∀ X x, IsGerm (X := X) x (G X x))
    (hu : ∀ η : P k ⟶ Mapping Δ[1] (P k),
      η ≫ evalAt _ 1 0 = 𝟙 _ → η ≫ evalAt _ 1 1 = M.nis.L ≫ M.nis.R →
      (∀ z y, Local (maps M.empty ∪ maps M.squares) y → Orthogonal (component η z) y) →
      ∀ z X x, Inverts {component η z} (G X x))
    (hd : ∀ a : Arrow (P k), Local (maps M.empty ∪ maps M.squares) ((P k).δ 1 a) →
      Local (maps M.empty ∪ maps M.squares) ((P k).δ 0 a) →
      (∀ X x, Inverts {a} (G X x)) → Good a) : Nisnevich M := by
  obtain ⟨η,l,r,h⟩ := M.nis.unit
  have u := hu η l r h
  refine ⟨G,hg,?_,η,l,r,fun z => ⟨h z,u z⟩⟩
  intro a
  have eq (X : Site k) (x : (obj X).left) :
      Inverts {a} (G X x) ↔ Inverts {(M.nis.L ≫ M.nis.R).app _ a} (G X x) := by
    have w := natural η (G X x) a (fun z => u z X x)
    rw [l,r,Category.id_comp,single,single] at w
    rw [single,single]
    exact w
  rw [single]
  constructor
  · intro ha X x
    exact (eq X x).mpr ((single _ _).mpr (good_map _ (good_map M.nis.R ha)))
  · intro ha
    obtain ⟨_,hc⟩ := M.ambient.1.1
    have := hc.1
    apply reflectsGood M.nis.full
    apply hd
    · rw [← δ_naturality_apply]
      exact M.nis.full.1 _
    · rw [← δ_naturality_apply]
      exact M.nis.full.1 _
    · exact fun X x => (eq X x).mp (ha X x)

lemma namedRow (F : A ⟶ C) (a : Arrow A) :
    (uncurry (𝟙 (Mapping A C))).app _ (a,(Mapping A C).σ 0 (Named F)) = F.app _ a := by
  have e := uncurry_natural_left (SSet.const (X := 𝟙_ SSet) (Named F)) (𝟙 (Mapping A C))
  rw [Category.comp_id,constName,uncurry_natural_left,name,uncurry_curry] at e
  have z := congrArg (fun g : A ⊗ 𝟙_ SSet ⟶ C => g.app (Opposite.op ⦋1⦌) (a,PUnit.unit)) e
  change _ = (uncurry (𝟙 (Mapping A C))).app _
    (a,(Mapping A C).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (Named F)) at z
  rw [show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 from Subsingleton.elim _ _] at z
  exact z.symm

lemma equivalentInverts [C.Quasicategory] {F G : A ⟶ C} (w : NaturallyEquivalent F G)
    (a : Arrow A) : Inverts {a} F ↔ Inverts {a} G := by
  obtain ⟨i⟩ := w
  obtain ⟨e,he⟩ := representative i.hom
  have ge : Good e.edge := (good_iff e).mpr (by rw [he]; exact ⟨i.inv,i.hom_inv_id,i.inv_hom_id⟩)
  let φ : Mapping A C ⊗ A ⟶ C := (β_ _ _).hom ≫ uncurry (𝟙 (Mapping A C))
  have leg (x : Vertex A) : Good (φ.app _ (e.edge,A.σ 0 x)) := by
    have h := good_map (evaluate C x) ge
    change Good ((uncurry (𝟙 (Mapping A C))).app _
      (A.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x,e.edge)) at h
    rw [show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 from Subsingleton.elim _ _] at h
    exact h
  rw [single,single,← namedRow F a,← namedRow G a]
  exact across φ e (Edge.mk' a) (leg _) (leg _)

lemma invertsOfUniversal [A.Quasicategory] {S : Set (Arrow C)}
    {L : C ⟶ D} (h : Universal.{u+1,u} S L) (F : C ⟶ A)
    (p : Preserves.{u+1,u} F) (s : Inverts S F) (a : Arrow C)
    (ha : Inverts {a} L) : Inverts {a} F := by
  obtain ⟨G,_,e⟩ := (h A).2.1 F p s
  exact (equivalentInverts e a).mp ((single _ _).mpr (good_map G ((single _ _).mp ha)))

lemma lineProjection (M : Model k) (a : Arrow (B k)) (h : Line a) :
    Good ((represented M).app _ a) :=
  M.line.inverts _ ⟨a,h,rfl⟩

/-- Any section of the second chart's projection, in particular infinity,
is inverse to the projection after localization. -/
lemma lineSection (M : Model k) {T V : Site k} (p : V ⟶ T) (i : T ⟶ V)
    (h : Line (nerve.edgeMk p).edge) (s : i ≫ p = 𝟙 T) :
    IsIso (homMk ((nerve.edgeMk i).map (represented M))) := by
  obtain ⟨c⟩ := (nerve.nonempty_compStruct_iff _ _ _).mpr s
  have w := homMk_comp_homMk (c.map (represented M))
  erw [nerve.edgeMk_id,Edge.map_id,homMk_id] at w
  have hp := (good_iff ((nerve.edgeMk p).map (represented M))).mp
    (lineProjection M _ h)
  exact @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _ hp ⟨𝟙 _,Category.id_comp _,Category.id_comp _⟩ w

/-- Push the chosen presheaf colimit through both reflections. Its apex
maps by the localized comparison equivalence to the represented scheme. -/
lemma squarePushout (M : Model k) (f : Span ⟶ B k) (d : Vertex (cocones f))
    (h : Square d) :
    ∃ c : Vertex (cocones (((f ≫ M.j) ≫ M.nis.L) ≫ M.line.L)),
      IsColimit _ c ∧ Nonempty (mk (apex _ c) ≅ mk (image M (nerveEquiv (apex f d)))) := by
  have hs : Small.{u} (Span.{u}).N := by infer_instance
  let b := M.squares f d h
  obtain ⟨c,hc,h₁⟩ := M.nis.preserves _ hs _ b.source b.colimit
  obtain ⟨z,hz,h₂⟩ := M.line.preserves _ hs _ c h₁
  refine ⟨z,h₂,?_⟩
  have w : Good (M.nis.L.app _ b.map) :=
    M.nis.inverts b.map (Or.inr ⟨f,d,h,rfl⟩)
  let e := (b.factor.map (first _ _)).map (localization M)
  have hi : IsIso (homMk e) := (good_iff e).mp (good_map M.line.L w)
  have a : apex _ z = (localization M).app _ b.source.val.1 :=
    hz.1.trans (congrArg (M.line.L.app _ ·) hc.1)
  have t : image M (nerveEquiv (apex f d)) = (localization M).app _ b.target.val.1 := by
    unfold image
    erw [Equiv.symm_apply_apply,b.image.1]
    rfl
  rw [a,t]
  exact ⟨@asIso _ _ _ _ (homMk e) hi⟩

lemma modelAndTests (hp : Mot.Pointed.Expected.construction.{u}) (K : Type u) [Field K] :
    ∃ M : Model K, Nonempty (Mot.Pointed.Construction M) ∧ Presentable.{u+1,u} (H M) ∧
      ∀ Z : Vertex (H M),
        (∀ f d h, Descent (M.empty f d h) ((inclusion M).app _ Z)) ∧
        (∀ f d h, Descent (M.squares f d h) ((inclusion M).app _ Z)) ∧
        Invariant (M.j ≫ M.nis.L) (M.line.R.app _ Z) := by
  obtain ⟨M,h⟩ := hp K
  refine ⟨M,h,M.line.generated.1,fun Z => ?_⟩
  obtain ⟨a,b⟩ := (M.descent _).mp (M.nis.full.1 (M.line.R.app _ Z))
  exact ⟨a,b,(M.invariant _).mp (M.line.full.1 Z)⟩


open MotMappingPointwise hiding Span Universal
lemma namedEnds {x y : Vertex C} (e : Edge x y) :
    let a := name (SSet.yonedaEquiv.symm e.edge)
    readSimplex a = e.edge ∧ a ≫ evalAt C 1 0 = SSet.const x ∧
      a ≫ evalAt C 1 1 = SSet.const y := by
  let a := name (SSet.yonedaEquiv.symm e.edge)
  have w : readSimplex a = e.edge := by
    unfold a readSimplex name
    rw [uncurry_curry,Iso.inv_hom_id_assoc,Equiv.apply_symm_apply]
  have eq (i : Fin 2) : a ≫ evalAt C 1 i = SSet.const (C.δ i.rev e.edge) := by
    let z : Vertex C := (a ≫ evalAt C 1 i).app _ PUnit.unit
    have l : a ≫ evalAt C 1 i = SSet.const z := by
      unfold z
      rw [← const_comp,show SSet.const (X := pt) (Y := pt) PUnit.unit = 𝟙 _ from
        SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp]
    have v := readEnd a z i l
    rw [w] at v
    exact l.trans (congrArg (SSet.const (X := pt)) v.symm)
  exact ⟨w,(eq 0).trans (congrArg (SSet.const (X := pt)) e.src_eq),
    (eq 1).trans (congrArg (SSet.const (X := pt)) e.tgt_eq)⟩

lemma colimitOfComparison [C.Quasicategory] {J : SSet.{u+1}} {f : J ⟶ C}
    {c d : Vertex (cocones f)} (e : Edge c d)
    (he : Good e.edge.val.1) (hc : IsColimit f c) : IsColimit f d := by
  have : (cocones f).Quasicategory := pathsQuasi _ _
  obtain ⟨w,s,t⟩ := namedEnds e
  exact moveInitial _ s t (w.symm ▸ pathsGood e.edge he) hc

/-- The actual image of the elementary square, with all four prescribed
arrows and its coherence, is a pushout in the motivic category. -/
lemma squareColimit (M : Model k) (f : Span ⟶ B k) (d : Vertex (cocones f))
    (h : Square d) :
    IsColimit (f ≫ represented M) ((mapCocone f (represented M)).app _ d) := by
  have hs : Small.{u} (Span.{u}).N := by infer_instance
  let b := M.squares f d h
  let F := mapCocone (f ≫ M.j) M.nis.L
  have hp : M.nis.D.Quasicategory := M.nis.generated.1.1.choose_spec.1
  have hc : IsColimit _ (F.app _ b.source) :=
    (imageCocone_iff _ _ _).mp (M.nis.preserves _ hs _ b.source b.colimit)
  have ht := colimitOfComparison (b.factor.map F)
    (M.nis.inverts b.map (Or.inr ⟨f,d,h,rfl⟩)) hc
  have hz := (imageCocone_iff _ _ _).mp (M.line.preserves _ hs _ _ ht)
  have e : b.target = (mapCocone f M.j).app _ d :=
    Subtype.ext (Prod.ext b.image.1 b.image.2)
  rw [e] at hz
  change IsColimit (f ≫ represented M) _ at hz
  refine Eq.mpr (congrArg (IsColimit (f ≫ represented M)) ?_) hz
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · change ((ihom Δ[1]).map ((ihom Span).map (M.j ≫ M.nis.L ≫ M.line.L))).app _ d.val.2 = _
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
        CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    rfl

lemma pointedVertex {x y : Vertex C} (e : Edge x y) :
    ∃ p : Vertex (Mot.Pointed.Under x), p.val.1 = y ∧
      component (Mot.Pointed.sectionMap x) p = e.edge := by
  obtain ⟨w,s,t⟩ := namedEnds e
  let a := name (SSet.yonedaEquiv.symm e.edge)
  let b : pt ⟶ Mot.Pointed.Under x :=
    MappingUniversal.pack (SSet.const y) a (by rw [comp_const]; exact s)
      (by rw [Category.comp_id]; exact t)
  refine ⟨b.app _ PUnit.unit,?_,?_⟩
  · exact MappingUniversal.constVertex (A := 𝟙_ SSet) y PUnit.unit
  · change readSimplex (SSet.const (X := pt) (a.app _ PUnit.unit)) = _
    rw [← const_comp,show SSet.const (X := pt) (Y := pt) PUnit.unit = 𝟙 _ from
        SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp]
    exact w

lemma cofiberOfPushout (M : Model k) (D : Coordinates k)
    (ht : Mot.Pointed.Terminal (image M D.T))
    (f : Span ⟶ H M) (c : Vertex (cocones f))
    (a : SSet.yonedaEquiv (branch 2 (by decide) ≫ f) =
      (represented M).app _ (nerve.edgeMk D.puncture).edge)
    (b : (H M).δ 0 (SSet.yonedaEquiv (branch 1 (by decide) ≫ f)) = image M D.T)
    (hc : IsColimit f c) (hx : apex f c = image M D.X)
    (hi : component (legs f c) ((branch 1 (by decide)).app _ (stdSimplex.obj₀Equiv.symm 1)) =
      (represented M).app _ (nerve.edgeMk D.infinity).edge) :
    Cofiber M D := by
  obtain ⟨p,hp,hs⟩ := pointedVertex ((nerve.edgeMk D.infinity).map (represented M))
  exact ⟨ht,p,p,f,c,hp,hs,a,b,hc,hp.trans hx.symm,hs.trans hi.symm,⟨Iso.refl _⟩⟩


lemma namedSurjective (v : Vertex (Mapping A C)) : ∃ F : A ⟶ C, v = Named F := by
  let a := SSet.const (X := 𝟙_ SSet) v
  let F := (ρ_ A).inv ≫ uncurry a
  have h : name F = a := by
    unfold name F
    rw [Iso.hom_inv_id_assoc,curry_uncurry]
  refine ⟨F,?_⟩
  unfold Named
  rw [h]
  exact (MappingUniversal.constVertex (A := 𝟙_ SSet) v PUnit.unit).symm

lemma smallOppositeNerve (I : Type (u+1)) [Category.{u} I] [Small.{u} I] :
    Small.{u} (nerve I).op.N := by
  let J := (nerve I).op
  have : ∀ n : ℕ, Small.{u} (J _⦋n⦌) := by
    intro n
    have : Small.{u} ((nerve I) _⦋n⦌) := by
      change Small.{u} (Fin (n+1) ⥤ I)
      infer_instance
    exact small_of_injective (opObjEquiv (X := nerve I) (n := Opposite.op ⦋n⦌)).injective
  have : ∀ n : ℕ, Small.{u} (J.nonDegenerate n) := fun n => inferInstance
  apply small_of_surjective (f := fun z : Σ n, J.nonDegenerate n => N.mk z.2.val z.2.property)
  intro x
  exact ⟨⟨x.dim,x.simplex,x.nonDegenerate⟩,rfl⟩

lemma germExists {X : Site k} (x : (obj X).left) :
    ∃ G : P k ⟶ Spaces.{u}, IsGerm (X := X) x G := by
  have hs := MotCoherentGenerators.indexSmall (X := X) x
  have : Spaces.{u}.Quasicategory := MotMappingCore.spaces.1
  obtain ⟨l,r⟩ := MotMappingExistence.completeSpaces.{u}
  obtain ⟨c,_,hc⟩ := (Family.joint (evaluations (X := X) x) (l _ hs) (r _ hs)).2
  obtain ⟨G,hG⟩ := namedSurjective (apex _ c)
  exact ⟨G,c,hG,fun z => ⟨_,⟨rfl,rfl⟩,hc z⟩⟩

/-- The first chart omits precisely infinity. An open second chart
containing that section therefore satisfies the complement test. -/
lemma chartElementary (D : Coordinates k) {V : Site k} (p : V ⟶ D.X)
    (hp : IsOpenImmersion (MotSite.arrow p)) (i : D.T ⟶ V) (hi : i ≫ p = D.infinity) :
    Elementary (MotSite.arrow D.chart) (MotSite.arrow p) := by
  refine ⟨D.openChart,inferInstance,?_⟩
  intro T _ t h
  have ht : Set.range t ⊆ Set.range (MotSite.arrow p) := by
    rintro _ ⟨x,rfl⟩
    have hx := h x
    rw [D.chartRange,Set.notMem_compl_iff,← hi,MotGerms.compArrow] at hx
    obtain ⟨y,rfl'⟩ := hx
    exact ⟨MotSite.arrow i y,rfl'⟩
  let a := IsOpenImmersion.lift (MotSite.arrow p) t ht
  let b : T ⟶ Limits.pullback (MotSite.arrow p) t := Limits.pullback.lift a (𝟙 T) (by
    rw [Category.id_comp]; exact IsOpenImmersion.lift_fac _ _ ht)
  have e : b ≫ Limits.pullback.snd (MotSite.arrow p) t = 𝟙 T :=
    Limits.pullback.lift_snd _ _ _
  exact ⟨b,by rw [← cancel_mono (Limits.pullback.snd (MotSite.arrow p) t),
    Category.assoc,e,Category.comp_id,Category.id_comp],e⟩

lemma chartPushout (M : Model k) (D : Coordinates k) {V : Site k}
    (p : V ⟶ D.X) (hp : IsOpenImmersion (MotSite.arrow p))
    (i : D.T ⟶ V) (hi : i ≫ p = D.infinity) (b : D.W ⟶ V)
    (pb : IsPullback (MotSite.arrow D.puncture) (MotSite.arrow b)
      (MotSite.arrow D.chart) (MotSite.arrow p))
    (f : Span ⟶ B k) (d : Vertex (cocones f))
    (top : apex f d = nerveEquiv.symm D.X)
    (l : SSet.yonedaEquiv (branch 2 (by decide) ≫ f) = (nerve.edgeMk D.puncture).edge)
    (r : SSet.yonedaEquiv (branch 1 (by decide) ≫ f) = (nerve.edgeMk b).edge)
    (j : component (legs f d) ((branch 2 (by decide)).app _ (stdSimplex.obj₀Equiv.symm 1)) =
      (nerve.edgeMk D.chart).edge)
    (v : component (legs f d) ((branch 1 (by decide)).app _ (stdSimplex.obj₀Equiv.symm 1)) =
      (nerve.edgeMk p).edge) :
    IsColimit (f ≫ represented M) ((mapCocone f (represented M)).app _ d) :=
  squareColimit M f d ⟨D.W,D.U,V,D.X,D.puncture,b,D.chart,p,
    chartElementary D p hp i hi,pb,top,l,r,j,v⟩
end GeoVolumeTwo.MOT03

open scoped AlgebraicGeometry
namespace GeoVolumeTwo.MOT03
open MotSite Mot.Motivic
open Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts CoordinateIndices)
open SchemeFoundations.RelativeProjectiveSpace (standardCharts standardCharts_overlapOpen)
set_option backward.isDefEq.respectTransparency false
variable {k : Type u} [Field k]

namespace Charts
abbrev affine (S : Scheme.{u}) := 𝔸(PUnit.{u+1}; S)
abbrev π (S : Scheme.{u}) := affine S ↘ S
abbrev zero (S : Scheme.{u}) := AffineSpace.homOfVector (𝟙 S) (fun _ : PUnit.{u+1} => 0)
abbrev coord (S : Scheme.{u}) := AffineSpace.coord S PUnit.unit

lemma zeroLocus (S : Scheme.{u}) (x : affine S) :
    x ∈ (affine S).basicOpen (coord S) ↔ x ∉ Set.range (zero S) := by
  constructor
  · rintro h ⟨z,rfl⟩
    change z ∈ zero S ⁻¹ᵁ (affine S).basicOpen (coord S) at h
    rw [Scheme.preimage_basicOpen_top,zero,coord,AffineSpace.homOfVector_appTop_coord,
      Scheme.basicOpen_zero] at h
    exact h
  · contrapose!
    intro h
    let t := (affine S).fromSpecResidueField x
    have hz : t.appTop (coord S) = 0 := by
      rw [← basicOpen_eq_bot_iff,← Scheme.preimage_basicOpen_top]
      apply bot_unique
      intro z hz
      change t z ∈ (affine S).basicOpen (coord S) at hz
      rw [show t z = x from Scheme.fromSpecResidueField_apply _ _] at hz
      exact (h hz).elim
    have he : t = (t ≫ π S) ≫ zero S := by
      apply AffineSpace.hom_ext
      · simp [zero,π,affine]
      · intro i
        cases i
        rw [Scheme.Hom.comp_appTop,CommRingCat.comp_apply,zero,
          AffineSpace.homOfVector_appTop_coord,map_zero]
        exact hz
    let z := IsLocalRing.closedPoint ((affine S).residueField x)
    exact ⟨(t ≫ π S) z, (Scheme.Hom.comp_apply _ _ _).symm.trans
      ((congrArg (fun f : Spec ((affine S).residueField x) ⟶ affine S => f z) he.symm).trans
        (Scheme.fromSpecResidueField_apply _ _))⟩


variable {S : Scheme.{u}} (C : StandardCharts S 1)

lemma chartIso (i j : Fin 2) (h : j ≠ i) :
    ∃ e : (C.opens i).toScheme ≅ affine S,
      e.hom ≫ π S = (C.opens i).ι ≫ (projectiveSpace S 1).hom ∧
      ∀ x, (C.opens i).ι x ∈ C.opens j ↔ e.hom x ∉ Set.range (zero S) := by
  let I := ULift.{u} (CoordinateIndices i)
  let a : I := ⟨⟨j,h⟩⟩
  have uniq (b : I) : a = b := by
    obtain ⟨⟨l,g⟩⟩ := b
    have : j = l := by omega
    subst l
    rfl
  let r : 𝔸(I; S) ≅ affine S :=
    { hom := AffineSpace.reindex (fun _ => a) S
      inv := AffineSpace.reindex (fun _ => PUnit.unit) S
      hom_inv_id := by
        apply AffineSpace.hom_ext
        · simp [affine]
        · intro b
          simp only [Scheme.Hom.comp_appTop,CommRingCat.comp_apply,
            AffineSpace.reindex_appTop_coord,Scheme.Hom.id_appTop,CommRingCat.id_apply]
          rw [uniq b]
      inv_hom_id := by
        apply AffineSpace.hom_ext
        · simp [affine]
        · intro b
          cases b
          simp [affine] }
  obtain ⟨e,he,hc⟩ := C.affineCoordinates i
  let q := C.affineIso i ≪≫ e ≪≫ r
  have hq : (C.opens i).topIso.inv (C.coord i j) = q.hom.appTop (coord S) := by
    change _ = ((C.affineIso i).hom ≫ e.hom ≫ AffineSpace.reindex (fun _ : PUnit => a) S).appTop _
    rw [← Category.assoc,Scheme.Hom.comp_appTop,CommRingCat.comp_apply,coord,
      AffineSpace.reindex_appTop_coord,← hc ⟨j,h⟩,← CommRingCat.comp_apply,
      Iso.hom_inv_id,CommRingCat.id_apply]
  refine ⟨q,?_,?_⟩
  · change ((C.affineIso i).hom ≫ e.hom ≫ AffineSpace.reindex (fun _ : PUnit => a) S) ≫ _ = _
    rw [Category.assoc,Category.assoc,AffineSpace.reindex_over,he,C.over]
  · intro x
    rw [← zeroLocus]
    change _ ↔ x ∈ q.hom ⁻¹ᵁ (affine S).basicOpen (coord S)
    rw [Scheme.preimage_basicOpen_top,← hq,← Scheme.Hom.preimage_image_eq (C.opens i).ι ((C.opens i).toScheme.basicOpen ((C.opens i).topIso.inv (C.coord i j))),
      Scheme.Opens.ι_image_basicOpen_topIso_inv,standardCharts_overlapOpen]
    exact ⟨fun h => ⟨x.property,h⟩,fun h => h.2⟩

abbrev line (k : Type u) [Field k] := projectiveSpace (base k) 1
abbrev plane (k : Type u) [Field k] : SchemeOverRing k := Over.mk (π (base k))
abbrev pt (k : Type u) [Field k] : SchemeOverRing k := Over.mk (𝟙 (base k))

lemma smLine (C : StandardCharts (base k) 1) : smProperty k (line k) := by
  have hs : Smooth (line k).hom := by
    apply IsZariskiLocalAtSource.of_iSup_eq_top (P := @Smooth) C.opens C.cover
    intro i
    obtain ⟨e,he,_⟩ := chartIso C i i.rev (by fin_cases i <;> decide)
    rw [← he]
    infer_instance
  have hp : IsProper (line k).hom :=
    SchemeFoundations.ProperProjectiveSpace.isProper (base k) 1
  exact ⟨hs,inferInstance,inferInstance,1,𝟙 _,inferInstanceAs (IsImmersion (𝟙 _))⟩

lemma smPlane (C : StandardCharts (base k) 1) : smProperty k (plane k) := by
  obtain ⟨e,he,_⟩ := chartIso C 0 1 (by decide)
  refine ⟨?_,?_,?_,1,Over.homMk (e.inv ≫ (C.opens 0).ι) ?_,?_⟩
  · change Smooth (π _); infer_instance
  · change LocallyOfFiniteType (π _); infer_instance
  · change QuasiCompact (π _); infer_instance
  · rw [Category.assoc,← he,Iso.inv_hom_id_assoc]; rfl
  · change IsImmersion (e.inv ≫ (C.opens 0).ι); infer_instance

lemma smPt (C : StandardCharts (base k) 1) : smProperty k (pt k) := by
  obtain ⟨n,m,hm⟩ := (smPlane C).2.2.2
  have : IsClosedImmersion (zero (base k)) :=
    isClosedImmersion_of_comp_eq_id (π _) _ (AffineSpace.homOfVector_over _ _)
  refine ⟨?_,?_,?_,n,Over.homMk (zero (base k) ≫ m.left) ?_,?_⟩
  · change Smooth (𝟙 _); infer_instance
  · change LocallyOfFiniteType (𝟙 _); infer_instance
  · change QuasiCompact (𝟙 _); infer_instance
  · rw [Category.assoc,Over.w m]; exact AffineSpace.homOfVector_over _ _
  · change IsImmersion (zero (base k) ≫ m.left); infer_instance

lemma onSite (Y : SchemeOverRing k) (h : smProperty k Y) :
    ∃ X : Site k, Nonempty (obj X ≅ Y) := by
  let A : Sm k := ⟨Y,h⟩
  exact ⟨(fromSkeleton _).objPreimage A,
    ⟨(smProperty k).ι.mapIso ((fromSkeleton _).objObjPreimageIso A)⟩⟩

lemma arrowOf {X Y : Site k} (f : (obj X).left ⟶ (obj Y).left)
    (h : f ≫ (obj Y).hom = (obj X).hom) :
    ∃ p : X ⟶ Y, arrow p = f := by
  let g : obj X ⟶ obj Y := Over.homMk f h
  exact ⟨(forgetSite k).preimage g,by unfold arrow; rw [Functor.map_preimage]; rfl⟩

lemma arrowInj {X Y : Site k} {p q : X ⟶ Y} (h : arrow p = arrow q) : p = q :=
  (forgetSite k).map_injective (Over.OverMorphism.ext h)

lemma overlap {U X : Site k} (j p : U ⟶ X)
    (hj : IsOpenImmersion (arrow j)) (hp : IsOpenImmersion (arrow p)) :
    ∃ (W : Site k) (a b : W ⟶ U), IsOpenImmersion (arrow a) ∧
      IsPullback (arrow a) (arrow b) (arrow j) (arrow p) ∧
      Set.range (arrow a) = arrow j ⁻¹' Set.range (arrow p) ∧ a ≫ j = b ≫ p := by
  let Y := change ((forgetSite k).map j) ((forgetSite k).map p)
  have hu : smProperty k (obj U) := ((fromSkeleton _).obj U).property
  have hx : smProperty k (obj X) := ((fromSkeleton _).obj X).property
  have hy : smProperty k Y := stable _ _ hx hu hu (show Etale (arrow j) by infer_instance)
  obtain ⟨W,⟨e⟩⟩ := onSite Y hy
  let l := (Over.forget _).mapIso e
  let r := Limits.pullback.fst (arrow j) (arrow p)
  let s := Limits.pullback.snd (arrow j) (arrow p)
  have w : l.hom ≫ s ≫ (obj U).hom = (obj W).hom := Over.w e.hom
  have h : r ≫ (obj U).hom = s ≫ (obj U).hom := by
    calc
      _ = r ≫ arrow j ≫ (obj X).hom := congrArg (r ≫ ·) (Over.w ((forgetSite k).map j)).symm
      _ = s ≫ arrow p ≫ (obj X).hom := by rw [← Category.assoc, Limits.pullback.condition,Category.assoc]
      _ = _ := congrArg (s ≫ ·) (Over.w ((forgetSite k).map p))
  obtain ⟨a,ha⟩ := arrowOf (X := W) (Y := U) (l.hom ≫ r) (by rw [Category.assoc,h,w])
  obtain ⟨b,hb⟩ := arrowOf (X := W) (Y := U) (l.hom ≫ s) (by rw [Category.assoc,w])
  refine ⟨W,a,b,?_,?_,?_,arrowInj ?_⟩
  · rw [ha]; unfold r; infer_instance
  · rw [ha,hb]
    apply (IsPullback.of_hasPullback (arrow j) (arrow p)).of_iso l.symm
      (Iso.refl _) (Iso.refl _) (Iso.refl _) <;> simp [r,s]
  · rw [ha,← Scheme.Pullback.range_fst]
    change Set.range (r ∘ l.hom) = _
    rw [Set.range_comp, Set.range_eq_univ.mpr l.hom.surjective, Set.image_univ]
  · rw [MotGerms.compArrow,MotGerms.compArrow,ha,hb,Category.assoc,Category.assoc]
    exact congrArg (l.hom ≫ ·) Limits.pullback.condition

lemma onChart {X U : Site k} (e : (obj U).left ≅ affine (base k))
    (he : e.hom ≫ π (base k) = (obj U).hom)
    (l : obj X ≅ line k) (C : StandardCharts (base k) 1) (i j : Fin 2) (h : j ≠ i) :
    ∃ p : U ⟶ X, IsOpenImmersion (arrow p) ∧
      (∀ x, x ∈ Set.range (arrow p) ↔ l.hom.left x ∈ C.opens i) ∧
      ∀ y, l.hom.left (arrow p y) ∈ C.opens j ↔ e.hom y ∉ Set.range (zero (base k)) := by
  obtain ⟨a,ha,hb⟩ := chartIso C i j h
  let q := e ≪≫ a.symm
  let m := (Over.forget _).mapIso l
  have f : (q.hom ≫ (C.opens i).ι ≫ m.inv) ≫ (obj X).hom = (obj U).hom := by
    have hl : m.inv ≫ (obj X).hom = (line k).hom := Over.w l.inv
    rw [Category.assoc,Category.assoc,hl,← ha]
    change (e.hom ≫ a.inv) ≫ a.hom ≫ _ = _
    rw [Category.assoc,Iso.inv_hom_id_assoc,he]
  obtain ⟨p,hp⟩ := arrowOf (X := U) (Y := X) _ f
  have eq : arrow p ≫ m.hom = q.hom ≫ (C.opens i).ι := by
    rw [hp,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  have eqy (y : (obj U).left) : m.hom (arrow p y) = (C.opens i).ι (q.hom y) :=
    congrArg (fun f : (obj U).left ⟶ (line k).left => f y) eq
  refine ⟨p,by rw [hp]; infer_instance,?_,?_⟩
  · intro x
    change _ ↔ m.hom x ∈ C.opens i
    rw [← SetLike.mem_coe,← Scheme.Opens.range_ι]
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨q.hom y,(eqy y).symm⟩
    · rintro ⟨y,hy⟩
      obtain ⟨z,rfl⟩ := q.hom.surjective y
      exact ⟨z,m.hom.injective ((eqy z).trans hy)⟩
  · intro y
    change m.hom (arrow p y) ∈ _ ↔ _
    rw [eqy,hb]
    change (q.hom ≫ a.hom) y ∉ Set.range (zero (base k)) ↔ _
    rw [show q.hom ≫ a.hom = e.hom by simp [q]]

lemma rangeZero {T U : Site k} (e : (obj U).left ≅ affine (base k))
    (he : e.hom ≫ π (base k) = (obj U).hom) (ht : IsIso (obj T).hom) :
    ∃ i : T ⟶ U, ∀ y, y ∈ Set.range (arrow i) ↔ e.hom y ∈ Set.range (zero (base k)) := by
  obtain ⟨i,hi⟩ := arrowOf (X := T) (Y := U) ((obj T).hom ≫ zero (base k) ≫ e.inv) (by
    rw [Category.assoc,Category.assoc,← he,Iso.inv_hom_id_assoc]
    simp [zero,π,affine])
  have eq : arrow i ≫ e.hom = (obj T).hom ≫ zero (base k) := by simp [hi]
  refine ⟨i,fun y => ⟨?_,?_⟩⟩
  · rintro ⟨x,rfl⟩
    exact ⟨(obj T).hom x,congrArg (fun f : (obj T).left ⟶ affine (base k) => f x) eq.symm⟩
  · rintro ⟨x,hx⟩
    obtain ⟨z,rfl⟩ := (obj T).hom.surjective x
    exact ⟨z,e.hom.injective (by rw [← Scheme.Hom.comp_apply,eq]; exact hx)⟩

lemma projection {T U : Site k} (e : (obj U).left ≅ affine (base k))
    (he : e.hom ≫ π (base k) = (obj U).hom) (ht : IsIso (obj T).hom) (i : T ⟶ U) :
    ∃ r : U ⟶ T, Line (nerve.edgeMk r).edge ∧ i ≫ r = 𝟙 T := by
  let z := (obj T).hom
  let g : affine (base k) ≅ affine (obj T).left :=
    { hom := AffineSpace.map _ (inv z)
      inv := AffineSpace.map _ z
      hom_inv_id := by rw [← AffineSpace.map_comp,IsIso.inv_hom_id,AffineSpace.map_id]
      inv_hom_id := by rw [← AffineSpace.map_comp,IsIso.hom_inv_id,AffineSpace.map_id] }
  obtain ⟨r,hr⟩ := arrowOf (X := U) (Y := T) ((obj U).hom ≫ inv z)
    (by change _ ≫ z = _; simp)
  refine ⟨r,⟨U,T,r,rfl,e ≪≫ g,?_⟩,arrowInj ?_⟩
  · change (e.hom ≫ AffineSpace.map _ (inv z)) ≫ _ = _
    rw [hr,Category.assoc,AffineSpace.map_over,← Category.assoc,he]
  · rw [MotGerms.compArrow,hr,← Category.assoc]
    change (((forgetSite k).map i).left ≫ (obj U).hom) ≫ inv z = _
    rw [Over.w]
    exact (IsIso.hom_inv_id z).trans (by unfold arrow; rw [CategoryTheory.Functor.map_id]; rfl)

lemma complement {X U T : Site k} (j p : U ⟶ X) (i : T ⟶ U)
    (cover : ∀ x, x ∈ Set.range (arrow j) ∨ x ∈ Set.range (arrow p))
    (disj : ∀ y, arrow p y ∈ Set.range (arrow j) ↔ y ∉ Set.range (arrow i)) :
    Set.range (arrow j) = (Set.range (arrow (i ≫ p)))ᶜ := by
  rw [MotGerms.compArrow]
  ext x
  constructor
  · rintro hx ⟨z,rfl⟩
    exact (disj _).mp hx ⟨z,rfl⟩
  · intro h
    rcases cover x with hj|⟨y,rfl⟩
    · exact hj
    · apply (disj y).mpr
      rintro ⟨z,rfl⟩
      exact h ⟨z,rfl⟩

lemma puncturedRange {U W : Site k} (a : W ⟶ U)
    (e : (obj U).left ≅ affine (base k))
    (h : ∀ y, y ∈ Set.range (arrow a) ↔ e.hom y ∉ Set.range (zero (base k))) :
    Set.range (arrow a ≫ e.hom) = (Set.range (zero (base k)))ᶜ := by
  ext x
  obtain ⟨y,rfl⟩ := e.hom.surjective x
  constructor
  · rintro ⟨z,hz⟩
    exact (h y).mp ⟨z,e.hom.injective hz⟩
  · intro hy
    obtain ⟨z,rfl⟩ := (h y).mpr hy
    exact ⟨z,rfl⟩

structure CoverData (k : Type u) [Field k] where
  D : Coordinates k
  p : D.U ⟶ D.X
  op : IsOpenImmersion (arrow p)
  i : D.T ⟶ D.U
  inf : i ≫ p = D.infinity
  r : D.U ⟶ D.T
  line : Line (nerve.edgeMk r).edge
  section_eq : i ≫ r = 𝟙 D.T
  b : D.W ⟶ D.U
  pb : IsPullback (arrow D.puncture) (arrow b) (arrow D.chart) (arrow p)
  comm : D.puncture ≫ D.chart = b ≫ p

theorem existsCover (k : Type u) [Field k] : Nonempty (CoverData k) := by
  obtain ⟨C⟩ := standardCharts (base k) 1
  obtain ⟨T,⟨t⟩⟩ := onSite _ (smPt C)
  obtain ⟨X,⟨l⟩⟩ := onSite _ (smLine C)
  obtain ⟨U,⟨u⟩⟩ := onSite _ (smPlane C)
  have ht : IsIso (obj T).hom := by
    rw [← Over.w t.hom]
    change IsIso (t.hom.left ≫ 𝟙 _)
    rw [Category.comp_id]
    exact ((Over.forget _).mapIso t).isIso_hom
  let e : (obj U).left ≅ affine (base k) := (Over.forget _).mapIso u
  have he : e.hom ≫ π (base k) = (obj U).hom := Over.w u.hom
  obtain ⟨j,hj,jr,jo⟩ := onChart e he l C 0 1 (by decide)
  obtain ⟨p,hp,pr,po⟩ := onChart e he l C 1 0 (by decide)
  obtain ⟨i,hi⟩ := rangeZero e he ht
  obtain ⟨r,hr,hs⟩ := projection e he ht i
  obtain ⟨W,a,b,ha,pb,ar,comm⟩ := overlap j p hj hp
  have cov (x : (obj X).left) : x ∈ Set.range (arrow j) ∨ x ∈ Set.range (arrow p) := by
    rw [jr,pr]
    have h : l.hom.left x ∈ iSup C.opens := by rw [C.cover]; trivial
    obtain ⟨m,hm⟩ := TopologicalSpace.Opens.mem_iSup.mp h
    fin_cases m
    · exact Or.inl hm
    · exact Or.inr hm
  have cj := complement j p i cov (fun y => by rw [jr,po,hi])
  have ca := puncturedRange a e (fun y => by rw [ar,Set.mem_preimage,pr,jo])
  let D : Coordinates k := ⟨T,X,U,W,ht,l,i ≫ p,j,hj,cj,e,he,a,ha,ca⟩
  exact ⟨⟨D,p,hp,i,rfl,r,hr,hs,b,pb,comm⟩⟩
end Charts
end GeoVolumeTwo.MOT03

namespace GeoVolumeTwo.MOT03
open Mot MotSite Mot.Motivic Mot.Relations SSet SSet.HomotopyCategory
open MotMappingCore MotMappingCore.Pointwise Mot.MappingCore
open MotMappingPointwise hiding Span Universal
open Mot.MappingUniversal Pointwise.Comparison
variable {A C J : SSet.{u+1}}
abbrev label {n : ℕ} (a : C _⦋n⦌) := name (SSet.yonedaEquiv.symm a)

lemma label_face (t : C _⦋2⦌) (i : Fin 3) :
    label t ≫ edgeRestriction C i = label (C.δ i t) := by
  apply uncurry_injective
  unfold label name edgeRestriction
  rw [uncurry_pre_app,uncurry_curry,uncurry_curry,← stdSimplex.δ_comp_yonedaEquiv_symm]
  rfl

def realize (a : pt ⟶ Arr C) : Δ[1] ⟶ C := (ρ_ _).inv ≫ uncurry a

lemma realizeLabel (e : Arrow C) : realize (label e) = SSet.yonedaEquiv.symm e := by
  unfold realize label name
  rw [uncurry_curry,Iso.inv_hom_id_assoc]

lemma realizePost (a : pt ⟶ Arr A) (F : A ⟶ C) :
    realize a ≫ F = realize (a ≫ act F) := by
  rw [realize,realize,act,uncurry_natural_right,Category.assoc]

lemma realizeEnd (a : pt ⟶ Arr C) (i : Fin 2) :
    SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm i) ≫ realize a =
      CartesianMonoidalCategory.toUnit _ ≫ a ≫ evalAt C 1 i := by
  rw [realize,← end_uncurry]
  rfl

lemma pathSquare {x y z t : Vertex C} {a : Edge x y} {b : Edge z t}
    {l : Edge x z} {r : Edge y t} {m : Edge x t}
    (s : l.CompStruct b m) (d : a.CompStruct r m) :
    ∃ u : Δ[1] ⟶ Arr C, u ≫ src C = SSet.yonedaEquiv.symm a.edge ∧
      u ≫ tgt C = SSet.yonedaEquiv.symm b.edge ∧
      stdSimplex.δ 1 ≫ u = SSet.const (Named (SSet.yonedaEquiv.symm l.edge)) ∧
      u.app _ (stdSimplex.obj₀Equiv.symm 1) = Named (SSet.yonedaEquiv.symm r.edge) := by
  obtain ⟨w,ws,wd⟩ := MappingUniversal.Square.glue (label s.simplex) (label d.simplex)
    (by rw [label_face,label_face,s.d₁,d.d₁])
  refine ⟨realize w,?_,?_,?_,?_⟩
  · rw [realizePost,← MappingUniversal.Square.left,wd,label_face,d.d₂,realizeLabel]
  · rw [realizePost,← MappingUniversal.Square.right,ws,label_face,s.d₀,realizeLabel]
  · rw [stdSimplex.δ_one_eq_const,realizeEnd,← MappingUniversal.Square.bottom,ws,
      label_face,s.d₂,constName]
  · have e : SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1) ≫ realize w =
        SSet.const (Named (SSet.yonedaEquiv.symm r.edge)) := by
      rw [realizeEnd,← MappingUniversal.Square.top,wd,label_face,d.d₀,constName]
    rw [SSet.const_comp] at e
    simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv e

lemma legCone (u : J ⟶ Arr C) (x : Vertex C) (h : u ≫ tgt C = SSet.const x) :
    ∃ d : Vertex (cocones (u ≫ src C)), apex _ d = x ∧ legs _ d = u := by
  let a := curry ((β_ J Δ[1]).hom ≫ uncurry u)
  let v := name a
  have ep (i : Fin 2) : uncurry (v ≫ evalAt _ 1 i) =
      CartesianMonoidalCategory.fst J pt ≫ u ≫ evalAt C 1 i := by
    unfold v name a
    rw [← end_uncurry,uncurry_curry,← Category.assoc,uncurry_natural_left,
      uncurry_curry,← end_uncurry]
    rfl
  have s : v ≫ src _ = SSet.const x ≫ fixedDiagram (u ≫ src C) := by
    apply uncurry_injective
    rw [src,ep,fixedDiagram,name,uncurry_natural_left,uncurry_natural_left,uncurry_curry]
    rfl
  have t : v ≫ tgt _ = SSet.const x ≫ diagonal J C := by
    apply uncurry_injective
    rw [tgt,ep,h,diagonal,uncurry_natural_left,uncurry_curry,comp_const]; rfl
  let d : Vertex (cocones (u ≫ src C)) := (pack _ v s t).app _ PUnit.unit
  refine ⟨d,MappingUniversal.constVertex (A := pt) x PUnit.unit,?_⟩
  change curry ((β_ Δ[1] J).hom ≫ uncurry ((ρ_ _).inv ≫ uncurry
    (SSet.const (X := pt) (Named a)))) = u
  rw [constName,show CartesianMonoidalCategory.toUnit pt = 𝟙 _ from
    SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp,name,
    uncurry_curry,Iso.inv_hom_id_assoc]
  unfold a
  rw [uncurry_curry,SymmetricCategory.symmetry_assoc,curry_uncurry]

lemma componentNamed (w : J ⟶ Arr C) (x : Vertex J) (e : Arrow C)
    (h : w.app _ x = Named (SSet.yonedaEquiv.symm e)) : component w x = e := by
  change readSimplex (SSet.const (X := pt) (w.app _ x)) = e
  rw [h,constName,show CartesianMonoidalCategory.toUnit pt = 𝟙 _ from
    SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp]
  change SSet.yonedaEquiv (realize (label e)) = _
  rw [realizeLabel,Equiv.apply_symm_apply]

lemma spanCone {w u v x : Vertex C} {a : Edge w u} {b : Edge w v}
    {j : Edge u x} {p : Edge v x} {m : Edge w x}
    (s : a.CompStruct j m) (t : b.CompStruct p m) :
    ∃ (f : Span ⟶ C) (d : Vertex (cocones f)), apex f d = x ∧
      SSet.yonedaEquiv (branch 2 (by decide) ≫ f) = a.edge ∧
      SSet.yonedaEquiv (branch 1 (by decide) ≫ f) = b.edge ∧
      component (legs f d) ((branch 2 (by decide)).app _ (stdSimplex.obj₀Equiv.symm 1)) = j.edge ∧
      component (legs f d) ((branch 1 (by decide)).app _ (stdSimplex.obj₀Equiv.symm 1)) = p.edge := by
  obtain ⟨l,ls,lt,lo,le⟩ := pathSquare (.compId m) s
  obtain ⟨r,rs,rt,ro,re⟩ := pathSquare (.compId m) t
  obtain ⟨q,ql,qr⟩ := horn₂₀.isPushout.exists_desc l r (lo.trans ro.symm)
  have idn : SSet.yonedaEquiv.symm (Edge.id x).edge = SSet.const x := by
    change SSet.yonedaEquiv.symm (C.σ 0 x) = _
    rw [← stdSimplex.σ_comp_yonedaEquiv_symm,yonedaEquiv_symm_zero,comp_const]
  obtain ⟨d,hx,he⟩ := legCone q x (by
    apply horn₂₀.isPushout.hom_ext
    · rw [← Category.assoc,ql,lt,idn,comp_const]
    · rw [← Category.assoc,qr,rt,idn,comp_const])
  change branch 2 (by decide) ≫ q = l at ql
  change branch 1 (by decide) ≫ q = r at qr
  refine ⟨_,d,hx,?_,?_,?_,?_⟩
  · rw [← Category.assoc,ql,ls,Equiv.apply_symm_apply]
  · rw [← Category.assoc,qr,rs,Equiv.apply_symm_apply]
  · rw [he]
    apply componentNamed
    change (branch 2 (by decide) ≫ q).app _ _ = _
    rw [ql]; exact le
  · rw [he]
    apply componentNamed
    change (branch 1 (by decide) ≫ q).app _ _ = _
    rw [qr]; exact re

lemma diagramArrow {f g : J ⟶ C} (w : J ⟶ Arr C) (l : w ≫ src C = f)
    (r : w ≫ tgt C = g) :
    ∃ e : Edge (Named f) (Named g), ∀ j : Vertex J,
      (evaluate C j).app _ e.edge = component w j := by
  let a := curry ((β_ J Δ[1]).hom ≫ uncurry w)
  have eq : flip J C 1 (SSet.yonedaEquiv a) = w := by
    rw [flip_def,Equiv.symm_apply_apply]
    unfold a; rw [uncurry_curry,SymmetricCategory.symmetry_assoc,curry_uncurry]
  have ep (i : Fin 2) : name a ≫ evalAt _ 1 i = name (w ≫ evalAt C 1 i) := by
    apply uncurry_injective
    unfold name a
    rw [← end_uncurry,uncurry_curry,← Category.assoc,uncurry_natural_left,
      uncurry_curry,← end_uncurry,uncurry_curry]
    rfl
  have ends (i : Fin 2) : (Mapping J C).δ i.rev (SSet.yonedaEquiv a) =
      Named (w ≫ evalAt C 1 i) := by
    have h : readSimplex (name a) = SSet.yonedaEquiv a := by
      rw [readSimplex,name,uncurry_curry,Iso.inv_hom_id_assoc]
    rw [← h]
    apply readEnd _ _ i
    rw [ep,constName,show CartesianMonoidalCategory.toUnit pt = 𝟙 _ from
      SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp]
  refine ⟨⟨SSet.yonedaEquiv a,(ends 0).trans (congrArg Named l),
    (ends 1).trans (congrArg Named r)⟩,?_⟩
  intro j
  change (evaluate C j).app _ (SSet.yonedaEquiv a) = _
  rw [← (flip J C 1).symm_apply_eq.mpr eq.symm,eval_flip]
  rfl

lemma evalLeg {f : J ⟶ C} (d : Vertex (cocones f)) (j : Vertex J) :
    (evaluate C j).app _ (readSimplex (SSet.const (X := pt) d.val.2)) = component (legs f d) j := by
  have h : flip J C 1 (readSimplex (SSet.const (X := pt) d.val.2)) = legs f d := by
    rw [flip_def,readSimplex,Equiv.symm_apply_apply]; rfl
  rw [← (flip J C 1).symm_apply_eq.mpr h.symm,eval_flip]; rfl

abbrev sourceV : Vertex Span.{u} := (branch 2 (by decide)).app _ (stdSimplex.obj₀Equiv.symm 0)
abbrev leftV : Vertex Span.{u} := (branch 2 (by decide)).app _ (stdSimplex.obj₀Equiv.symm 1)
abbrev rightV : Vertex Span.{u} := (branch 1 (by decide)).app _ (stdSimplex.obj₀Equiv.symm 1)

lemma spanCases (j : Vertex Span.{u}) : j = sourceV ∨ j = leftV ∨ j = rightV := by
  obtain ⟨i,hi⟩ := stdSimplex.obj₀Equiv.symm.surjective j.val
  fin_cases i
  · left; apply Subtype.ext; rw [← hi]; apply stdSimplex.objEquiv.injective; decide
  · right; left; apply Subtype.ext; rw [← hi]; apply stdSimplex.objEquiv.injective; decide
  · right; right; apply Subtype.ext; rw [← hi]; apply stdSimplex.objEquiv.injective; decide

lemma changeBranch [C.Quasicategory] (f : Span ⟶ C)
    {w u v t : Vertex C} (a : Edge w u) (b : Edge w v)
    (l : SSet.yonedaEquiv (branch 2 (by decide) ≫ f) = a.edge)
    (r : SSet.yonedaEquiv (branch 1 (by decide) ≫ f) = b.edge)
    (i : Edge t v) (hi : IsIso (homMk i)) :
    ∃ (g : Span ⟶ C) (e : Edge (Named g) (Named f)),
      Good e.edge ∧ SSet.yonedaEquiv (branch 2 (by decide) ≫ g) = a.edge ∧
      C.δ 0 (SSet.yonedaEquiv (branch 1 (by decide) ≫ g)) = t ∧
      (evaluate C rightV).app _ e.edge = i.edge := by
  obtain ⟨d,hd⟩ := representative (homMk b ≫ inv (homMk i))
  obtain ⟨m⟩ := triangle d i b (by erw [hd,Category.assoc,IsIso.inv_hom_id,Category.comp_id]; rfl)
  obtain ⟨s,ss,st,so,se⟩ := pathSquare (.idComp a) (.compId a)
  obtain ⟨q,qs,qt,qo,qe⟩ := pathSquare (.idComp b) m
  obtain ⟨z,zs,zq⟩ := horn₂₀.isPushout.exists_desc s q (so.trans qo.symm)
  have k : z ≫ tgt C = f := by
    apply horn₂₀.isPushout.hom_ext
    · rw [← Category.assoc,zs,st,← l,Equiv.symm_apply_apply]; rfl
    · rw [← Category.assoc,zq,qt,← r,Equiv.symm_apply_apply]; rfl
  obtain ⟨e,he⟩ := diagramArrow z rfl k
  change branch 2 (by decide) ≫ z = s at zs
  change branch 1 (by decide) ≫ z = q at zq
  have endR : (evaluate C rightV).app _ e.edge = i.edge := by
    rw [he]; apply componentNamed
    change (branch 1 (by decide) ≫ z).app _ _ = _
    rw [zq]; exact qe
  refine ⟨_,e,?_,?_,?_,endR⟩
  · apply detect
    intro j
    rcases spanCases j with rfl|rfl|rfl
    · rw [he]
      have h : z.app _ sourceV = Named (SSet.yonedaEquiv.symm (Edge.id w).edge) := by
        rw [stdSimplex.δ_one_eq_const,const_comp] at so
        change (branch 2 (by decide) ≫ z).app _ _ = _
        rw [zs]
        simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv so
      rw [componentNamed _ _ _ h]; exact goodConstant _ _
    · rw [he]
      have h : z.app _ leftV = Named (SSet.yonedaEquiv.symm (Edge.id u).edge) := by
        change (branch 2 (by decide) ≫ z).app _ _ = _
        rw [zs]; exact se
      rw [componentNamed _ _ _ h]; exact goodConstant _ _
    · rw [endR]; exact (good_iff i).mpr hi
  · rw [← Category.assoc,zs,ss,Equiv.apply_symm_apply]
  · rw [← Category.assoc,zq,qs,Equiv.apply_symm_apply]; exact d.tgt_eq

abbrev FamilyCone (J C : SSet.{u+1}) := Frame 0 (diagonal J C)
abbrev center (J C : SSet.{u+1}) : FamilyCone J C ⟶ Mapping J C := Frame.proj
abbrev tip (J C : SSet.{u+1}) : FamilyCone J C ⟶ C := Frame.tip
abbrev ray (J C : SSet.{u+1}) : FamilyCone J C ⟶ Arr (Mapping J C) := Frame.line

def packCone (f : J ⟶ C) (c : Vertex (cocones f)) : Vertex (FamilyCone J C) :=
  ⟨((Named f,apex f c),c.val.2),by
    have h := c.property
    change ((fixedDiagram f).app _ c.val.1,(diagonal J C).app _ c.val.1) = _ at h
    have k (z : Vertex C) : (fixedDiagram f).app _ z = Named f := by
      rw [show fixedDiagram f = SSet.const (Named f) from (constName _ _).symm,MappingUniversal.constVertex]
    exact (Prod.ext (k c.val.1).symm rfl).trans h⟩

lemma goodPin (f : J ⟶ C) (c : Vertex (cocones f)) (hc : IsColimit f c) :
    MotMappingPointwise.Universal 0 (Frame.pin (packCone f c)) := by
  suffices aux : ∀ (b : C ⟶ Mapping J C) (z : Vertex (paths b (diagonal J C))),
      b = SSet.const (Named f) → z.val.1 = apex f c → z.val.2 = c.val.2 →
      MotMappingPointwise.Universal 0 z →
      MotMappingPointwise.Universal 0 (Frame.pin (packCone f c)) from
    aux _ c (constName _ f).symm rfl rfl hc
  rintro _ z rfl' h₁ h₂ hz
  subst_vars
  exact (show z = Frame.pin (packCone f c) from Subtype.ext (Prod.ext h₁ h₂)) ▸ hz

lemma colimitSection [C.Quasicategory] (h : ∀ F : J ⟶ C, ∃ c, IsColimit F c)
    (f : J ⟶ C) (c : Vertex (cocones f)) (hc : IsColimit f c) :
    ∃ L : Mapping J C ⟶ FamilyCone J C, L ≫ center J C = 𝟙 _ ∧
      L.app _ (Named f) = packCone f c ∧
      ∀ g : J ⟶ C, ∃ d, IsColimit g d ∧ L.app _ (Named g) = packCone g d := by
  classical
  have choose (z : Vertex (Mapping J C)) :
      ∃ v : Vertex (FamilyCone J C), (center J C).app _ v = z ∧
        MotMappingPointwise.Universal 0 (Frame.pin v) ∧
        (z = Named f → v = packCone f c) ∧
        ∀ g, z = Named g → ∃ d, IsColimit g d ∧ v = packCone g d := by
    have inj {a b : J ⟶ C} (e : Named a = Named b) : a = b := by
      have w := congrArg (fun x => SSet.const (X := pt) x) e
      rw [constName,constName,show CartesianMonoidalCategory.toUnit pt = 𝟙 _ from
        SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp,Category.id_comp] at w
      have u := congrArg uncurry w
      rw [name,name,uncurry_curry,uncurry_curry,cancel_epi] at u
      exact u
    by_cases e : z = Named f
    · subst z
      refine ⟨_,rfl,goodPin f c hc,fun _ => rfl,fun g hg => ?_⟩
      obtain rfl := inj hg
      exact ⟨c,hc,rfl⟩
    obtain ⟨a,rfl⟩ := namedSurjective z
    obtain ⟨b,hb⟩ := h a
    refine ⟨_,rfl,goodPin a b hb,fun w => (e w).elim,fun g hg => ?_⟩
    obtain rfl := inj hg
    exact ⟨b,hb,rfl⟩
  choose v hv hu hs hd using choose
  have : InnerFibration (center J C) := Frame.inner _ _
  obtain ⟨L,l,k⟩ := Border.sectionOfLocal (center J C) (𝟙 _) v hv
    (fun x y => Frame.localOfUniversal _ _ (hu x))
  refine ⟨L,l,(k _).trans (hs _ rfl),fun g => ?_⟩
  rw [k]
  exact hd _ _ rfl

lemma evalDiag (j : Vertex J) : diagonal J C ≫ evaluate C j = 𝟙 _ := by
  have e := uncurry_natural_left (diagonal J C) (𝟙 (Mapping J C))
  rw [Category.comp_id] at e
  have l : diagonal J C ≫ evaluate C j =
      CartesianMonoidalCategory.lift (SSet.const j) (𝟙 C) ≫ uncurry (diagonal J C) := by rw [e]; rfl
  rw [l,diagonal,uncurry_curry]; rfl

lemma arrowFaces {a b : Vertex (Arr C)} (e : Edge a b) :
    ∃ v w : C _⦋2⦌, C.δ 2 v = readSimplex (SSet.const (X := pt) a) ∧
      C.δ 0 v = (tgt C).app _ e.edge ∧ C.δ 1 v = C.δ 1 w ∧
      C.δ 2 w = (src C).app _ e.edge ∧ C.δ 0 w = readSimplex (SSet.const (X := pt) b) := by
  obtain ⟨k,l,r⟩ := namedEnds e
  let p := label e.edge
  open MappingUniversal.Square in
    refine ⟨readSimplex (tri p 0),readSimplex (tri p 1),?_,?_,?_,?_,?_⟩
  · rw [readFace,MappingUniversal.Square.bottom]; exact congrArg readSimplex l
  · rw [readFace,MappingUniversal.Square.right,readAct]; exact congrArg ((tgt C).app _ ·) k
  · rw [readFace,readFace,MappingUniversal.Square.seam]
  · rw [readFace,MappingUniversal.Square.left,readAct]; exact congrArg ((src C).app _ ·) k
  · rw [readFace,MappingUniversal.Square.top]; exact congrArg readSimplex r

lemma frameFaces {f g : J ⟶ C} (c : Vertex (cocones f)) (d : Vertex (cocones g))
    (e : Edge (packCone g d) (packCone f c)) (j : Vertex J) :
    ∃ v w : C _⦋2⦌, C.δ 2 v = component (legs g d) j ∧
      C.δ 0 v = (tip J C).app _ e.edge ∧ C.δ 1 v = C.δ 1 w ∧
      C.δ 2 w = (evaluate C j).app _ ((center J C).app _ e.edge) ∧
      C.δ 0 w = component (legs f c) j := by
  let p := ray J C ≫ act (evaluate C j)
  have ep (i : Fin 2) : p ≫ evalAt _ 1 i = (ray J C ≫ evalAt _ 1 i) ≫ evaluate C j :=
    ev _ _ _
  have s : p ≫ src C = center J C ≫ evaluate C j :=
    (ep 0).trans (congrArg (· ≫ evaluate C j) (Frame.sides (𝟙 (FamilyCone J C))).1)
  have t : p ≫ tgt C = tip J C := by
    have eq : ray J C ≫ tgt _ = tip J C ≫ diagonal J C :=
      (Frame.sides (𝟙 (FamilyCone J C))).2
    rw [tgt,ep,show evalAt (Mapping J C) 1 1 = tgt _ from rfl,eq,Category.assoc,evalDiag,Category.comp_id]
  obtain ⟨v,w,l,r,h,u,m⟩ := arrowFaces (e.map p)
  refine ⟨v,w,l.trans ?_,r.trans ?_,h,u.trans ?_,m.trans ?_⟩
  · rw [← evalLeg,← readAct,const_comp]; rfl
  · change (p ≫ tgt C).app _ e.edge = _
    rw [t]
  · change (p ≫ src C).app _ e.edge = _
    rw [s]; rfl
  · rw [← evalLeg,← readAct,const_comp]; rfl

lemma compareAt [C.Quasicategory] (h : ∀ F : J ⟶ C, ∃ c, IsColimit F c)
    {f g : J ⟶ C} (c : Vertex (cocones f)) (hc : IsColimit f c)
    (e : Edge (Named g) (Named f)) (he : Good e.edge) (j : Vertex J) :
    ∃ (d : Vertex (cocones g)) (a : Edge (apex g d) (apex f c)), IsColimit g d ∧
      Good a.edge ∧ ∃ v w : C _⦋2⦌, C.δ 2 v = component (legs g d) j ∧
      C.δ 0 v = a.edge ∧ C.δ 1 v = C.δ 1 w ∧ C.δ 2 w = (evaluate C j).app _ e.edge ∧
      C.δ 0 w = component (legs f c) j := by
  obtain ⟨L,hL,lc,hg⟩ := colimitSection h f c hc
  obtain ⟨d,hd,ld⟩ := hg g
  let E : Edge (packCone g d) (packCone f c) :=
    ⟨(e.map L).edge,(e.map L).src_eq.trans ld,(e.map L).tgt_eq.trans lc⟩
  have eq : (center J C).app _ E.edge = e.edge := by
    change (L ≫ center J C).app _ e.edge = _
    rw [hL]; rfl
  have w := frameFaces c d E j
  rw [eq] at w
  exact ⟨d,E.map (tip J C),hd,good_map (L ≫ tip J C) he,w⟩

lemma pointedComparison [C.Quasicategory] {t x y : Vertex C} (a : Edge x y)
    (ha : Good a.edge) (l : Edge t x) (r : Edge t y)
    (h : homMk l ≫ homMk a = homMk r) :
    ∃ p q : Vertex (Mot.Pointed.Under t), p.val.1 = y ∧ q.val.1 = x ∧
      component (Mot.Pointed.sectionMap t) p = r.edge ∧
      component (Mot.Pointed.sectionMap t) q = l.edge ∧ Nonempty (mk p ≅ mk q) := by
  obtain ⟨s⟩ := triangle l a r h
  obtain ⟨u,us,ut,uo,ue⟩ := pathSquare s (.idComp r)
  have w : u ≫ src C = SSet.yonedaEquiv.symm a.edge ≫ SSet.const t := by
    rw [us,comp_const]
    change SSet.yonedaEquiv.symm (C.σ 0 t) = _
    rw [← stdSimplex.σ_comp_yonedaEquiv_symm,yonedaEquiv_symm_zero,comp_const]
  let z : Δ[1] ⟶ Mot.Pointed.Under t :=
    pack (SSet.yonedaEquiv.symm a.edge) u w (ut.trans (Category.comp_id _).symm)
  let e := SSet.yonedaEquiv z
  have firstEdge : e.val.1 = a.edge := by
    change (Mot.Pointed.forget t).app _ (SSet.yonedaEquiv z) = _
    rw [← SSet.yonedaEquiv_comp]
    exact Equiv.apply_symm_apply _ _
  have hq := pathsGood e (firstEdge.symm ▸ ha)
  have invE : IsIso (homMk (Edge.mk' e)) := hq
  refine ⟨_,_,?_,?_,?_,?_,⟨(asIso (homMk (Edge.mk' e))).symm⟩⟩
  · change C.δ 0 e.val.1 = y
    rw [firstEdge,a.tgt_eq]
  · change C.δ 1 e.val.1 = x
    rw [firstEdge,a.src_eq]
  · apply componentNamed
    have h₀ : (Mot.Pointed.Under t).δ 0 e = z.app _ (stdSimplex.obj₀Equiv.symm 1) := by
      unfold e
      rw [← stdSimplex.yonedaEquiv_δ_comp,stdSimplex.δ_zero_eq_const,const_comp,SSet.yonedaEquiv_const]
    rw [h₀]; exact ue
  · apply componentNamed
    have h₁ : (Mot.Pointed.Under t).δ 1 e = z.app _ (stdSimplex.obj₀Equiv.symm 0) := by
      unfold e
      rw [← stdSimplex.yonedaEquiv_δ_comp,stdSimplex.δ_one_eq_const,const_comp,SSet.yonedaEquiv_const]
    rw [h₁]
    rw [stdSimplex.δ_one_eq_const,const_comp] at uo
    have hu := congrArg SSet.yonedaEquiv uo
    rw [SSet.yonedaEquiv_const,SSet.yonedaEquiv_const] at hu
    exact hu

lemma pointedFaces [C.Quasicategory] {t v x y : Vertex C}
    (i : Edge t v) (p : Edge v y) (r : Edge t y) (h : i.CompStruct p r)
    (a : Edge x y) (ha : Good a.edge) (l : Arrow C)
    (s d : C _⦋2⦌) (s2 : C.δ 2 s = l) (s0 : C.δ 0 s = a.edge)
    (m : C.δ 1 s = C.δ 1 d) (d2 : C.δ 2 d = i.edge) (d0 : C.δ 0 d = p.edge) :
    ∃ P Q : Vertex (Mot.Pointed.Under t), P.val.1 = y ∧ Q.val.1 = x ∧
      component (Mot.Pointed.sectionMap t) P = r.edge ∧
      component (Mot.Pointed.sectionMap t) Q = l ∧ Nonempty (mk P ≅ mk Q) := by
  have id2 (z : C _⦋2⦌) : C.δ 1 (C.δ 2 z) = C.δ 1 (C.δ 1 z) :=
    δ_comp_δ_apply (i := 1) (j := 1) (by decide) z
  let b : Edge t y := ⟨C.δ 1 d, by erw [← id2,d2,i.src_eq],by
    erw [δ_comp_δ_apply (i := 0) (j := 0) (by decide) d,d0,p.tgt_eq]⟩
  let q : Edge t x := ⟨l,by erw [← s2,id2,m,← id2,d2,i.src_eq],by
    erw [← s2,δ_comp_δ_apply (i := 0) (j := 1) (by decide) s,s0,a.src_eq]⟩
  have e1 : q.CompStruct a b := ⟨s,s2,s0,m⟩
  have e2 : i.CompStruct p b := ⟨d,d2,d0,rfl⟩
  exact pointedComparison a ha q r ((homMk_comp_homMk e1).trans
    ((homMk_comp_homMk e2).symm.trans (homMk_comp_homMk h)))

variable {k : Type u} [Field k]
lemma contractedPushout (M : Model k) (D : Coordinates k) (ht : Mot.Pointed.Terminal (image M D.T))
    {f : Span ⟶ H M} (c : Vertex (cocones f)) (hc : IsColimit f c) (hx : apex f c = image M D.X)
    (i : D.T ⟶ D.U) (p : D.U ⟶ D.X) (b : D.W ⟶ D.U) (hi : i ≫ p = D.infinity)
    (inv : IsIso (homMk ((nerve.edgeMk i).map (represented M))))
    (hl : SSet.yonedaEquiv (branch 2 (by decide) ≫ f) = (represented M).app _ (nerve.edgeMk D.puncture).edge)
    (hr : SSet.yonedaEquiv (branch 1 (by decide) ≫ f) = (represented M).app _ (nerve.edgeMk b).edge)
    (hv : component (legs f c) rightV = (represented M).app _ (nerve.edgeMk p).edge) : Cofiber M D := by
  have : (H M).Quasicategory := M.line.generated.1.1.choose_spec.1
  obtain ⟨g,e,he,l,r,ei⟩ := changeBranch f ((nerve.edgeMk D.puncture).map (represented M))
    ((nerve.edgeMk b).map (represented M)) hl hr ((nerve.edgeMk i).map (represented M)) inv
  obtain ⟨d,a,hd,ha,s,z,s2,s0,m,z2,z0⟩ := compareAt (M.line.generated.1.2 Span (by infer_instance)) c hc e he rightV
  obtain ⟨w⟩ := (nerve.nonempty_compStruct_iff _ _ _).mpr hi
  let a' : Edge (apex g d) (image M D.X) := ⟨a.edge,a.src_eq,a.tgt_eq.trans hx⟩
  obtain ⟨P,Q,hP,hQ,sp,sq,hiso⟩ := pointedFaces _ _ _ (w.map (represented M)) a' ha _ s z s2 s0 m
    (z2.trans ei) (z0.trans hv)
  exact ⟨ht,P,Q,g,d,hP,sp,l,r,hd,hQ,sq,hiso⟩

theorem coverCofiber (M : Model k) (A : Charts.CoverData k)
    (ht : Mot.Pointed.Terminal (image M A.D.T)) : Cofiber M A.D := by
  obtain ⟨s⟩ := (nerve.nonempty_compStruct_iff A.D.puncture A.D.chart _).mpr A.comm
  obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff A.b A.p (A.b ≫ A.p)).mpr rfl
  obtain ⟨f,d,hx,l,r,j,v⟩ := spanCone s t
  have hc := chartPushout M A.D A.p A.op A.i A.inf A.b A.pb f d hx l r j v
  refine contractedPushout M A.D ht _ hc ?_ A.i A.p A.b A.inf
    (lineSection M A.r A.i A.line A.section_eq) ?_ ?_ ?_
  · exact congrArg ((represented M).app _ ·) hx
  · rw [← Category.assoc,SSet.yonedaEquiv_comp,l]
  · rw [← Category.assoc,SSet.yonedaEquiv_comp,r]
  · rw [MotCoherentGenerators.legMapped]
    exact congrArg ((represented M).app _ ·) v
end GeoVolumeTwo.MOT03

namespace GeoVolumeTwo.MOT03
open Mot MotSite Mot.Motivic Mot.Relations SSet SSet.HomotopyCategory
open MotMappingCore MotMappingCore.Pointwise Mot.MappingCore
open MotMappingPointwise hiding Span Universal
open Mot.MappingUniversal Pointwise.Comparison
open scoped SSet.modelCategoryQuillen
open HomotopicalAlgebra Limits
namespace TerminalBase
variable {A B : SSet.{u+1}}
lemma extension (h : Contractible A) : Mot.Kan.Trivial (terminal.from A) := by
  apply (MotKan.boundary _).mp
  intro n
  constructor
  intro a b _
  obtain ⟨t,ht⟩ := h n a
  exact ⟨⟨t,ht,terminal.hom_ext _ _⟩⟩

lemma pullContract [A.KanComplex] [B.KanComplex] (f : A ⟶ B) (hf : Mot.WeakEquivalence f)
    (h : Contractible B) : Contractible A := by
  have w := ((MotKan.weakIso f).mp hf).comp (MotKan.trivialIso _ (extension h))
  rw [terminal.comp_from] at w
  have tt : Contractible (⊤_ SSet.{u+1}) := fun _ _ => ⟨terminal.from _,by subsingleton⟩
  have : (⊤_ SSet.{u+1}).KanComplex := (isFibrant_iff _).mpr (MotKan.trivialFib _ (extension tt))
  have ht := (MotKan.equivalence (terminal.from A)).mpr
    ⟨(isFibrant_iff _).mp inferInstance,(MotKan.weakIso _).mpr w⟩
  intro n a
  have := (MotKan.boundary _).mpr ht n
  let sq : CommSq a ∂Δ[n].ι (terminal.from A) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  exact ⟨sq.lift,sq.fac_left⟩

lemma pushContract [A.KanComplex] [B.KanComplex] (f : A ⟶ B) (hf : Mot.WeakEquivalence f)
    (h : Contractible A) : Contractible B := by
  obtain ⟨g,hg⟩ := MotMappingEnriched.invertWeak f hf
  exact pullContract g hg h

open MotMappingEnriched
set_option maxHeartbeats 600000 in
lemma contractLift (X Y : Space.{u}) (h : Contractible (SSet.uliftFunctor.{u+1,u}.obj Y.val)) :
    Contractible (lifted X Y) := by
  intro n a
  let i := ∂Δ[n].ι ▷ SSet.uliftFunctor.{u+1,u}.obj X.val
  have : Mono i := by
    rw [NatTrans.mono_iff_mono_app]
    intro m
    rw [mono_iff_injective]
    intro x y e
    have h2 := congrArg Prod.snd e
    exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) h2
  have : HasLiftingProperty i _ := extension h i (MorphismProperty.monomorphisms.infer_property _)
  let sq : CommSq (MotMappingColimits.evaluate a) i (terminal.from _) (terminal.from _) :=
    ⟨terminal.hom_ext _ _⟩
  refine ⟨MotMappingColimits.transpose (X := X) (Y := Y) sq.lift,MotMappingColimits.evaluate_inj ?_⟩
  change i ≫ MotMappingColimits.evaluate (MotMappingColimits.transpose (X := X) (Y := Y) sq.lift) = _
  rw [MotMappingColimits.evaluate_transpose,sq.fac_left]

lemma terminalSpace (y : Vertex Spaces.{u})
    (h : Contractible (SSet.uliftFunctor.{u+1,u}.obj (y.ob 0).val)) : Mot.Pointed.Terminal y := by
  intro x
  obtain ⟨hK,e,he⟩ := MotMappingEnriched.homSpaces x y
  have := liftedKan (x.ob 0) (y.ob 0)
  exact pullContract e he (contractLift _ _ h)

variable {k : Type u} [Field k]
lemma terminalValue (M : Model k) (F : Vertex (P k)) (b : Vertex (Mot.Motivic.B k))
    (h : Contractible (mappingSpace (M.j.app _ b) F)) :
    Mot.Pointed.Terminal ((evaluate Spaces (SSet.opObjEquiv.symm b)).app _ F) := by
  obtain ⟨_,_,_,_,_,_,w⟩ := M.yoneda
  obtain ⟨e,_,r,_,_,he,_⟩ := w b F
  apply terminalSpace
  have : (P k).Quasicategory := M.ambient.1.1.choose_spec.1
  have := mappingKan (M.j.app _ b) F
  let hY := ((evaluate Spaces (SSet.opObjEquiv.symm b)).app _ F).ob 0
  have : hY.val.KanComplex := hY.property
  have := liftKan hY.val
  exact pushContract (e ≫ r) he h

lemma terminalUnique {T : Site k} (hT : IsIso (obj T).hom) (X : Site k) :
    Subsingleton (X ⟶ T) := by
  constructor
  intro a b
  apply Charts.arrowInj
  rw [← cancel_mono (obj T).hom]
  exact (Over.w ((forgetSite k).map a)).trans (Over.w ((forgetSite k).map b)).symm

lemma nerveUnique {X T : Site k} (hT : IsIso (obj T).hom)
    (a b : A ⟶ mappingSpace (C := nerve (Site k)) (nerveEquiv.symm X) (nerveEquiv.symm T)) : a = b := by
  apply MotCoherentGenerators.cross_ext
  intro z
  apply nerve.homEquiv.injective
  exact (terminalUnique hT X).elim _ _

lemma terminalNerve {T : Site k} (hT : IsIso (obj T).hom) :
    Mot.Pointed.Terminal (C := nerve (Site k)) (nerveEquiv.symm T) := by
  intro x n a
  obtain ⟨X,rfl⟩ := (nerveEquiv (C := Site k)).symm.surjective x
  obtain ⟨p,_⟩ := Charts.arrowOf (X := X) (Y := T) ((obj X).hom ≫ inv (obj T).hom) (by simp)
  obtain ⟨_,s,t⟩ := namedEnds (nerve.edgeMk p)
  exact ⟨CartesianMonoidalCategory.toUnit _ ≫ restrictTo _ s t,nerveUnique hT _ _⟩

lemma valueTerminalOfPoint (M : Model k) {T : Site k} (hT : IsIso (obj T).hom)
    (b : Vertex (Mot.Motivic.B k)) :
    Mot.Pointed.Terminal ((evaluate Spaces (SSet.opObjEquiv.symm b)).app _
      (M.j.app _ (nerveEquiv.symm T))) := by
  apply terminalValue
  have : (P k).Quasicategory := M.ambient.1.1.choose_spec.1
  obtain ⟨e,_,he⟩ := M.faithful b (nerveEquiv.symm T)
  have := mappingKan b (nerveEquiv.symm T)
  have := mappingKan (M.j.app _ b) (M.j.app _ (nerveEquiv.symm T))
  exact pushContract e he (terminalNerve hT b)

lemma terminalGood {C : SSet.{u+1}} [C.Quasicategory] {x y : Vertex C} (a : Edge x y)
    (hx : Mot.Pointed.Terminal x) (hy : Mot.Pointed.Terminal y) : Good a.edge := by
  obtain ⟨e,s,t⟩ := namedEnds a
  rw [← e]
  exact goodBetween 1 (x := y) (y := x) hy hx _ t s

theorem representedTerminal (M : Model k) (w : Mot.Pointed.Construction M)
    {T : Site k} (hT : IsIso (obj T).hom) : Mot.Pointed.Terminal (image M T) := by
  have : (H M).Quasicategory := M.line.generated.1.1.choose_spec.1
  have : Spaces.{u}.Quasicategory := spaces.1
  let x : Vertex (P k) := M.j.app _ (nerveEquiv.symm T)
  obtain ⟨d,_⟩ := obtainArrow (w.terminal x)
  let e : Edge x w.pt := edgeOf _ (mem d).1 (mem d).2
  have he : Good e.edge := by
    apply Pointwise.detect
    intro j
    obtain ⟨b,rfl⟩ := (SSet.opObjEquiv (X := Mot.Motivic.B k)).symm.surjective j
    exact terminalGood (e.map (evaluate Spaces (SSet.opObjEquiv.symm b)))
      (valueTerminalOfPoint M hT b) (terminalValue M w.pt b (w.terminal _))
  obtain ⟨r,s,t⟩ := namedEnds (e.map (localization M))
  apply moveTerminal (x := (localization M).app _ w.pt) _ s t _ w.reflected
  rw [r]
  exact good_map (localization M) he
end TerminalBase

theorem pointedQuotient {k : Type u} [Field k] (M : Model k) (w : Mot.Pointed.Construction M) :
    ∃ D : Coordinates k, Cofiber M D := by
  obtain ⟨A⟩ := Charts.existsCover k
  exact ⟨A.D,coverCofiber M A (TerminalBase.representedTerminal M w A.D.point)⟩
end GeoVolumeTwo.MOT03

namespace GeoVolumeTwo.MOT03
open Mot MotSite Mot.Motivic Mot.Relations SSet SSet.HomotopyCategory
open MotMappingCore MotMappingCore.Pointwise Mot.MappingCore
open MotMappingPointwise hiding Span Universal
open Mot.MappingUniversal Pointwise.Comparison
variable {C D : SSet.{u+1}}
namespace Reflection

lemma squareHom {x y z w : Vertex C} (i : Edge x y) (j : Edge z w)
    (l : Edge x z) (r : Edge y w)
    (v d : C _⦋2⦌) (v2 : C.δ 2 v = i.edge) (v0 : C.δ 0 v = r.edge)
    (m : C.δ 1 v = C.δ 1 d) (d2 : C.δ 2 d = l.edge) (d0 : C.δ 0 d = j.edge) :
    homMk i ≫ homMk r = homMk l ≫ homMk j := by
  let b : Edge x w := ⟨C.δ 1 v,by
    erw [← δ_comp_δ_apply (i := 1) (j := 1) (by decide) v,v2,i.src_eq],by
    erw [δ_comp_δ_apply (i := 0) (j := 0) (by decide) v,v0,r.tgt_eq]⟩
  have e : i.CompStruct r b := ⟨v,v2,v0,rfl⟩
  have f : l.CompStruct j b := ⟨d,d2,d0,m.symm⟩
  exact (homMk_comp_homMk e).trans (homMk_comp_homMk f).symm

variable {F : C ⟶ C} (η : C ⟶ Arr C)
    (s : η ≫ src C = 𝟙 _) (t : η ≫ tgt C = F)
include s t in
lemma unitEdges : ∃ i : ∀ x : Vertex C, Edge x (F.app _ x),
    ∀ x, (i x).edge = component η x := by
  have he (x : Vertex C) : C.δ 1 (component η x) = x ∧ C.δ 0 (component η x) = F.app _ x := by
    let a := SSet.const (X := pt) x ≫ η
    have hs : a ≫ src C = SSet.const x := by unfold a; rw [Category.assoc,s,Category.comp_id]
    have ht : a ≫ tgt C = SSet.const (F.app _ x) := by unfold a; rw [Category.assoc,t,SSet.const_comp]
    have e : readSimplex a = component η x := by unfold a; rw [SSet.const_comp]; rfl
    rw [← e]
    exact ⟨readEnd a _ 0 hs,readEnd a _ 1 ht⟩
  exact ⟨fun x => ⟨_,(he x).1,(he x).2⟩,fun _ => rfl⟩

include s t in
lemma unitIso (i : ∀ x : Vertex C, Edge x (F.app _ x))
    (hi : ∀ x, (i x).edge = component η x)
    (hb : ∀ x y, Function.Bijective (fun f : mk (F.app _ x) ⟶ mk (F.app _ y) => homMk (i x) ≫ f))
    (x : Vertex C) : Good (F.app _ (component η x)) := by
  let y := F.app _ x
  obtain ⟨r,hr⟩ := (hb y x).surjective (𝟙 _)
  change homMk (i y) ≫ r = 𝟙 _ at hr
  have h : IsIso (homMk (i y)) := by
    refine ⟨r,hr,(hb y y).injective ?_⟩
    rw [← Category.assoc,hr,Category.id_comp,Category.comp_id]
  obtain ⟨v,d,v2,v0,m,d2,d0⟩ := arrowFaces ((i x).map η)
  have a : homMk ((i x).map F) = homMk (i y) := by
    apply (hb x y).injective
    refine squareHom (i x) (i y) (i x) ((i x).map F) v d (v2.trans (hi x).symm) ?_ m ?_
      (d0.trans (hi y).symm)
    · exact v0.trans (congrArg (fun p : C ⟶ C => p.app _ (i x).edge) t)
    · exact d2.trans (congrArg (fun p : C ⟶ C => p.app _ (i x).edge) s)
  rw [← hi]
  apply (good_iff ((i x).map F)).mpr
  rw [a]
  exact h
end Reflection

namespace Stalk
variable {k : Type u} [Field k]

lemma evaluatesPreserves (b : Vertex (B k).op) :
    Preserves.{u+1,u} (evaluate Spaces.{u} b) := by
  have : Small.{u} (Site k) := (MotSite.smallSite k).2.1
  have hs := smallOppositeNerve (Site k)
  intro J hJ f c hc
  exact ((pointwise _ hs).2.2 J hJ f).2 c |>.mp hc b

lemma compareIff {J : SSet.{u+1}} (hJ : Small.{u} J.N)
    {j : B k ⟶ P k} {f : J ⟶ B k} {d : Vertex (cocones f)}
    (c : Motivic.Comparison j f d) (G : P k ⟶ Spaces.{u}) (p : Preserves.{u+1,u} G) :
    Good (G.app _ c.map) ↔ IsColimit (f ≫ j ≫ G) ((mapCocone f (j ≫ G)).app _ d) := by
  have : Spaces.{u}.Quasicategory := spaces.1
  let L := mapCocone (f ≫ j) G
  let e := c.factor.map L
  have hc : IsColimit _ (L.app _ c.source) :=
    (imageCocone_iff _ _ _).mp (p _ hJ _ _ c.colimit)
  have eq : (mapCocone f (j ≫ G)).app _ d = L.app _ c.target := by
    have v : c.target = (mapCocone f j).app _ d := Subtype.ext (Prod.ext c.image.1 c.image.2)
    rw [v]
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change ((ihom Δ[1]).map ((ihom J).map (j ≫ G))).app _ d.val.2 = _
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
      rfl
  rw [eq]
  refine ⟨fun h => colimitOfComparison e h hc,fun hd => ?_⟩
  have : (cocones ((f ≫ j) ≫ G)).Quasicategory := pathsQuasi _ _
  obtain ⟨r,s,t⟩ := namedEnds e
  have w := goodBetween 0 (x := L.app _ c.source) (y := L.app _ c.target) hc hd _ s t
  rw [r] at w
  exact good_map (first _ _) w

def TestsAt (M : Model k) (G : P k ⟶ Spaces.{u}) : Prop :=
    (∀ (f : Motivic.Void ⟶ B k) (d : Vertex (cocones f)), EmptyValue d →
      IsColimit (f ≫ M.j ≫ G) ((mapCocone f (M.j ≫ G)).app _ d)) ∧
    (∀ (f : Span ⟶ B k) (d : Vertex (cocones f)), Square d →
      IsColimit (f ≫ M.j ≫ G) ((mapCocone f (M.j ≫ G)).app _ d))

lemma invertsIff (M : Model k) (G : P k ⟶ Spaces.{u}) (p : Preserves.{u+1,u} G) :
    Inverts (maps M.empty ∪ maps M.squares) G ↔ TestsAt M G := by
  have h₀ (f d h) := compareIff (by infer_instance) (M.empty f d h) G p
  have h₁ (f d h) := compareIff (by infer_instance) (M.squares f d h) G p
  constructor
  · intro i
    exact ⟨fun f d h => (h₀ f d h).mp (i _ (Or.inl ⟨_,_,h,rfl⟩)),
      fun f d h => (h₁ f d h).mp (i _ (Or.inr ⟨_,_,h,rfl⟩))⟩
  · rintro ⟨l,r⟩ a (⟨f,d,h,rfl⟩|⟨f,d,h,rfl⟩)
    · exact (h₀ f d h).mpr (l f d h)
    · exact (h₁ f d h).mpr (r f d h)
end Stalk

namespace Reflection
variable {S : Set (Arrow C)} {L : C ⟶ D} {R : D ⟶ C}

lemma unitInvertedOfBijective [C.Quasicategory] (h : LocalImage S R)
    (η : C ⟶ Arr C) (s : η ≫ src C = 𝟙 _) (t : η ≫ tgt C = L ≫ R)
    (hu : ∀ x z, Local S z → Orthogonal (component η x) z)
    (bij : ∀ {x y z : Vertex C} (i : Edge x y), Orthogonal i.edge z →
      Function.Bijective (fun f : mk y ⟶ mk z => homMk i ≫ f))
    (x : Vertex C) : Inverts {component η x} L := by
  obtain ⟨i,hi⟩ := unitEdges η s t
  apply (single _ _).mpr
  apply reflectsGood h
  apply unitIso η s t i hi
  intro a b
  apply bij
  rw [hi]
  exact hu _ _ (h.1 _)

end Reflection
namespace Stalk
variable {k : Type u} [Field k]
def Detects (M : Model k) (G : ∀ X : Site k, (obj X).left → (P k ⟶ Spaces.{u})) : Prop :=
    ∀ a : Arrow (P k), Local (maps M.empty ∪ maps M.squares) ((P k).δ 1 a) →
      Local (maps M.empty ∪ maps M.squares) ((P k).δ 0 a) →
      (∀ X x, Inverts {a} (G X x)) → Good a

lemma criterion (M : Model k) (G : ∀ X : Site k, (obj X).left → (P k ⟶ Spaces.{u}))
    (hg : ∀ X x, IsGerm (X := X) x (G X x))
    (hp : ∀ X x, Preserves.{u+1,u} (G X x))
    (ht : ∀ X x, TestsAt M (G X x))
    (hd : Detects M G)
    (bij : ∀ {x y z : Vertex (P k)} (i : Edge x y), Orthogonal i.edge z →
      Function.Bijective (fun f : mk y ⟶ mk z => homMk i ≫ f)) : Nisnevich M := by
  have : (P k).Quasicategory := M.ambient.1.1.choose_spec.1
  have : Spaces.{u}.Quasicategory := spaces.1
  apply germCriterion M G hg _ hd
  intro η s t h z X x
  exact invertsOfUniversal M.nis.universal (G X x) (hp X x)
    ((invertsIff M _ (hp X x)).mpr (ht X x)) _
    (Reflection.unitInvertedOfBijective M.nis.full η s t h bij z)
end Stalk

open MotCoherentGenerators (index restrict)
namespace Stalk
variable {k : Type u} [Field k] {J K : SSet.{u+1}}

lemma compositeImage (f : J ⟶ C) (c : Vertex (cocones f)) (g : C ⟶ D) (p : D ⟶ K) :
    (mapCocone f (g ≫ p)).app _ c = (mapCocone (f ≫ g) p).app _ ((mapCocone f g).app _ c) := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · change ((ihom Δ[1]).map ((ihom J).map (g ≫ p))).app _ c.val.2 = _
    rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp]
    rfl

lemma sequential (f : J ⟶ C) (c : Vertex (cocones f)) (g : C ⟶ D) (p : D ⟶ K) :
    IsColimit ((f ≫ g) ≫ p) ((mapCocone (f ≫ g) p).app _ ((mapCocone f g).app _ c)) ↔
    IsColimit (f ≫ (g ≫ p)) ((mapCocone f (g ≫ p)).app _ c) :=
  iff_of_eq (congrArg (IsColimit (f ≫ g ≫ p)) (compositeImage f c g p).symm)

lemma compositePreserves (g : C ⟶ D) (p : D ⟶ K)
    (hg : Preserves.{u+1,u} g) (hp : Preserves.{u+1,u} p) : Preserves.{u+1,u} (g ≫ p) := by
  intro I hi f c hc
  apply (imageCocone_iff _ _ _).mpr
  have d := (imageCocone_iff f g c).mp (hg I hi f c hc)
  have e := (imageCocone_iff (f ≫ g) p _).mp (hp I hi (f ≫ g) _ d)
  exact (sequential f c g p).mp e

lemma restrictPreserves (hJ : Small.{u} J.N) (g : J ⟶ (B k).op) :
    Preserves.{u+1,u} ((pre g).app Spaces.{u}) := by
  intro I hi f c hc
  apply (imageCocone_iff _ _ _).mpr
  apply (((pointwise _ hJ).2.2 I hi _).2 _).mpr
  intro j
  apply (imageCocone_iff _ _ _).mpr
  rw [sequential,eval_pre]
  exact (imageCocone_iff _ _ _).mp (evaluatesPreserves _ _ hi f c hc)

lemma turnEvaluation {X : Site k} (x : (obj X).left) :
    Family.turn (evaluations (X := X) x) = restrict (X := X) x := by
  apply uncurry_injective
  unfold Family.turn evaluations restrict
  rw [uncurry_curry,uncurry_natural_left,uncurry_curry]
  have h := uncurry_pre_app Spaces.{u} (𝟙 (P k))
    (SSet.opFunctor.map (nerveMap (MotGerms.forgetN x)))
  rw [Category.id_comp] at h
  rw [h]
  rfl

lemma ofSection {X : Site k} (x : (obj X).left)
    (L : Mapping (index x) Spaces.{u} ⟶ FamilyCone (index x) Spaces.{u})
    (s : L ≫ center _ _ = 𝟙 _)
    (h : ∀ g : index x ⟶ Spaces.{u}, ∃ d, IsColimit g d ∧ L.app _ (Named g) = packCone g d) :
    IsGerm (X := X) x (restrict x ≫ L ≫ tip _ _) := by
  let f := evaluations (X := X) x
  let b := Family.turn f ≫ L
  obtain ⟨c,hc⟩ := Family.ofRep (i := 0) (f := f) b
    (by change (Family.turn f ≫ L) ≫ center _ _ = _; rw [Category.assoc,s,Category.comp_id])
  refine ⟨c,?_,?_⟩
  · rw [← turnEvaluation]
    have hobj := hc.witness.obj
    erw [SSet.const_comp] at hobj
    have eq := congrArg curry hobj
    rw [curry_uncurry] at eq
    have v := congrArg (fun p : pt ⟶ Mapping (P k) Spaces.{u} => p.app (Opposite.op ⦋0⦌) PUnit.unit) eq.symm
    exact (MappingUniversal.constVertex _ _).symm.trans v
  · intro z
    obtain ⟨d,hd,ld⟩ := h (f ≫ evaluate Spaces z)
    have hz := hc.point z
    have eq : b.app _ z = packCone _ d := by
      change L.app _ ((Family.turn f).app _ z) = _
      rw [Family.turnAt,ld]
    rw [eq] at hz
    exact ⟨d,hz,hd⟩
end Stalk

namespace Stalk
variable {k : Type u} [Field k] {J : SSet.{u+1}}
lemma colimitFunctor (hJ : Small.{u} J.N) :
    ∃ Q, Mot.Filtered.ColimitFunctor J Spaces.{u} Q := by
  have : Spaces.{u}.Quasicategory := spaces.1
  obtain ⟨y,_⟩ := spaces.2 (⟨𝟙_ SSet,unitKan⟩ : Space.{u})
  let F := SSet.const (X := J) y
  have e := MotMappingExistence.completeSpaces.{u}.2 J hJ
  obtain ⟨c,hc⟩ := e F
  obtain ⟨L,hs,_,h⟩ := colimitSection e F c hc
  obtain ⟨l,r⟩ := Frame.sides L
  refine ⟨L ≫ tip _ _,L ≫ ray _ _,l.trans hs,r,fun g => ?_⟩
  obtain ⟨d,hd,eq⟩ := h g
  exact ⟨d,hd,congrArg ((tip _ _).app _ ·) eq.symm,congrArg ((ray _ _).app _ ·) eq.symm⟩

lemma ofColimitFunctor {X : Site k} (x : (obj X).left)
    {Q : Mapping (index x) Spaces.{u} ⟶ Spaces.{u}}
    (hQ : Mot.Filtered.ColimitFunctor _ _ Q) : IsGerm (X := X) x (restrict x ≫ Q) := by
  obtain ⟨e,s,t,h⟩ := hQ
  obtain ⟨L,ls,lt,le⟩ := Frame.make 0 (diagonal _ _) (𝟙 _) Q e s t
  rw [← lt]
  apply ofSection x L ls
  intro g
  obtain ⟨d,hd,a,b⟩ := h g
  refine ⟨d,hd,Frame.vertexExt ?_ ?_ ?_⟩
  · exact congrArg (fun f => f.app _ (Named g)) ls
  · exact (congrArg (fun f => f.app _ (Named g)) lt).trans a.symm
  · exact (congrArg (fun f => f.app _ (Named g)) le).trans b.symm
end Stalk
end GeoVolumeTwo.MOT03

namespace GeoVolumeTwo.MOT03
open Mot MotSite Mot.Motivic Mot.Relations SSet SSet.HomotopyCategory
open MotMappingCore MotMappingCore.Pointwise Mot.MappingCore
open MotMappingPointwise hiding Span Universal
open Mot.MappingUniversal Pointwise.Comparison
namespace Adjoint
open MotCompact.Sections MotCompact.Reflect MotMappingPointwise.Border
open CartesianMonoidalCategory
variable {C D J : SSet.{u+1}}

def Mate (R : D ⟶ C) (x : Vertex C) (b y : Vertex D) (s : Vertex (Arr C)) : Prop :=
  ∃ (e : mappingSpace b y ⟶ mappingSpace x (R.app _ y)) (a : mappingSpace b y ⟶ Tri C),
    Mot.WeakEquivalence e ∧ a ≫ edgeRestriction C 2 = SSet.const s ∧
    a ≫ edgeRestriction C 0 = forgetEndpoints _ _ ≫ act R ∧
    a ≫ edgeRestriction C 1 = e ≫ forgetEndpoints _ _

variable [C.Quasicategory] [D.Quasicategory]
lemma sections (R : D ⟶ C) (f : J ⟶ C) (g : J ⟶ D) (y : Vertex D)
    (s : J ⟶ Arr C) (hs : s ≫ src C = f) (ht : s ≫ tgt C = g ≫ R)
    (hw : ∀ j : Vertex J, Mate R (f.app _ j) (g.app _ j) y (s.app _ j))
    (v : Vertex (Arr (Mapping J C)))
    (hv : ∀ T : SSet.{u+1}, swap (SSet.const (X := T) v) = fst _ _ ≫ s) :
    ∃ (e : Maps y g ⟶ Maps (R.app _ y) f) (b : Maps y g ⟶ Tri (Mapping J C)),
      Mot.WeakEquivalence e ∧ b ≫ edgeRestriction _ 2 = SSet.const v ∧
      b ≫ edgeRestriction _ 0 = forgetEndpoints _ _ ≫ act ((ihom J).map R) ∧
      b ≫ edgeRestriction _ 1 = e ≫ forgetEndpoints _ _ := by
  have ends : (arrow y g ≫ act R) ≫ src C = over y g ≫ g ≫ R ∧
      (arrow y g ≫ act R) ≫ tgt C = SSet.const (R.app _ y) := by
    have h := endsOf (𝟙 (Out y g))
    simp only [Category.id_comp,comp_const] at h
    rw [src,tgt,ev,ev]
    exact ⟨(congrArg (· ≫ R) h.1).trans (Category.assoc _ _ _),
      (congrArg (· ≫ R) h.2).trans (SSet.const_comp _ _)⟩
  obtain ⟨u,l,r⟩ := Comparison.compose (over y g ≫ s) (arrow y g ≫ act R)
    (by rw [Category.assoc,ht,ends.1])
  let q : Out y g ⟶ Out (R.app _ y) f := pack (over y g) (u ≫ edgeRestriction _ 1)
    (by rw [(faceEnds u).1,l,Category.assoc,hs])
    (by rw [(faceEnds u).2.1,r,comp_const,ends.2])
  have hq : q ≫ over _ _ = over y g := rfl
  have hu : u ≫ edgeRestriction C 1 = q ≫ arrow _ _ := rfl
  have test : MotCompact.Forward.RelativeTest q (over y g) (over _ _) := by
    apply fiberTestOfWeak
    intro j
    obtain ⟨p,a,hp,a2,a0,a1⟩ := hw j
    let i := MotCompact.Sections.incl y g j
    obtain ⟨d,hd⟩ := liftFiber _ f j (i ≫ q) (by rw [Category.assoc,hq]; rfl)
    refine ⟨d,hd.symm,weakRelated (b := p) ?_ hp⟩
    apply same (i ≫ u) a _ a1
    · rw [Category.assoc,r,← Category.assoc,a0]; rfl
    · rw [Category.assoc,l,← Category.assoc,show i ≫ over y g = SSet.const j from rfl,SSet.const_comp,a2]
    · rw [Category.assoc,hu,← Category.assoc,← hd]; rfl
  let z := unroll y g (𝟙 _)
  obtain ⟨e,ke⟩ := roll _ f (z ≫ q) (by rw [Category.assoc,hq]; rfl)
  obtain ⟨b,kb⟩ := swapTriSurj (z ≫ u)
  refine ⟨e,b,sectionWeak _ _ _ _ q hq test e ?_,swapInj ?_,swapInj ?_,swapInj ?_⟩
  · intro T a
    rw [unrollPre,ke,← Category.assoc]
    unfold z
    rw [← unrollPre,Category.comp_id]
  · rw [swapFace,kb,Category.assoc,l,← Category.assoc,hv]; rfl
  · rw [swapFace,kb,Category.assoc,r,← Category.assoc,swapRight]
    unfold z
    rw [unrollArrow,Category.id_comp]
  · rw [swapFace,kb,Category.assoc,hu,← Category.assoc,← ke,unrollArrow]

open MotCompact.Tests
set_option maxHeartbeats 800000 in
lemma leftPreserves (L : C ⟶ D) (R : D ⟶ C) (η : C ⟶ Arr C)
    (hs : η ≫ src C = 𝟙 _) (ht : η ≫ tgt C = L ≫ R)
    (hw : ∀ x y, Mate R x (L.app _ x) y (η.app _ x))
    (f : J ⟶ C) (c : Vertex (cocones f)) (hc : IsColimit f c) :
    IsColimit (f ≫ L) ((mapCocone f L).app _ c) := by
  obtain ⟨E,es,et,ed,ev'⟩ := extendUnit η hs ht f
  let w := SSet.const (X := pt) c.val.2 ≫ act E
  let d := (mapCocone f L).app (Opposite.op ⦋0⦌) c
  have top : MappingUniversal.Square.tri w 1 ≫ edgeRestriction _ 0 =
      SSet.const (η.app _ (apex f c)) ≫ act (diagonal J C) := by
    rw [MappingUniversal.Square.top]
    unfold w
    rw [tgt,ev,show SSet.const (X := pt) c.val.2 ≫ evalAt _ 1 1 = _ from barT f c pt,
      ← SSet.const_comp (apex f c),Category.assoc,ed,← Category.assoc,SSet.const_comp]
  have left : MappingUniversal.Square.tri w 1 ≫ edgeRestriction _ 2 = SSet.const c.val.2 := by
    rw [MappingUniversal.Square.left]
    unfold w
    rw [Category.assoc,act,act,← Functor.map_comp,es,CategoryTheory.Functor.map_id,Category.comp_id]
  have bottom : MappingUniversal.Square.tri w 0 ≫ edgeRestriction _ 2 =
      SSet.const (E.app _ (Named f)) := by
    rw [MappingUniversal.Square.bottom]
    unfold w
    rw [src,ev,show SSet.const (X := pt) c.val.2 ≫ evalAt _ 1 0 = _ from barS f c pt,SSet.const_comp]
  have right : MappingUniversal.Square.tri w 0 ≫ edgeRestriction _ 0 =
      SSet.const d.val.2 ≫ act ((ihom J).map R) := by
    rw [MappingUniversal.Square.right]
    unfold w
    rw [Category.assoc,act,act,← Functor.map_comp,et,Functor.map_comp,Functor.map_comp,
      ← Category.assoc,SSet.const_comp,SSet.const_comp]
    rfl
  apply (bestIff _ _).mpr
  intro y
  obtain ⟨p,a,hp,a2,a0,a1⟩ := hw (apex f c) y
  obtain ⟨q,b,hq,b2,b0,b1⟩ := sections R f (f ≫ L) y (f ≫ η)
    (by rw [Category.assoc,hs,Category.comp_id]) (by rw [Category.assoc,ht,Category.assoc])
    (fun j => hw _ _) _ ev'
  obtain ⟨m,u,hm,u2,u0,u1⟩ := (bestIff _ _).mp hc (R.app _ y)
  obtain ⟨e,v,v2,v0,v1⟩ := solve (f ≫ L) d y
  refine ⟨e,v,?_,v2,v0,v1⟩
  obtain ⟨t,t0,t1,t2⟩ := paste (a ≫ (ihom Δ[2]).map (diagonal J C)) (p ≫ u)
    (toUnit _ ≫ MappingUniversal.Square.tri w 1)
    (by rw [facePost,a1,Category.assoc,Category.assoc p,u0])
    (by rw [facePost,a2,Category.assoc,top,← Category.assoc,comp_const])
    (by rw [Category.assoc,u2,comp_const,Category.assoc,left,comp_const])
  obtain ⟨z,z0,z1,z2⟩ := paste (v ≫ (ihom Δ[2]).map ((ihom J).map R)) (e ≫ b)
    (toUnit _ ≫ MappingUniversal.Square.tri w 0)
    (by rw [facePost,v1,Category.assoc,Category.assoc e,b0])
    (by rw [facePost,v2,Category.assoc,right,← Category.assoc,comp_const])
    (by rw [Category.assoc,b2,comp_const,Category.assoc,bottom,comp_const])
  rw [← weak,← cancelRight e q ((weak _).mpr hq),weak]
  apply weakRelated (b := p ≫ m) _ ((weak _).mp ((cancelLeft _ _ ((weak _).mpr hp)).mpr
    ((weak _).mpr hm)))
  have ht1 : t ≫ edgeRestriction _ 1 = (p ≫ m) ≫ forgetEndpoints (Named f) ((diagonal J C).app _ (R.app _ y)) := by
    rw [t1,Category.assoc,u1,Category.assoc]
  have ht0 : t ≫ edgeRestriction _ 0 = forgetEndpoints (L.app _ (apex f c)) y ≫ act (R ≫ diagonal J C) := by
    rw [t0,facePost,a0,Category.assoc,act,act,act,Functor.map_comp]
  have hz0 : z ≫ edgeRestriction _ 0 = forgetEndpoints (L.app _ (apex f c)) y ≫ act (R ≫ diagonal J C) := by
    rw [z0,facePost,v0,Category.assoc,act,act,act,← Functor.map_comp,diagNat]; rfl
  refine same z t ?_ ht1 (hz0.trans ht0.symm) ?_
  · exact z1.trans (by rw [Category.assoc,b1]; rfl)
  · exact z2.trans ((show (toUnit _ ≫ MappingUniversal.Square.tri w 0) ≫ edgeRestriction _ 1 =
        (toUnit _ ≫ MappingUniversal.Square.tri w 1) ≫ edgeRestriction _ 1 by
          rw [Category.assoc,Category.assoc,MappingUniversal.Square.seam]).trans t2.symm)

lemma preservesColimits (Q : Mapping J C ⟶ C) (hQ : Mot.Filtered.ColimitFunctor _ _ Q) :
    Preserves.{u+1,u} Q := by
  have : (Mapping J C).Quasicategory := exponentials.2 _ _
  obtain ⟨η,s,t,h⟩ := hQ
  have hu : ∀ x y, Mate (diagonal J C) x (Q.app _ x) y (η.app _ x) := by
    intro x y
    obtain ⟨g,rfl⟩ := namedSurjective x
    obtain ⟨c,hc,a,b⟩ := h g
    rw [← a,← b]
    exact (bestIff g c).mp hc y
  intro I _ f c hc
  exact ⟨_,⟨rfl,rfl⟩,leftPreserves Q _ η s t hu f c hc⟩
end Adjoint

namespace Stalk
open MotCoherentGenerators (index restrict)
variable {k : Type u} [Field k]

lemma preservingGerm {X : Site k} (x : (obj X).left) :
    ∃ G : P k ⟶ Spaces.{u}, IsGerm (X := X) x G ∧ Preserves.{u+1,u} G := by
  have : Spaces.{u}.Quasicategory := spaces.1
  have hs := MotCoherentGenerators.indexSmall (X := X) x
  obtain ⟨Q,hQ⟩ := colimitFunctor hs
  exact ⟨_,ofColimitFunctor x hQ,compositePreserves _ _ (restrictPreserves hs _)
    (Adjoint.preservesColimits Q hQ)⟩

lemma bijective {C : SSet.{u+1}} [C.Quasicategory] {x y z : Vertex C} (i : Edge x y)
    (h : Orthogonal i.edge z) :
    Function.Bijective (fun f : mk y ⟶ mk z => homMk i ≫ f) := by
  apply MotCompact.precomposeBijective i (Named (SSet.yonedaEquiv.symm i.edge))
    (by rw [MotCompact.simplexNamed,Equiv.apply_symm_apply])
  unfold Orthogonal CellTests.Orthogonal at h
  rw [i.src_eq,i.tgt_eq] at h
  obtain ⟨p,⟨t,h₂,h₀,h₁⟩,hp⟩ := h
  exact ⟨p,t,hp,h₂,h₀,h₁⟩

theorem unitInverted (M : Model k) (η : P k ⟶ Arr (P k))
    (s : η ≫ src _ = 𝟙 _) (t : η ≫ tgt _ = M.nis.L ≫ M.nis.R)
    (h : ∀ z y, Local (maps M.empty ∪ maps M.squares) y → Orthogonal (component η z) y)
    (z : Vertex (P k)) : Inverts {component η z} M.nis.L := by
  have : (P k).Quasicategory := M.ambient.1.1.choose_spec.1
  exact Reflection.unitInvertedOfBijective M.nis.full η s t h bijective z

theorem nisnevichOfTests (M : Model k)
    (ht : ∀ (X : Site k) (x : (obj X).left) (G : P k ⟶ Spaces.{u}),
      IsGerm (X := X) x G → Preserves.{u+1,u} G → TestsAt M G)
    (hd : ∀ G : ∀ X : Site k, (obj X).left → (P k ⟶ Spaces.{u}),
      (∀ X x, IsGerm (X := X) x (G X x)) → Detects M G) : Nisnevich M := by
  have : (P k).Quasicategory := M.ambient.1.1.choose_spec.1
  choose G hg hp using fun (X : Site k) (x : (obj X).left) => preservingGerm (X := X) x
  exact criterion M G hg hp (fun X x => ht X x _ (hg X x) (hp X x)) (hd G hg) bijective

/-- Identify the image cocones of the two generators with the canonical
cocones used in the localization criterion. -/
lemma testsOfColimitFunctor (M : Model k) {X : Site k} (x : (obj X).left)
    (Q : Mapping (index x) Spaces.{u} ⟶ Spaces.{u}) (hQ : Mot.Filtered.ColimitFunctor _ _ Q) :
    TestsAt M (restrict x ≫ Q) := by
  obtain ⟨he, hs⟩ := MotCoherentGenerators.generators k M X x Q hQ
  exact ⟨fun f d h => (imageCocone_iff f _ d).mp (he f d h),
    fun f d h => (imageCocone_iff f _ d).mp (hs f d h)⟩

/-- Choose the colimit functors once, so the generator computations and
detection concern the same action on arrows at every marked point. -/
theorem nisnevichOfDetection (hd : MotCoherentDetection.Expected.detection.{u})
    (M : Model k) : Nisnevich M := by
  have : (P k).Quasicategory := M.ambient.1.1.choose_spec.1
  have : Spaces.{u}.Quasicategory := spaces.1
  choose Q hQ using fun (X : Site k) (x : (obj X).left) =>
    colimitFunctor (MotCoherentGenerators.indexSmall (X := X) x)
  let G := fun (X : Site k) (x : (obj X).left) => restrict x ≫ Q X x
  refine criterion M G (fun X x => ofColimitFunctor x (hQ X x)) ?_
    (fun X x => testsOfColimitFunctor M x (Q X x) (hQ X x)) (hd k M Q hQ) bijective
  intro X x
  exact compositePreserves (restrict x) (Q X x)
    (restrictPreserves (MotCoherentGenerators.indexSmall (X := X) x) _)
    (Adjoint.preservesColimits (Q X x) (hQ X x))
end Stalk

theorem constructionOfNisnevich (h : Mot.Pointed.Expected.construction.{u})
    (hn : ∀ (k : Type u) [Field k] (M : Model k), Mot.Pointed.Construction M → Nisnevich M) :
    Expected.construction.{u} := by
  intro k _
  obtain ⟨M,⟨p⟩⟩ := h k
  exact ⟨M,⟨p⟩,M.line.generated.1,hn k M p,pointedQuotient M p⟩

/-- Nisnevich localization and the pointed projective-line cofiber for
the model supplied by the pointed construction. -/
theorem construction_conditional
    (hd : MotCoherentDetection.Expected.detection.{u})
    (hp : Mot.Pointed.Expected.construction.{u}) : Expected.construction.{u} := by
  apply constructionOfNisnevich hp
  intro k _ M _
  exact Stalk.nisnevichOfDetection hd M

end GeoVolumeTwo.MOT03

universe v8_closure_5cd7dcb8c3199df6_u0
theorem _root_.«GeoVolumeTwo».«MOT03».«construction» : _root_.«GeoVolumeTwo».«MOT03».«Expected».«construction».{v8_closure_5cd7dcb8c3199df6_u0} :=
  @_root_.«GeoVolumeTwo».«MOT03».«construction_conditional».{v8_closure_5cd7dcb8c3199df6_u0} (@_root_.«GeoVolumeTwo».«MotCoherentDetection».«detection».{v8_closure_5cd7dcb8c3199df6_u0}) (@_root_.«GeoVolumeTwo».«MotPointed».«construction».{v8_closure_5cd7dcb8c3199df6_u0})
