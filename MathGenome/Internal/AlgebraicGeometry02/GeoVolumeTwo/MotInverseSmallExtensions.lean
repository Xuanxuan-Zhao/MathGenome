import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotInverseSmallExtensions
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotInverseCategoryDecoder
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotInverseDiagramSquares
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingUniversal
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCategoriesQuasi
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaDescent
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaAssembly
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaRelativeStep
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotInverseCategoryDecoder
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotInverseSmallExtensions
open Mot MotKan MotMappingCore SSet HomotopicalAlgebra
variable {A B C E : SSet.{u}}

lemma square {f : A ⟶ C} {p : E ⟶ C} (a : B ⟶ fiberProduct f p) :
    (a ≫ first _ _) ≫ f = (a ≫ second _ _) ≫ p := by
  ext n x
  exact (a.app n x).property

/-- Transfer boundary fillers through a weak equivalence on the base
of a Kan fibration. The homotopy supplied by the weak equivalence
is lifted relative to the entire prescribed boundary. -/
lemma pullAlongWeak [A.KanComplex] [B.KanComplex] (e : A ⟶ B)
    (he : Mot.WeakEquivalence e) (f : B ⟶ C) (p : E ⟶ C) [Fibration p]
    (h : Contractible (fiberProduct f p)) :
    Contractible (fiberProduct (e ≫ f) p) := by
  intro n a
  let x := a ≫ first _ _
  let y := a ≫ second _ _
  have w : (x ≫ e) ≫ f = y ≫ p := by rw [Category.assoc]; exact square a
  obtain ⟨b,hb⟩ := h n (pairOver (x ≫ e) y w)
  have bx : ∂Δ[n].ι ≫ b ≫ first _ _ = x ≫ e := by rw [← Category.assoc,hb]; rfl
  have by' : ∂Δ[n].ι ≫ b ≫ second _ _ = y := by rw [← Category.assoc,hb]; rfl
  obtain ⟨d,H,hd,h₀,h₁,hH⟩ := (homotopyTest e).mpr he n x (b ≫ first _ _)
    (fst _ _ ≫ x ≫ e) rfl bx.symm
  obtain ⟨K,_,hk,k⟩ := prism (SSet.boundary n) p 1 (b ≫ second _ _)
    (fst _ _ ≫ y) (H ≫ f)
    (by change _ = ι₁ ≫ H ≫ f
        rw [← Category.assoc,h₁,square])
    (by rw [← Category.assoc _ H,hH,Category.assoc _ y,← w]; simp only [Category.assoc])
    by'.symm
  have u : d ≫ e ≫ f = (ι₀ ≫ K) ≫ p := by
    rw [Category.assoc,k,← Category.assoc _ H,h₀,Category.assoc]
  refine ⟨pairOver d (ι₀ ≫ K) u, over_ext hd ?_⟩
  change ∂Δ[n].ι ≫ ι₀ ≫ K = y
  rw [← ι₀_comp_assoc,hk]
  rfl

lemma pathsAlongWeak [A.KanComplex] [B.KanComplex] [C.KanComplex]
    (e : A ⟶ B) (he : Mot.WeakEquivalence e) (f g : B ⟶ C)
    (h : Contractible (paths f g)) : Contractible (paths (e ≫ f) (e ≫ g)) := by
  have := endsFibration C
  exact pullAlongWeak e he (ends f g) _ h

/-- Contractibility is unchanged by a homotopy of the classifying map.
First transport the boundary, then transport the filling back relative to it. -/
lemma pullAlongHomotopy (f g : A ⟶ C) (p : E ⟶ C) [Fibration p]
    (H : A ⊗ Δ[1] ⟶ C) (s : ι₀ ≫ H = f) (t : ι₁ ≫ H = g)
    (h : Contractible (fiberProduct g p)) : Contractible (fiberProduct f p) := by
  intro n a
  let x := a ≫ first _ _
  let y := a ≫ second _ _
  obtain ⟨L,l,w⟩ := MotKan.transport p _ 0 y ((x ▷ _) ≫ H)
    (by change _ = ι₀ ≫ (x ▷ _) ≫ H
        rw [ι₀_comp_assoc,s]; exact (square a).symm)
  have ww : x ≫ g = (ι₁ ≫ L) ≫ p := by rw [Category.assoc _ L,w,ι₁_comp_assoc,t]
  obtain ⟨b,hb⟩ := h n (pairOver x (ι₁ ≫ L) ww)
  let d := b ≫ first _ _
  have bx : ∂Δ[n].ι ≫ d = x := by unfold d; rw [← Category.assoc,hb]; rfl
  obtain ⟨K,_,hk,k⟩ := prism (SSet.boundary n) p 1 (b ≫ second _ _) L ((d ▷ _) ≫ H)
    (by change _ = ι₁ ≫ (d ▷ _) ≫ H
        rw [ι₁_comp_assoc,t]; exact (square b).symm)
    (by rw [w,← Category.assoc,← comp_whiskerRight,bx])
    (by rw [← Category.assoc,hb]; rfl)
  have u : d ≫ f = (ι₀ ≫ K) ≫ p := by rw [Category.assoc _ K,k,ι₀_comp_assoc,s]
  refine ⟨pairOver d (ι₀ ≫ K) u, over_ext bx ?_⟩
  change ∂Δ[n].ι ≫ ι₀ ≫ K = y
  rw [← ι₀_comp_assoc,hk]
  exact l

lemma fiberComparison [A.KanComplex] [B.KanComplex] [C.KanComplex]
    (e : A ⟶ B) (he : Mot.WeakEquivalence e) (r : A ⟶ C) (q : B ⟶ C)
    (H : A ⊗ Δ[1] ⟶ C) (s : ι₀ ≫ H = r) (t : ι₁ ≫ H = e ≫ q)
    (z : Vertex C) (h : Contractible (paths q (SSet.const z))) :
    Contractible (paths r (SSet.const z)) := by
  have := endsFibration C
  have k := pathsAlongWeak e he q (SSet.const z) h
  rw [comp_const] at k
  apply pullAlongHomotopy (ends r (SSet.const z)) (ends (e ≫ q) (SSet.const z))
    _ (ends H (SSet.const z)) _ _ k
  · apply CartesianMonoidalCategory.hom_ext
    · exact s
    · exact comp_const (ι₀ : A ⟶ A ⊗ Δ[1]) z
  · apply CartesianMonoidalCategory.hom_ext
    · exact t
    · exact comp_const (ι₁ : A ⟶ A ⊗ Δ[1]) z

open Mot.MappingUniversal MotMappingCore.Pointwise MotMappingCore.Pointwise.Comparison

/-- Fill a prism of composition triangles with prescribed end triangles.
Its diagonal is a homotopy through maps with the same endpoints. -/
lemma compareTriangles [C.Quasicategory] {x y : Vertex C}
    (r q : A ⟶ mappingSpace x y) (a b : A ⟶ Mapping Δ[2] C)
    (h₂ : a ≫ edgeRestriction C 2 = b ≫ edgeRestriction C 2)
    (h₀ : a ≫ edgeRestriction C 0 = b ≫ edgeRestriction C 0)
    (ha : a ≫ edgeRestriction C 1 = r ≫ forgetEndpoints _ _)
    (hb : b ≫ edgeRestriction C 1 = q ≫ forgetEndpoints _ _) :
    ∃ H : A ⊗ Δ[1] ⟶ mappingSpace x y, ι₀ ≫ H = r ∧ ι₁ ≫ H = q := by
  have hm : Mono (A ◁ ∂Δ[1].ι) := by
    rw [NatTrans.mono_iff_mono_app]
    intro m
    rw [mono_iff_injective]
    intro x y e
    have h := congrArg Prod.fst e
    have k := congrArg Prod.snd e
    exact Prod.ext h (Subtype.ext k)
  have aux (i : Fin 3) (h : a ≫ edgeRestriction C i = b ≫ edgeRestriction C i) :
      both a b ≫ edgeRestriction C i = (A ◁ ∂Δ[1].ι) ≫ fst _ Δ[1] ≫ a ≫ edgeRestriction C i :=
    both_ext rfl h.symm
  obtain ⟨z,u,v,w⟩ := liftSpine (A ◁ ∂Δ[1].ι)
    (fst _ _ ≫ a ≫ edgeRestriction C 2) (fst _ _ ≫ a ≫ edgeRestriction C 0)
    (both a b) (by rw [Category.assoc (fst _ _),Category.assoc (fst _ _),(faceEnds a).2.2]) (aux 2 h₂) (aux 0 h₀)
  obtain ⟨s,t,_⟩ := faceEnds z
  rw [u,Category.assoc (fst _ _),← (faceEnds a).1,ha,(MappingUniversal.mem r).1,comp_const] at s
  rw [v,Category.assoc (fst _ _),← (faceEnds a).2.1,ha,(MappingUniversal.mem r).2,comp_const] at t
  refine ⟨restrictTo _ s t,mapExt ?_,mapExt ?_⟩
  · change ι₀ ≫ z ≫ edgeRestriction C 1 = _
    have e : ι₀ ≫ z = a := congrArg (ins A 0 ≫ ·) w
    rw [← Category.assoc,e,ha]
  · change ι₁ ≫ z ≫ edgeRestriction C 1 = _
    have e : ι₁ ≫ z = b := congrArg (ins A 1 ≫ ·) w
    rw [← Category.assoc,e,hb]

open Mot.Relations

theorem restrictionFiber [C.Quasicategory] (i : Arrow C) (G : Vertex C)
    (r q : mappingSpace (C.δ 0 i) G ⟶ mappingSpace (C.δ 1 i) G)
    (hr : Restriction i G r) (hq : Restriction i G q)
    (F : Vertex (mappingSpace (C.δ 1 i) G))
    (h : Contractible (paths q (SSet.const F))) :
    Contractible (paths r (SSet.const F)) := by
  obtain ⟨a,a₂,a₀,a₁⟩ := hr
  obtain ⟨b,b₂,b₀,b₁⟩ := hq
  obtain ⟨H,s,t⟩ := compareTriangles r q a b (a₂.trans b₂.symm) (a₀.trans b₀.symm) a₁ b₁
  have := mappingKan (C.δ 1 i) G
  have := endsFibration (mappingSpace (C.δ 1 i) G)
  refine pullAlongHomotopy (ends r (SSet.const F)) (ends q (SSet.const F))
    _ (ends H (SSet.const F)) ?_ ?_ h
  · exact CartesianMonoidalCategory.hom_ext _ _ s
      (comp_const (ι₀ : mappingSpace (C.δ 0 i) G ⟶ _ ⊗ Δ[1]) F)
  · exact CartesianMonoidalCategory.hom_ext _ _ t
      (comp_const (ι₁ : mappingSpace (C.δ 0 i) G ⟶ _ ⊗ Δ[1]) F)

variable {J : SSet.{u}}

/-- Reduce a fiber calculation out of a colimit to the space of coherent
cocones with fixed target. Compatibility is tested on the actual comparison
triangles, so it can be proved by evaluation at vertices of the diagram. -/
lemma colimitFiber [C.Quasicategory] [B.KanComplex] (d : J ⟶ C)
    (c : Vertex (cocones d)) (hc : IsColimit d c) (G : Vertex C)
    (r : mappingSpace (apex d c) G ⟶ B) (z : Vertex B)
    (reduce : ∀ (e : mappingSpace (apex d c) G ⟶
          mappingSpace (Named d) ((diagonal J C).app _ G))
        (a : mappingSpace (apex d c) G ⟶ Mapping Δ[2] (Mapping J C)),
      a ≫ edgeRestriction _ 2 = SSet.const c.val.2 →
      a ≫ edgeRestriction _ 0 = forgetEndpoints _ _ ≫ (ihom Δ[1]).map (diagonal J C) →
      a ≫ edgeRestriction _ 1 = e ≫ forgetEndpoints _ _ →
      ∃ (q : mappingSpace (Named d) ((diagonal J C).app _ G) ⟶ B)
        (H : mappingSpace (apex d c) G ⊗ Δ[1] ⟶ B),
        ι₀ ≫ H = r ∧ ι₁ ≫ H = e ≫ q ∧ Contractible (paths q (SSet.const z))) :
    Contractible (paths r (SSet.const z)) := by
  obtain ⟨e,a,he,s,t,k⟩ := (MotMapping.universalMaps d G).1 c hc
  obtain ⟨q,H,u,v,w⟩ := reduce e a s t k
  have := mappingKan (apex d c) G
  have := mappingKan (Named d) ((diagonal J C).app _ G)
  exact fiberComparison e he r q H u v z w

/-- For a fibration, a boundary filling test in a single strict fiber
suffices for contractibility of the corresponding homotopy fiber. -/
lemma fiberOfStrict [B.KanComplex] (p : A ⟶ B) [Fibration p] (b : Vertex B)
    (h : ∀ n : ℕ, ∀ a : (∂Δ[n] : SSet) ⟶ A, a ≫ p = SSet.const b →
      ∃ d : Δ[n] ⟶ A, ∂Δ[n].ι ≫ d = a ∧ d ≫ p = SSet.const b) :
    Contractible (paths p (SSet.const b)) := by
  intro n a
  let x := a ≫ first _ _
  let H := (β_ _ _).hom ≫ uncurry (a ≫ second _ _)
  have s : ι₀ ≫ H = x ≫ p := (condition a).1
  have t : ι₁ ≫ H = SSet.const b := (condition a).2.trans (comp_const _ _)
  obtain ⟨L,l,w⟩ := MotKan.transport p _ 0 x H s.symm
  obtain ⟨d,hd,k⟩ := h n (ι₁ ≫ L) (by rw [Category.assoc,w,t])
  obtain ⟨K,u,v⟩ := extendHomotopy ∂Δ[n].ι (SSet.const b) H (t.trans (comp_const _ _).symm)
  obtain ⟨D,_,r,z⟩ := prism (SSet.boundary n) p 1 d L K (k.trans u.symm)
    (w.trans v.symm) hd.symm
  have e : Mot.MappingCore.atEnd 0 Δ[n] ≫ (β_ _ _).hom ≫ K = (ι₀ ≫ D) ≫ p := by
    rw [Category.assoc,z]; rfl
  have j : Mot.MappingCore.atEnd 1 Δ[n] ≫ (β_ _ _).hom ≫ K = (ι₀ ≫ D) ≫ SSet.const b :=
    u.trans (comp_const _ _).symm
  refine ⟨makePath (ι₀ ≫ D) _ ⟨e,j⟩,over_ext ?_ ?_⟩
  · change ∂Δ[n].ι ≫ ι₀ ≫ D = x
    rw [← ι₀_comp_assoc,r]
    exact l
  · change ∂Δ[n].ι ≫ curry ((β_ _ _).hom ≫ K) = a ≫ second _ _
    apply uncurry_injective
    rw [uncurry_natural_left,uncurry_curry]
    apply (cancel_epi (β_ (∂Δ[n] : SSet) Δ[1]).hom).mp
    exact v

lemma familyFibration [B.KanComplex] [C.KanComplex] (f g : A ⊗ B ⟶ C) :
    Fibration (base f g ≫ fst A B) := by
  rw [modelCategoryQuillen.fibration_iff]
  intro _ _ _ hi
  simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n,⟨i⟩⟩ := hi
  refine ⟨fun {a b} sq => ?_⟩
  have hi := anodyneExtensions.horn_ι i
  obtain ⟨y,hy⟩ := extendKan _ hi (a ≫ base f g ≫ snd A B)
  let d := CartesianMonoidalCategory.lift b y
  have hd : Λ[_,i].ι ≫ d = a ≫ base f g :=
    CartesianMonoidalCategory.hom_ext _ _ sq.w.symm hy
  obtain ⟨q,hq,s,t⟩ := pathExtension _ hi (d ≫ f) (d ≫ g) (a ≫ leg f g)
    (by rw [← Category.assoc,hd]; exact (condition a).1)
    (by rw [← Category.assoc,hd]; exact (condition a).2)
  exact ⟨⟨pairOver d q (end_condition.mpr ⟨s,t⟩),over_ext hd hq,rfl⟩⟩

def fixFirst (x : Vertex A) (B : SSet.{u}) : B ⟶ A ⊗ B :=
  CartesianMonoidalCategory.lift (SSet.const x) (𝟙 B)

/-- Specialize a family of equations at the given first coordinate. -/
lemma familyFiber [A.KanComplex] [B.KanComplex] [C.KanComplex]
    (f g : A ⊗ B ⟶ C) (x : Vertex A)
    (h : Contractible (paths (fixFirst x B ≫ f) (fixFirst x B ≫ g))) :
    Contractible (paths (base f g ≫ fst A B) (SSet.const x)) := by
  have := familyFibration f g
  apply fiberOfStrict
  intro n a ha
  let y := a ≫ base f g ≫ snd A B
  have hy : y ≫ fixFirst x B = a ≫ base f g := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc,Category.assoc _ (base f g),ha]
      exact comp_const y x
    · rfl
  have w : y ≫ ends (fixFirst x B ≫ f) (fixFirst x B ≫ g) =
      (a ≫ leg f g) ≫ ends (evalAt C 1 0) (evalAt C 1 1) := by
    apply end_condition.mpr
    rw [← Category.assoc y,← Category.assoc y,hy]
    exact condition a
  obtain ⟨b,hb⟩ := h n (pairOver y (a ≫ leg f g) w)
  let d := b ≫ first _ _
  have hd : ∂Δ[n].ι ≫ d = y := congrArg (· ≫ base (fixFirst x B ≫ f) (fixFirst x B ≫ g)) hb
  have e : (d ≫ fixFirst x B) ≫ ends f g =
      (b ≫ second _ _) ≫ ends (evalAt C 1 0) (evalAt C 1 1) := square b
  refine ⟨pairOver _ _ e,over_ext ?_ ?_,comp_const d x⟩
  · change ∂Δ[n].ι ≫ d ≫ fixFirst x B = _
    rw [← Category.assoc,hd,hy]; rfl
  · exact congrArg (· ≫ leg (fixFirst x B ≫ f) (fixFirst x B ≫ g)) hb

/-- A presentation over A by a family of equations suffices, even if the
projection and the specialized equations are only identified by homotopies. -/
theorem fiberFromEquations [A.KanComplex] [B.KanComplex] [C.KanComplex] [E.KanComplex]
    (r : E ⟶ A) (x : Vertex A) (f g : A ⊗ B ⟶ C)
    (e : E ⟶ paths f g) (he : Mot.WeakEquivalence e)
    (H : E ⊗ Δ[1] ⟶ A) (s : ι₀ ≫ H = r) (t : ι₁ ≫ H = e ≫ base f g ≫ fst A B)
    (p : B ⟶ C) (b : Vertex C)
    (L : B ⊗ Δ[1] ⟶ C ⊗ C)
    (u : ι₀ ≫ L = ends (fixFirst x B ≫ f) (fixFirst x B ≫ g))
    (v : ι₁ ≫ L = ends p (SSet.const b))
    (h : Contractible (paths p (SSet.const b))) :
    Contractible (paths r (SSet.const x)) := by
  have := productKan (A := A) (B := B)
  have := pathsKan f g
  have := endsFibration C
  exact fiberComparison e he r _ H s t x
    (familyFiber f g x (pullAlongHomotopy _ _ _ L u v h))

end GeoVolumeTwo.MotInverseSmallExtensions
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial SSet.modelCategoryQuillen
namespace GeoVolumeTwo.MotInverseSmallExtensions
open Mot MotKan MotMappingCore SSet Mot.MappingUniversal MotMappingCore.Pointwise
  MotMappingCore.Pointwise.Comparison Mot.Relations Mot.MappingCore
variable {A B C T J : SSet.{u}}
open Mot.Inverse

def bit {m : SimplexCategoryᵒᵖ} (z : two.{u}.obj m) : Bool := (z.obj 0).as.down

lemma bitAt {m : SimplexCategoryᵒᵖ} (z : two.{u}.obj m) (i : Fin (m.unop.len+1)) :
    z.obj i = Discrete.mk (ULift.up (bit z)) :=
  congrArg Discrete.mk (Discrete.eq_of_hom (z.map (homOfLE (Fin.zero_le i)))).symm

lemma bitMap {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) (z : two.{u}.obj m) :
    bit (two.map f z) = bit z :=
  congrArg (fun t => t.as.down) (bitAt z (f.unop.toOrderHom 0))

lemma bitConst {m : SimplexCategoryᵒᵖ} (z : two.{u}.obj m) :
    (SSet.const (X := 𝟙_ SSet) (point (bit z))).app m PUnit.unit = z := by
  exact ComposableArrows.ext (fun i => (bitAt z i).symm) (fun _ _ => Subsingleton.elim _ _)

def branches (f : Bool → (T ⟶ C)) : two ⊗ T ⟶ C where
  app m := ↾fun z => (f (bit z.1)).app m z.2
  naturality := by
    intro m n a
    ext z
    change (f (bit (two.map a z.1))).app n (T.map a z.2) = C.map a ((f (bit z.1)).app m z.2)
    rw [bitMap,NatTrans.naturality_apply]

lemma atPoint (f : T ⟶ Mapping J C) (j : Vertex J) :
    f ≫ evaluate C j = fixFirst j T ≫ uncurry f := by
  have h := uncurry_natural_left f (𝟙 (Mapping J C))
  rw [Category.comp_id] at h
  rw [h]; rfl

lemma branchEval (f : Bool → (T ⟶ C)) (i : Bool) :
    curry (branches f) ≫ evaluate C (point i) = f i := by
  rw [atPoint,uncurry_curry]
  ext m t
  change (f (bit ((SSet.const (point i)).app m t))).app m t = _
  have e : bit ((SSet.const (point i)).app m t) = i := rfl
  rw [e]
  rfl

lemma branchRawExt {f g : two ⊗ T ⟶ C}
    (h : ∀ i, fixFirst (point i) T ≫ f = fixFirst (point i) T ≫ g) : f = g := by
  ext m z
  have k : (fixFirst (point (bit z.1)) T).app m z.2 = z :=
    Prod.ext (bitConst z.1) rfl
  have e : f.app m ((fixFirst (point (bit z.1)) T).app m z.2) =
      g.app m ((fixFirst (point (bit z.1)) T).app m z.2) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (h (bit z.1)) m) z.2
  rw [k] at e
  exact e

lemma branchExt {f g : T ⟶ Mapping two C} (h : ∀ i, f ≫ evaluate C (point i) =
    g ≫ evaluate C (point i)) : f = g := by
  apply uncurry_injective
  apply branchRawExt
  intro i
  rw [← atPoint,← atPoint,h]

def mapOn (p : A ⟶ B) (x y : Vertex A) :
    mappingSpace x y ⟶ mappingSpace (p.app _ x) (p.app _ y) :=
  restrictTo (forgetEndpoints _ _ ≫ act p)
    (by rw [ev]; exact ((congrArg (· ≫ p) (MappingUniversal.mem (𝟙 (mappingSpace x y))).1).trans
      (SSet.const_comp _ _)))
    (by rw [ev]; exact ((congrArg (· ≫ p) (MappingUniversal.mem (𝟙 (mappingSpace x y))).2).trans
      (SSet.const_comp _ _)))

lemma mapOn_forget (p : A ⟶ B) (x y : Vertex A) :
    mapOn p x y ≫ forgetEndpoints _ _ = forgetEndpoints _ _ ≫ act p := rfl

def joinArrows (a : Bool → (T ⟶ Arr C)) : T ⟶ Arr (Mapping two C) :=
  curry (curry (branches (fun i => uncurry (a i))))

lemma joinAt (a : Bool → (T ⟶ Arr C)) (i : Bool) :
    joinArrows a ≫ act (evaluate C (point i)) = a i := by
  apply uncurry_injective
  rw [act,uncurry_natural_right,joinArrows,uncurry_curry,branchEval]

lemma arrowExt {a b : T ⟶ Arr (Mapping two C)}
    (h : ∀ i, a ≫ act (evaluate C (point i)) = b ≫ act (evaluate C (point i))) :
    a = b := by
  apply uncurry_injective
  apply branchExt
  intro i
  simpa only [act,uncurry_natural_right] using congrArg uncurry (h i)

section Pair
variable (x y : Vertex (Mapping two C))
abbrev branch (x y : Vertex (Mapping two C)) (i : Bool) :=
  mappingSpace ((evaluate C (point i)).app _ x) ((evaluate C (point i)).app _ y)
abbrev project (i : Bool) : mappingSpace x y ⟶ branch x y i :=
  mapOn (evaluate C (point i)) x y

def joinMaps (a : ∀ i, T ⟶ branch x y i) : T ⟶ mappingSpace x y :=
  restrictTo (joinArrows (fun i => a i ≫ forgetEndpoints _ _))
    (by
      apply branchExt
      intro i
      rw [← ev,joinAt,SSet.const_comp]
      exact (MappingUniversal.mem (a i)).1)
    (by
      apply branchExt
      intro i
      rw [← ev,joinAt,SSet.const_comp]
      exact (MappingUniversal.mem (a i)).2)

lemma joinProject (a : ∀ i, T ⟶ branch x y i) (i : Bool) :
    joinMaps x y a ≫ project x y i = a i := by
  apply mapExt
  rw [Category.assoc,project,mapOn_forget,← Category.assoc]
  exact joinAt (fun j => a j ≫ forgetEndpoints _ _) i

lemma projectExt {a b : T ⟶ mappingSpace x y}
    (h : ∀ i, a ≫ project x y i = b ≫ project x y i) : a = b := by
  apply mapExt
  apply arrowExt
  intro i
  rw [Category.assoc,Category.assoc,← mapOn_forget,← Category.assoc,h,Category.assoc]

def pairMaps : mappingSpace x y ≅ branch x y false ⊗ branch x y true where
  hom := CartesianMonoidalCategory.lift (project x y false) (project x y true)
  inv := joinMaps x y (fun i => match i with
    | false => fst _ _
    | true => snd _ _)
  hom_inv_id := by
    apply projectExt
    intro i
    rw [Category.assoc,joinProject,Category.id_comp]
    cases i <;> rfl
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc,lift_fst,joinProject]; rfl
    · rw [Category.assoc,lift_snd,joinProject]; rfl

end Pair

def decode (x : Vertex (Mapping A B)) : A ⟶ B :=
  (ρ_ _).inv ≫ uncurry (SSet.const (X := 𝟙_ SSet) x)

lemma nameDecode (x : Vertex (Mapping A B)) : Named (decode x) = x := by
  have w : name (decode x) = SSet.const x := by
    unfold name decode
    rw [Iso.hom_inv_id_assoc,curry_uncurry]
  unfold Named
  rw [w]; simp

lemma legName (d : J ⟶ C) (c : Vertex (cocones d)) (j : Vertex J) :
    (act (evaluate C j)).app _ c.val.2 =
    Named (SSet.yonedaEquiv.symm (component (legs d c) j)) := by
  have l : (flip J C 1) (SSet.yonedaEquiv (decode c.val.2)) = legs d c := by
    rw [flip_def,Equiv.symm_apply_apply]; rfl
  have w := eval_flip (legs d c) j
  rw [← l,Equiv.symm_apply_apply,l] at w
  have e : component (legs d c) j = SSet.yonedaEquiv (decode c.val.2 ≫ evaluate C j) :=
    w.symm
  rw [e,Equiv.symm_apply_apply]
  have k : decode ((act (evaluate C j)).app _ c.val.2) = decode c.val.2 ≫ evaluate C j := by
    unfold decode
    rw [← SSet.const_comp,act,uncurry_natural_right,Category.assoc]
  rw [← k,nameDecode]

lemma diagEval (j : Vertex J) (C : SSet.{u}) :
    diagonal J C ≫ evaluate C j = 𝟙 _ := by
  rw [atPoint,diagonal,uncurry_curry]; rfl

lemma namedEval (d : J ⟶ C) (j : Vertex J) :
    (evaluate C j).app _ (Named d) = d.app _ j := by
  have e : SSet.const (X := 𝟙_ SSet) (Named d) ≫ evaluate C j = SSet.const (d.app _ j) := by
    rw [atPoint,constName,name,uncurry_natural_left,uncurry_curry]
    change SSet.const j ≫ d = _
    rw [SSet.const_comp]
  rw [SSet.const_comp] at e
  simpa using ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) PUnit.unit

abbrev CoconeMaps (d : J ⟶ C) (G : Vertex C) :=
  mappingSpace (Named d) ((diagonal J C).app _ G)

def Precomp {x y G : Vertex C} (i : Arrow C)
    (p : mappingSpace y G ⟶ mappingSpace x G) : Prop :=
  ∃ a : mappingSpace y G ⟶ Tri C,
    a ≫ edgeRestriction C 2 = SSet.const (Named (SSet.yonedaEquiv.symm i)) ∧
    a ≫ edgeRestriction C 0 = forgetEndpoints _ _ ∧
    a ≫ edgeRestriction C 1 = p ≫ forgetEndpoints _ _

def Compared (d : J ⟶ C) (c : Vertex (cocones d)) (G : Vertex C)
    (e : mappingSpace (apex d c) G ⟶ CoconeMaps d G) : Prop :=
  ∃ a : mappingSpace (apex d c) G ⟶ Tri (Mapping J C),
    a ≫ edgeRestriction _ 2 = SSet.const c.val.2 ∧
    a ≫ edgeRestriction _ 0 = forgetEndpoints _ _ ≫ act (diagonal J C) ∧
    a ≫ edgeRestriction _ 1 = e ≫ forgetEndpoints _ _

lemma projectComparison {d : J ⟶ C} {c : Vertex (cocones d)} {G : Vertex C}
    {e : mappingSpace (apex d c) G ⟶ CoconeMaps d G} (h : Compared d c G e)
    (j : Vertex J) {x : Vertex C} (p : CoconeMaps d G ⟶ mappingSpace x G)
    (hp : p ≫ forgetEndpoints _ _ = forgetEndpoints _ _ ≫ act (evaluate C j)) :
    Precomp (component (legs d c) j) (e ≫ p) := by
  obtain ⟨a,s,t,w⟩ := h
  have nat (i : Fin 3) : (a ≫ (ihom Δ[2]).map (evaluate C j)) ≫ edgeRestriction C i =
      (a ≫ edgeRestriction _ i) ≫ act (evaluate C j) := by
    rw [Category.assoc,Category.assoc]
    exact congrArg (a ≫ ·) ((pre (stdSimplex.map (SimplexCategory.δ i))).naturality _)
  refine ⟨_, (nat 2).trans ?_, (nat 0).trans ?_, (nat 1).trans ?_⟩
  · rw [s,SSet.const_comp,legName]
  · rw [t,Category.assoc,act,act,← Functor.map_comp,diagEval,(ihom Δ[1]).map_id,Category.comp_id]
  · rw [w,Category.assoc,Category.assoc,hp]

lemma diagApply (j : Vertex J) (G : Vertex C) :
    (evaluate C j).app _ ((diagonal J C).app _ G) = G := by
  rw [diagonalNamed,namedEval]; simp

lemma constInj {x y : Vertex C} (e : SSet.const (X := 𝟙_ SSet) x = SSet.const y) : x = y := by
  simpa using ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) PUnit.unit

lemma componentEnds (d : J ⟶ C) (c : Vertex (cocones d)) (j : Vertex J) :
    C.δ 1 (component (legs d c) j) = d.app _ j ∧
    C.δ 0 (component (legs d c) j) = apex d c := by
  have e (i : Fin 2) : C.δ i (component (legs d c) j) =
      (evalAt C 1 i.rev).app _ ((act (evaluate C j)).app _ c.val.2) := by
    rw [legName]
    change _ = (evaluate C (stdSimplex.obj₀Equiv.symm i.rev)).app _ (Named _)
    rw [namedEval]
    have qi : stdSimplex.obj₀Equiv.symm i.rev = (stdSimplex.objEquiv.symm (SimplexCategory.δ i) : (Δ[1] : SSet.{u}) _⦋0⦌) := by
      apply stdSimplex.ext
      intro k
      fin_cases k; fin_cases i <;> rfl
    rw [qi]; rfl
  obtain ⟨s,t⟩ := barEnds c (𝟙_ SSet)
  have a := ev (SSet.const (X := 𝟙_ SSet) (bar c)) (evaluate C j) 0
  have b := ev (SSet.const (X := 𝟙_ SSet) (bar c)) (evaluate C j) 1
  rw [s] at a
  rw [t] at b
  simp only [SSet.const_comp] at a b
  rw [e,e]
  constructor
  · exact (constInj a).trans (namedEval d j)
  · exact (constInj b).trans (diagApply j (apex d c))

lemma pairIsoAt (x y : Vertex (Mapping two C)) (a b g h : Vertex C)
    (ha : (evaluate C (point false)).app _ x = a)
    (hb : (evaluate C (point true)).app _ x = b)
    (hg : (evaluate C (point false)).app _ y = g)
    (hh : (evaluate C (point true)).app _ y = h) :
    ∃ i : mappingSpace x y ≅ mappingSpace a g ⊗ mappingSpace b h,
      (i.hom ≫ fst _ _) ≫ forgetEndpoints _ _ =
        forgetEndpoints _ _ ≫ act (evaluate C (point false)) ∧
      (i.hom ≫ snd _ _) ≫ forgetEndpoints _ _ =
        forgetEndpoints _ _ ≫ act (evaluate C (point true)) := by
  subst a b g h
  exact ⟨pairMaps x y,rfl,rfl⟩

/-- Mapping out of the chosen coproduct, with the two actual families
of restriction triangles retained. -/
theorem coproductComparison [C.Quasicategory] {a b z : Vertex C}
    (d : two ⟶ C) (c : Vertex (cocones d)) (hc : IsColimit d c)
    (l : Edge a z) (r : Edge b z)
    (hl : component (legs d c) (point false) = l.edge)
    (hr : component (legs d c) (point true) = r.edge) (G : Vertex C) :
    ∃ e : mappingSpace z G ⟶ mappingSpace a G ⊗ mappingSpace b G,
      Mot.WeakEquivalence e ∧ Precomp l.edge (e ≫ fst _ _) ∧ Precomp r.edge (e ≫ snd _ _) := by
  obtain ⟨ha,hz⟩ := componentEnds d c (point false)
  have hb := (componentEnds d c (point true)).1
  rw [hl,l.src_eq] at ha
  rw [hl,l.tgt_eq] at hz
  rw [hr,r.src_eq] at hb
  subst z
  obtain ⟨e,t,w,p,q,s⟩ := (MotMapping.universalMaps d G).1 c hc
  have h : Compared d c G e := ⟨t,p,q,s⟩
  obtain ⟨i,u,v⟩ := pairIsoAt (Named d) ((diagonal two C).app _ G) a b G G
    ((namedEval d _).trans ha.symm) ((namedEval d _).trans hb.symm)
    (diagApply _ _) (diagApply _ _)
  refine ⟨e ≫ i.hom,weakPostIso w i,?_,?_⟩
  · rw [Category.assoc,← hl]
    exact projectComparison h _ _ u
  · rw [Category.assoc,← hr]
    exact projectComparison h _ _ v
open CategoryTheory.Limits
variable {D : SSet.{u}}

lemma mappingPullback {i : A ⟶ B} {j : A ⟶ C} {p : B ⟶ D} {q : C ⟶ D}
    (pb : IsPullback i j p q) {x y : Vertex A} {a b : Vertex B} {c d : Vertex C}
    {v w : Vertex D}
    (l : mappingSpace x y ⟶ mappingSpace a b)
    (r : mappingSpace x y ⟶ mappingSpace c d)
    (s : mappingSpace a b ⟶ mappingSpace v w)
    (t : mappingSpace c d ⟶ mappingSpace v w)
    (hl : l ≫ forgetEndpoints _ _ = forgetEndpoints _ _ ≫ act i)
    (hr : r ≫ forgetEndpoints _ _ = forgetEndpoints _ _ ≫ act j)
    (hs : s ≫ forgetEndpoints _ _ = forgetEndpoints _ _ ≫ act p)
    (ht : t ≫ forgetEndpoints _ _ = forgetEndpoints _ _ ≫ act q)
    (xa : i.app _ x = a) (yb : i.app _ y = b)
    (xc : j.app _ x = c) (yd : j.app _ y = d) :
    IsPullback l r s t := by
  refine IsPullback.mk' ?_ ?_ ?_
  · apply mapExt
    rw [Category.assoc,hs,← Category.assoc,hl,Category.assoc,Category.assoc r,ht,
      ← Category.assoc r,hr,Category.assoc]
    simp only [act,← CategoryTheory.Functor.map_comp,pb.w]
  · intro T f g u z
    apply mapExt
    apply uncurry_injective
    apply pb.hom_ext
    · rw [← uncurry_natural_right,← uncurry_natural_right]
      apply congrArg uncurry
      rw [Category.assoc,Category.assoc,← show l ≫ forgetEndpoints _ _ =
        forgetEndpoints _ _ ≫ (ihom Δ[1]).map i from hl,← Category.assoc,u,Category.assoc]
    · rw [← uncurry_natural_right,← uncurry_natural_right]
      apply congrArg uncurry
      rw [Category.assoc,Category.assoc,← show r ≫ forgetEndpoints _ _ =
        forgetEndpoints _ _ ≫ (ihom Δ[1]).map j from hr,← Category.assoc,z,Category.assoc]
  · intro T f g h
    have e := congrArg (· ≫ forgetEndpoints v w) h
    rw [Category.assoc,hs,Category.assoc g,ht,← Category.assoc,← Category.assoc g] at e
    have k := congrArg uncurry e
    rw [act,act,uncurry_natural_right,uncurry_natural_right] at k
    let m := curry (pb.lift _ _ k)
    have mi : m ≫ act i = f ≫ forgetEndpoints _ _ := by
      apply uncurry_injective
      unfold m; rw [act,uncurry_natural_right,uncurry_curry,pb.lift_fst]
    have mj : m ≫ act j = g ≫ forgetEndpoints _ _ := by
      apply uncurry_injective
      unfold m
      rw [act,uncurry_natural_right,uncurry_curry,pb.lift_snd]
    have ms : m ≫ src A = SSet.const x := by
      apply pb.hom_ext
      · rw [src,← ev,mi,(MappingUniversal.mem f).1,SSet.const_comp,xa]
      · rw [src,← ev,mj,(MappingUniversal.mem g).1,SSet.const_comp,xc]
    have mt : m ≫ tgt A = SSet.const y := by
      apply pb.hom_ext
      · rw [tgt,← ev,mi,(MappingUniversal.mem f).2,SSet.const_comp,yb]
      · rw [tgt,← ev,mj,(MappingUniversal.mem g).2,SSet.const_comp,yd]
    refine ⟨restrictTo m ms mt,mapExt ?_,mapExt ?_⟩
    · rw [Category.assoc,hl,← Category.assoc]; exact mi
    · rw [Category.assoc,hr,← Category.assoc]; exact mj

abbrev cut (j : Δ[1] ⟶ J) (C : SSet.{u}) := (pre j).app C

lemma forkPullback (C : SSet.{u}) :
    IsPullback (cut horn₂₀.ι₀₁ C) (cut horn₂₀.ι₀₂ C) (src C) (src C) := by
  refine IsPullback.mk' ?_ ?_ ?_
  · change cut _ C ≫ evaluate C (stdSimplex.obj₀Equiv.symm 0) =
      cut _ C ≫ evaluate C (stdSimplex.obj₀Equiv.symm 0)
    rw [cut,cut,eval_pre,eval_pre]
    rfl
  · intro T a b h k
    apply uncurry_injective
    apply (horn₂₀.isPushout.map (tensorRight T)).hom_ext
    · exact (uncurry_pre_app C a _).symm.trans
        ((congrArg uncurry h).trans (uncurry_pre_app C b _))
    · exact (uncurry_pre_app C a _).symm.trans
        ((congrArg uncurry k).trans (uncurry_pre_app C b _))
  · intro T a b h
    let s := horn₂₀.isPushout.map (tensorRight T)
    have w : (stdSimplex.δ 1 ▷ T) ≫ uncurry a = (stdSimplex.δ 1 ▷ T) ≫ uncurry b := by
      rw [stdSimplex.δ_one_eq_const]
      change (snd _ _ ≫ atEnd 0 T) ≫ uncurry a = (snd _ _ ≫ atEnd 0 T) ≫ uncurry b
      rw [Category.assoc,Category.assoc,end_uncurry,end_uncurry,h]
    refine ⟨curry (s.desc _ _ w),?_,?_⟩ <;> apply uncurry_injective <;>
      rw [cut,uncurry_pre_app,uncurry_curry]
    · exact s.inl_desc _ _ w
    · exact s.inr_desc _ _ w

abbrev ArmSpace (a : Vertex (Arr C)) (G : Vertex C) :=
  mappingSpace a (Named (SSet.const (X := Δ[1]) G))

lemma constantAct (a : T ⟶ Arr A) (G : Vertex C) :
    a ≫ act (SSet.const G) = SSet.const (Named (SSet.const G)) := by
  apply uncurry_injective
  rw [act,uncurry_natural_right,comp_const,constName,name,uncurry_natural_left,uncurry_curry,
    comp_const,comp_const]

lemma armTipTrivial [C.Quasicategory] {a : Vertex (Arr C)} {G y : Vertex C}
    (r : ArmSpace a G ⟶ mappingSpace y G)
    (hy : (tgt C).app _ a = y)
    (hr : r ≫ forgetEndpoints _ _ = forgetEndpoints _ _ ≫ act (tgt C)) :
    Mot.Kan.Trivial r := by
  intro U V j hj
  have : Mono j := hj
  constructor
  intro x b sq
  let w := x ≫ forgetEndpoints _ _
  let f := b ≫ forgetEndpoints _ _
  let u := SSet.const (X := V) a
  let v := SSet.const (X := V) (Named (SSet.const (X := Δ[1]) G))
  have h : u ≫ tgt C = f ≫ src C := by
    rw [show f ≫ src C = _ from (MappingUniversal.mem b).1]
    unfold u; rw [SSet.const_comp,hy]
  have l : Square.tri w 0 ≫ edgeRestriction C 2 = j ≫ u := by
    rw [Square.bottom,(MappingUniversal.mem x).1]; exact (comp_const _ _).symm
  have k : Square.tri w 0 ≫ edgeRestriction C 0 = j ≫ f := by
    rw [Square.right]
    unfold w f
    rw [Category.assoc,← hr,← Category.assoc,sq.w,Category.assoc]
  obtain ⟨t,t₂,t₀,jt⟩ := liftSpine j u f _ h l k
  have hv : Good ((flip V C 1).symm v) := by
    have g := fixedGood f G
    rw [constantAct] at g
    exact g
  have vt : v ≫ tgt C = (t ≫ edgeRestriction C 1) ≫ tgt C := by
    rw [(faceEnds t).2.1,t₀,(MappingUniversal.mem b).2]
    unfold v
    rw [SSet.const_comp]
    change SSet.const ((evaluate C (stdSimplex.obj₀Equiv.symm 1)).app _ (Named _)) = _
    rw [namedEval]; simp
  obtain ⟨z,z₀,z₁,jz⟩ := liftRight j v _ (Square.tri w 1) vt hv
    (by rw [Square.top,(MappingUniversal.mem x).2]; exact (comp_const _ _).symm)
    (by rw [← Category.assoc,jt,Square.seam])
  obtain ⟨m,m₀,m₁⟩ := Square.glue t z z₁.symm
  have mw : j ≫ m = w := by
    apply Square.ext <;> rw [Square.triPre]
    · rw [m₀,jt]
    · rw [m₁,jz]
  have ms : m ≫ src (Arr C) = u := by rw [← Square.bottom,m₀,t₂]
  have mt : m ≫ tgt (Arr C) = v := by rw [← Square.top,m₁,z₀]
  refine ⟨⟨restrictTo m ms mt,mapExt mw,mapExt ?_⟩⟩
  rw [Category.assoc,hr,← Category.assoc]
  change m ≫ act (tgt C) = f
  rw [← Square.right,m₀,t₀]

lemma trivialHomotopy (p : A ⟶ B) (hp : Mot.Kan.Trivial p)
    (q : B ⟶ A) (hq : q ≫ p = 𝟙 _) :
    ∃ H : A ⊗ Δ[1] ⟶ A, ι₀ ≫ H = 𝟙 _ ∧ ι₁ ≫ H = p ≫ q := by
  have hm : Mono (A ◁ ∂Δ[1].ι) := by
    rw [NatTrans.mono_iff_mono_app]
    intro m
    rw [mono_iff_injective]
    intro x y e
    have h := congrArg Prod.fst e
    have k := congrArg Prod.snd e
    exact Prod.ext h (Subtype.ext k)
  have : HasLiftingProperty (A ◁ ∂Δ[1].ι) p := hp _ hm
  have sq : CommSq (both (𝟙 A) (p ≫ q)) (A ◁ ∂Δ[1].ι) p (fst _ _ ≫ p) := by
    constructor
    refine both_ext rfl ?_
    change (p ≫ q) ≫ p = p
    rw [Category.assoc,hq,Category.comp_id]
  exact ⟨sq.lift,congrArg (ins A 0 ≫ ·) sq.fac_left,congrArg (ins A 1 ≫ ·) sq.fac_left⟩

/-- A section over the tip can be chosen with a degenerate upper triangle.
Its other evaluation is exactly a restriction with composition witnesses. -/
lemma armSection [C.Quasicategory] {a : Vertex (Arr C)} {G x y : Vertex C}
    (l : ArmSpace a G ⟶ mappingSpace x G)
    (r : ArmSpace a G ⟶ mappingSpace y G)
    (hy : (tgt C).app _ a = y)
    (hl : l ≫ forgetEndpoints _ _ = forgetEndpoints _ _ ≫ act (src C))
    (hr : r ≫ forgetEndpoints _ _ = forgetEndpoints _ _ ≫ act (tgt C)) :
    ∃ s : mappingSpace y G ⟶ ArmSpace a G, s ≫ r = 𝟙 _ ∧
      Precomp (SSet.yonedaEquiv (decode a)) (s ≫ l) := by
  let f := forgetEndpoints y G
  have fs : f ≫ src C = SSet.const y := by
    simpa only [Category.id_comp] using (MappingUniversal.mem (𝟙 (mappingSpace y G))).1
  have ft : f ≫ tgt C = SSet.const G := by
    simpa only [Category.id_comp] using (MappingUniversal.mem (𝟙 (mappingSpace y G))).2
  obtain ⟨t,h,k⟩ := Comparison.compose (SSet.const a) f (by rw [SSet.const_comp,hy,fs])
  let m := t ≫ edgeRestriction C 1
  have mt : m ≫ tgt C = SSet.const G := by unfold m; rw [(faceEnds t).2.1,k,ft]
  obtain ⟨w,w₀,w₁⟩ := Square.glue t (deg 1 m) (degId 1 m 1 (Or.inl rfl)).symm
  have u : w ≫ src (Arr C) = SSet.const a := by rw [← Square.bottom,w₀,h]
  have v : w ≫ tgt (Arr C) = SSet.const (Named (SSet.const G)) := by
    rw [← Square.top,w₁,degConst 1 m f G 0 mt (Or.inr ⟨rfl,rfl⟩),constantAct]
  let s : mappingSpace y G ⟶ ArmSpace a G := restrictTo w u v
  refine ⟨s,mapExt ?_,t,by rw [Equiv.symm_apply_apply,nameDecode,h],k,?_⟩
  · rw [Category.assoc,hr,← Category.assoc,Category.id_comp]
    change w ≫ act (tgt C) = f
    rw [← Square.right,w₀,k]
  · rw [Category.assoc,hl,← Category.assoc]
    change m = w ≫ act (src C)
    rw [← Square.left,w₁,degId 1 m 2 (Or.inr rfl)]

def mapAt {x y : Vertex A} {v w : Vertex B} (p : A ⟶ B)
    (h : p.app _ x = v) (k : p.app _ y = w) : mappingSpace x y ⟶ mappingSpace v w :=
  restrictTo (forgetEndpoints x y ≫ act p)
    (by rw [src,ev,← src,show forgetEndpoints x y ≫ src A = SSet.const x from
          (MappingUniversal.mem (𝟙 (mappingSpace x y))).1,SSet.const_comp,h])
    (by rw [tgt,ev,← tgt,show forgetEndpoints x y ≫ tgt A = SSet.const y from
          (MappingUniversal.mem (𝟙 (mappingSpace x y))).2,SSet.const_comp,k])

lemma decodeNamed (f : A ⟶ B) : decode (Named f) = f := by
  rw [decode,constName,name,uncurry_natural_left,uncurry_curry]
  change 𝟙 A ≫ f = _
  rw [Category.id_comp]

lemma sourceInner (C : SSet.{u}) [C.Quasicategory] : InnerFibration (src C) := by
  have : Mono (atVertex.{u} 1 0) := ⟨fun _ _ _ => SemiCartesianMonoidalCategory.toUnit_unique _ _⟩
  constructor
  rintro _ _ _ ⟨i,l,r⟩
  refine ⟨fun {a b} w => ?_⟩
  let q := (pre (atVertex 1 0)).app C
  have : HasLiftingProperty Λ[_,i].ι q := mem_innerFibrations q _ ⟨i,l,r⟩
  have e {T : SSet.{u}} (z : T ⟶ Arr C) :
      uncurry (z ≫ q) = (λ_ _).hom ≫ z ≫ src C := by
    unfold q
    rw [uncurry_pre_app,src,← end_uncurry,← Category.assoc]; rfl
  have t : CommSq a Λ[_,i].ι q (curry ((λ_ _).hom ≫ b)) := by
    constructor
    apply uncurry_injective
    rw [e,w.w,uncurry_natural_left,uncurry_curry]; rfl
  refine ⟨⟨t.lift,t.fac_left,?_⟩⟩
  apply (cancel_epi (λ_ _).hom).mp
  rw [← e,t.fac_right,uncurry_curry]

lemma cutName (j : Δ[1] ⟶ J) (d : J ⟶ C) :
    (cut j C).app _ (Named d) = Named (j ≫ d) := by
  have e : decode ((cut j C).app _ (Named d)) = j ≫ decode (Named d) := by
    unfold decode cut
    rw [← SSet.const_comp,uncurry_pre_app,← Category.assoc,← Category.assoc]; rfl
  rw [decodeNamed] at e
  rw [← e,nameDecode]

lemma cutEnd (j : Δ[1] ⟶ J) (d : J ⟶ C) {x y : Vertex C}
    (a : Edge x y) (e : SSet.yonedaEquiv (j ≫ d) = a.edge) :
    (src C).app _ (Named (j ≫ d)) = x ∧ (tgt C).app _ (Named (j ≫ d)) = y := by
  have h (i : Fin 2) : (evalAt C 1 i.rev).app _ (Named (j ≫ d)) = C.δ i a.edge := by
    change (evaluate C (stdSimplex.obj₀Equiv.symm i.rev)).app _ (Named _) = _
    rw [namedEval,← e]
    have qi : stdSimplex.obj₀Equiv.symm i.rev = (stdSimplex.objEquiv.symm (SimplexCategory.δ i) : (Δ[1] : SSet.{u}) _⦋0⦌) := by
      apply stdSimplex.ext
      intro k
      fin_cases k; fin_cases i <;> rfl
    rw [qi]
    exact (congrArg (fun m : Δ[1] ⟶ C => m.app _ (stdSimplex.objEquiv.symm (SimplexCategory.δ i)))
      (SSet.yonedaEquiv.symm_apply_apply (j ≫ d))).symm
  exact ⟨(h 1).trans a.src_eq,(h 0).trans a.tgt_eq⟩

def armRes (d : J ⟶ C) (G : Vertex C) (j : Δ[1] ⟶ J) :
    CoconeMaps d G ⟶ ArmSpace (Named (j ≫ d)) G :=
  mapAt (cut j C) (cutName j d) (by rw [diagonalNamed,cutName,comp_const])

def armAt (i : Fin 2) {a : Vertex (Arr C)} {x : Vertex C}
    (h : (evalAt C 1 i).app _ a = x) (G : Vertex C) :
    ArmSpace a G ⟶ mappingSpace x G :=
  mapAt (evalAt C 1 i) h (by rw [← diagonalNamed]; exact diagApply (stdSimplex.obj₀Equiv.symm i) G)

lemma armAtEq (i : Fin 2) {a : Vertex (Arr C)} {x : Vertex C}
    (h : (evalAt C 1 i).app _ a = x) (G : Vertex C) :
    armAt i h G ≫ forgetEndpoints _ _ = forgetEndpoints _ _ ≫ act (evalAt C 1 i) := rfl

lemma armTipEq (j : Δ[1] ⟶ J) (d : J ⟶ C) {y : Vertex C}
    (h : (tgt C).app _ (Named (j ≫ d)) = y) (G : Vertex C) :
    (armRes d G j ≫ armAt 1 h G) ≫ forgetEndpoints _ _ =
      forgetEndpoints _ _ ≫ act (evaluate C (j.app _ (stdSimplex.obj₀Equiv.symm 1))) := by
  rw [Category.assoc,armAtEq,← Category.assoc]
  change (forgetEndpoints _ _ ≫ act ((pre j).app C)) ≫
    act (evaluate C (stdSimplex.obj₀Equiv.symm 1)) = _
  rw [Category.assoc,act,act,← CategoryTheory.Functor.map_comp,eval_pre]

lemma armComparison [C.Quasicategory] (f : Δ[1] ⟶ C) {x y : Vertex C}
    (h : (src C).app _ (Named f) = x) (k : (tgt C).app _ (Named f) = y)
    (G : Vertex C) :
    Mot.Kan.Trivial (armAt 1 k G) ∧
    ∃ (p : mappingSpace y G ⟶ mappingSpace x G)
      (H : ArmSpace (Named f) G ⊗ Δ[1] ⟶ mappingSpace x G),
      Precomp (SSet.yonedaEquiv f) p ∧ ι₀ ≫ H = armAt 0 h G ∧
      ι₁ ≫ H = armAt 1 k G ≫ p := by
  have hr := armTipTrivial (armAt 1 k G) k rfl
  obtain ⟨s,hs,hp⟩ := armSection (armAt 0 h G) (armAt 1 k G) k rfl rfl
  rw [decodeNamed] at hp
  obtain ⟨H,u,v⟩ := trivialHomotopy _ hr s hs
  exact ⟨hr,s ≫ armAt 0 h G,H ≫ armAt 0 h G,hp,
    by rw [← Category.assoc,u,Category.id_comp],by rw [← Category.assoc,v,Category.assoc]⟩

lemma forkMapsPullback (d : (Λ[2,0] : SSet) ⟶ C) (G x : Vertex C)
    (l : (src C).app _ (Named (horn₂₀.ι₀₁ ≫ d)) = x)
    (r : (src C).app _ (Named (horn₂₀.ι₀₂ ≫ d)) = x) :
    IsPullback (armRes d G horn₂₀.ι₀₁) (armRes d G horn₂₀.ι₀₂)
      (armAt 0 l G) (armAt 0 r G) := by
  exact mappingPullback (forkPullback C) _ _ _ _ rfl rfl rfl rfl
    (cutName _ _) (by rw [diagonalNamed,cutName,comp_const])
    (cutName _ _) (by rw [diagonalNamed,cutName,comp_const])
open GeoVolumeTwo.MotYonedaFree.Interchange HomotopicalAlgebra
open PathComparison

namespace Span
variable (f : A ⟶ C) (g : B ⟶ C)
abbrev left : pathPullback f g ⟶ A := first _ _ ≫ fst _ _
abbrev right : pathPullback f g ⟶ B := first _ _ ≫ snd _ _
abbrev link : pathPullback f g ⟶ Arr C := second _ _

lemma sides :
    link f g ≫ src C = left f g ≫ f ∧ link f g ≫ tgt C = right f g ≫ g := by
  have h := endsOf (𝟙 (pathPullback f g))
  exact h

def side : pathPullback f g ⟶ Model f := pairOver (left f g) (link f g) (sides f g).1.symm

lemma pb : IsPullback (side f g) (right f g) (out f) g := by
  refine IsPullback.mk' (sides f g).2 ?_ ?_
  · intro T a b e h
    refine over_ext (CartesianMonoidalCategory.hom_ext _ _ ?_ h) ?_
    · exact congrArg (· ≫ PathComparison.point) e
    · exact congrArg (· ≫ path) e
  · intro T a b w
    have z := start a
    let d := CartesianMonoidalCategory.lift (a ≫ PathComparison.point) b
    have u : (a ≫ path) ≫ src C = d ≫ fst _ _ ≫ f := z
    have v : (a ≫ path) ≫ tgt C = d ≫ snd _ _ ≫ g := by rw [Category.assoc]; exact w
    refine ⟨pack d _ u v,over_ext rfl rfl,rfl⟩
end Span

lemma weakId [A.KanComplex] : Mot.WeakEquivalence (𝟙 A) :=
  (weakIso _).mpr (anodyneIso _ (anodyneExtensions.of_isIso _))

/-- For a strict pullback over a Kan fibration, inserting constant paths
gives a weak equivalence to the path pullback over the same two factors. -/
lemma strictToPaths [A.KanComplex] [B.KanComplex] [C.KanComplex] [D.KanComplex]
    {i : D ⟶ A} {j : D ⟶ B} {f : A ⟶ C} {g : B ⟶ C} [Fibration f]
    (h : IsPullback i j f g) :
    ∃ v : D ⟶ pathPullback f g, Mot.WeakEquivalence v ∧
      v ≫ Span.left f g = i ∧ v ≫ Span.right f g = j := by
  have := modelKan f
  have := outFib f
  have kp : (pathPullback f g).KanComplex := (pullbacks f g).1
  have k : constant f ≫ out f = f := MotMappingPointwise.Border.stillEnd _ _
  have wi : Mot.WeakEquivalence (constant f) := (weakIso _).mpr
    (sectionIso (PathComparison.point (p := f)) (pullTrivial (endTrivial C 0)) _ rfl)
  have w : (i ≫ constant f) ≫ out f = j ≫ g := by rw [Category.assoc,k,h.w]
  let P := Span.pb f g
  let v := P.lift _ _ w
  have l : v ≫ Span.side f g = i ≫ constant f := P.lift_fst _ _ w
  have r : v ≫ Span.right f g = j := P.lift_snd _ _ w
  refine ⟨v,?_,congrArg (· ≫ PathComparison.point) l,r⟩
  exact GeoVolumeTwo.MotYonedaFree.Restriction.Transformations.Cylinder.Paths.pullWeak
    l (show v ≫ Span.right f g = j ≫ 𝟙 B by rw [r,Category.comp_id])
    (show 𝟙 B ≫ g = g ≫ 𝟙 C by simp)
    (show constant f ≫ out f = f ≫ 𝟙 C by rw [k,Category.comp_id]) h P wi weakId weakId
theorem armSourceFibration [C.Quasicategory] {a : Vertex (Arr C)} {x : Vertex C}
    (h : (src C).app _ a = x) (G : Vertex C) : Fibration (armAt 0 h G) := by
  have := sourceInner C
  have aux : ∀ u v : Vertex C, (src C).app _ a = u →
      (src C).app _ (Named (SSet.const (X := Δ[1]) G)) = v →
      ∀ z : ArmSpace a G ⟶ mappingSpace u v,
      z ≫ forgetEndpoints _ _ = forgetEndpoints _ _ ≫ act (src C) → Fibration z := by
    intro u v hu hv z hz
    subst u v
    rw [show z = GeoVolumeTwo.MotYonedaFree.Transport.onMaps (src C) _ _ from mapExt hz]
    exact MappingFibration.fibration _ _ _
  exact aux x G h (by rw [← diagonalNamed]; exact diagApply (stdSimplex.obj₀Equiv.symm 0) G) _ rfl


lemma weakComp [A.KanComplex] [B.KanComplex] [C.KanComplex] {p : A ⟶ B} {q : B ⟶ C}
    (hp : Mot.WeakEquivalence p) (hq : Mot.WeakEquivalence q) : Mot.WeakEquivalence (p ≫ q) :=
  (weakIso _).mpr (((weakIso _).mp hp).comp ((weakIso _).mp hq))

namespace Transport
variable (p : B ⟶ C) (H : A ⟶ Arr C)

abbrev space := fiberProduct H (act p)
abbrev endMap (i : Fin 2) : space p H ⟶ fiberProduct (H ≫ evalAt C 1 i) p :=
  pairOver (first _ _) (second _ _ ≫ evalAt B 1 i) (by
    rw [← Category.assoc,(fiberProductSquare H (act p)).w,ev])

lemma trivial [Fibration p] (i : Fin 2) : Mot.Kan.Trivial (endMap p H i) := by
  apply (MotKan.boundary _).mp
  intro n
  constructor
  intro a d sq
  let j := ∂Δ[n].ι
  let x := d ≫ first _ _
  let y := d ≫ second _ _
  let z := a ≫ second _ _
  have xh : a ≫ first _ _ = j ≫ x := congrArg (· ≫ first _ _) sq.w
  have yh : z ≫ evalAt B 1 i = j ≫ y := congrArg (· ≫ second _ _) sq.w
  have yp : y ≫ p = (x ≫ H) ≫ evalAt C 1 i := (square d).symm
  have zp : z ≫ act p = j ≫ x ≫ H := by
    change (a ≫ second _ _) ≫ act p = _
    rw [← square a,xh,Category.assoc]
  let run {T U : SSet.{u}} (a : T ⟶ Arr U) := (β_ _ _).hom ≫ uncurry a
  have u : run z ≫ p = (j ▷ _) ≫ run (x ≫ H) := by
    have v := congrArg uncurry zp
    rw [act,uncurry_natural_right,uncurry_natural_left j] at v
    unfold run
    rw [Category.assoc,v]; rfl
  obtain ⟨K,s,l,r⟩ := prism (SSet.boundary n) p i y (run z) (run (x ≫ H))
    (yp.trans (end_uncurry _ i).symm) u ((end_uncurry z i).trans yh)
  let k := curry ((β_ _ _).hom ≫ K)
  have kp : k ≫ act p = x ≫ H := by
    apply uncurry_injective
    unfold k
    rw [act,uncurry_natural_right,uncurry_curry,Category.assoc,r]
    exact (β_ _ _).hom_inv_id_assoc _
  have jk : j ≫ k = z := by
    apply uncurry_injective
    unfold k
    rw [uncurry_natural_left,uncurry_curry]
    apply (cancel_epi (β_ _ _).hom).mp
    exact l
  have ke : k ≫ evalAt B 1 i = y := by
    rw [← end_uncurry]
    unfold k
    rw [uncurry_curry]
    exact s
  refine ⟨⟨pairOver x k kp.symm,over_ext xh.symm jk,over_ext rfl ke⟩⟩
end Transport

lemma trivialSection {p : A ⟶ B} (hp : Mot.Kan.Trivial p) :
    ∃ s : B ⟶ A, s ≫ p = 𝟙 _ := by
  have : HasLiftingProperty (initial.to B) p := hp _ (MorphismProperty.monomorphisms.infer_property _)
  let sq : CommSq (initial.to _) (initial.to B) p (𝟙 B) := ⟨by simp⟩
  exact ⟨sq.lift,sq.fac_right⟩

lemma changeHomotopy [A.KanComplex] (p : B ⟶ C) [Fibration p] (f g : A ⟶ C)
    (H : A ⊗ Δ[1] ⟶ C) (u : ι₀ ≫ H = f) (v : ι₁ ≫ H = g) :
    ∃ e : fiberProduct f p ⟶ fiberProduct g p, Mot.WeakEquivalence e ∧
      e ≫ first _ _ = first _ _ := by
  let L := curry ((β_ _ _).hom ≫ H)
  have s : L ≫ evalAt C 1 0 = f := by rw [← end_uncurry]; unfold L; rw [uncurry_curry]; exact u
  have t : L ≫ evalAt C 1 1 = g := by rw [← end_uncurry]; unfold L; rw [uncurry_curry]; exact v
  clear u v
  subst f g
  have fib (r : A ⟶ C) : Fibration (first r p) :=
    by
      have hp := (HomotopicalAlgebra.fibration_iff p).mp inferInstance
      apply (HomotopicalAlgebra.fibration_iff _).mpr
      rw [modelCategoryQuillen.fibrations_eq] at hp ⊢
      exact MorphismProperty.of_isPullback (fiberProductSquare r p).flip hp
  have kan (r : A ⟶ C) : (fiberProduct r p).KanComplex := by
    have := fib r
    exact isFibrant_of_fibration (first r p)
  have h₀ := Transport.trivial p L 0
  have h₁ := Transport.trivial p L 1
  obtain ⟨d,hd⟩ := trivialSection h₀
  have := kan (L ≫ evalAt C 1 0)
  have := kan (L ≫ evalAt C 1 1)
  have := trivialFib _ h₀
  have : (Transport.space p L).KanComplex := isFibrant_of_fibration (Transport.endMap p L 0)
  exact ⟨d ≫ Transport.endMap p L 1,
    (weakIso _).mpr ((sectionIso _ h₀ d hd).comp (trivialIso _ h₁)),congrArg (· ≫ first _ _) hd⟩

lemma pathComparison [A.KanComplex] [B.KanComplex] [C.KanComplex]
    (e : A ⟶ B) (he : Mot.WeakEquivalence e) (f g : A ⟶ C) (r s : B ⟶ C)
    (H K : A ⊗ Δ[1] ⟶ C) (h₀ : ι₀ ≫ H = f) (h₁ : ι₁ ≫ H = e ≫ r)
    (k₀ : ι₀ ≫ K = g) (k₁ : ι₁ ≫ K = e ≫ s) :
    ∃ m : paths f g ⟶ paths r s, Mot.WeakEquivalence m ∧
      m ≫ base r s = base f g ≫ e := by
  have := endsFibration C
  have := productKan (A := C) (B := C)
  have := pathsKan f g
  have := pathsKan r s
  have := pathsKan (e ≫ r) (e ≫ s)
  obtain ⟨v,hv,w⟩ := changeHomotopy (ends (src C) (tgt C)) (ends f g)
    (ends (e ≫ r) (e ≫ s)) (ends H K)
    (CartesianMonoidalCategory.hom_ext _ _ h₀ k₀)
    (CartesianMonoidalCategory.hom_ext _ _ h₁ k₁)
  let q := base (e ≫ r) (e ≫ s)
  let z := leg (e ≫ r) (e ≫ s)
  let m : paths (e ≫ r) (e ≫ s) ⟶ paths r s :=
    pack (q ≫ e) z (endsOf (𝟙 _)).1 (endsOf (𝟙 _)).2
  have hm : Mot.WeakEquivalence m := by
    have : (Arr C).KanComplex := inferInstance
    exact GeoVolumeTwo.MotYonedaFree.Restriction.Transformations.Cylinder.Paths.pullWeak
      (show m ≫ leg r s = z ≫ 𝟙 _ from rfl)
      (show m ≫ base r s = q ≫ e from rfl)
      (show e ≫ ends r s = ends (e ≫ r) (e ≫ s) ≫ 𝟙 _ from rfl)
      (show 𝟙 _ ≫ ends (src C) (tgt C) = ends (src C) (tgt C) ≫ 𝟙 _ from rfl)
      (fiberProductSquare _ _).flip (fiberProductSquare _ _).flip weakId weakId he
  refine ⟨v ≫ m,weakComp (A := paths f g) (B := paths (e ≫ r) (e ≫ s)) hv hm,?_⟩
  exact congrArg (· ≫ e) w

def times (f : A ⟶ C) (g : B ⟶ D) : A ⊗ B ⟶ C ⊗ D :=
  CartesianMonoidalCategory.lift (fst _ _ ≫ f) (snd _ _ ≫ g)

lemma timesTrivial {f : A ⟶ C} {g : B ⟶ D} (hf : Mot.Kan.Trivial f)
    (hg : Mot.Kan.Trivial g) : Mot.Kan.Trivial (times f g) := by
  intro U V i hi
  have lf : HasLiftingProperty i f := hf _ hi
  have lg : HasLiftingProperty i g := hg _ hi
  constructor
  intro a b e
  have x : CommSq (a ≫ fst _ _) i f (b ≫ fst _ _) := ⟨congrArg (· ≫ fst _ _) e.w⟩
  have y : CommSq (a ≫ snd _ _) i g (b ≫ snd _ _) := ⟨congrArg (· ≫ snd _ _) e.w⟩
  exact ⟨⟨CartesianMonoidalCategory.lift x.lift y.lift,
    CartesianMonoidalCategory.hom_ext _ _ x.fac_left y.fac_left,
    CartesianMonoidalCategory.hom_ext _ _ x.fac_right y.fac_right⟩⟩

variable {X Y : SSet.{u}}

lemma moveSpan [A.KanComplex] [B.KanComplex] [X.KanComplex] [Y.KanComplex] [C.KanComplex]
    {f : A ⟶ C} {g : B ⟶ C} {x : A ⟶ X} {y : B ⟶ Y}
    (hx : Mot.Kan.Trivial x) (hy : Mot.Kan.Trivial y)
    (p : X ⟶ C) (q : Y ⟶ C) (H : A ⊗ Δ[1] ⟶ C) (K : B ⊗ Δ[1] ⟶ C)
    (h₀ : ι₀ ≫ H = f) (h₁ : ι₁ ≫ H = x ≫ p)
    (k₀ : ι₀ ≫ K = g) (k₁ : ι₁ ≫ K = y ≫ q) :
    ∃ e : pathPullback f g ⟶ pathPullback p q, Mot.WeakEquivalence e ∧
      e ≫ Span.left p q = Span.left f g ≫ x ∧ e ≫ Span.right p q = Span.right f g ≫ y := by
  have := productKan (A := A) (B := B)
  have := productKan (A := X) (B := Y)
  have ht := (weakIso (times x y)).mpr (trivialIso _ (timesTrivial hx hy))
  obtain ⟨e,he,w⟩ := pathComparison (times x y) ht (fst _ _ ≫ f) (snd _ _ ≫ g)
    (fst _ _ ≫ p) (snd _ _ ≫ q) ((fst _ _ ▷ _) ≫ H) ((snd _ _ ▷ _) ≫ K)
    (by rw [ι₀_comp_assoc,h₀]) (by rw [ι₁_comp_assoc,h₁]; rfl)
    (by rw [ι₀_comp_assoc,k₀]) (by rw [ι₁_comp_assoc,k₁]; rfl)
  exact ⟨e,he,congrArg (· ≫ fst _ _) w,congrArg (· ≫ snd _ _) w⟩

lemma forkComparison [C.Quasicategory] {x a b : Vertex C}
    (d : (Λ[2,0] : SSet) ⟶ C) (l : Edge x a) (r : Edge x b)
    (hl : SSet.yonedaEquiv (horn₂₀.ι₀₁ ≫ d) = l.edge)
    (hr : SSet.yonedaEquiv (horn₂₀.ι₀₂ ≫ d) = r.edge) (G : Vertex C) :
    ∃ (p : mappingSpace a G ⟶ mappingSpace x G) (q : mappingSpace b G ⟶ mappingSpace x G)
      (e : CoconeMaps d G ⟶ pathPullback p q),
      Precomp l.edge p ∧ Precomp r.edge q ∧ Mot.WeakEquivalence e ∧
      (e ≫ Span.left p q) ≫ forgetEndpoints _ _ =
        forgetEndpoints _ _ ≫ act (evaluate C (horn₂₀.ι₀₁.app _ (stdSimplex.obj₀Equiv.symm 1))) ∧
      (e ≫ Span.right p q) ≫ forgetEndpoints _ _ =
        forgetEndpoints _ _ ≫ act (evaluate C (horn₂₀.ι₀₂.app _ (stdSimplex.obj₀Equiv.symm 1))) := by
  obtain ⟨u,v⟩ := cutEnd _ d l hl
  obtain ⟨w,z⟩ := cutEnd _ d r hr
  obtain ⟨tv,p,H,hp,s,t⟩ := armComparison _ u v G
  obtain ⟨tz,q,K,hq,m,n⟩ := armComparison _ w z G
  rw [hl] at hp
  rw [hr] at hq
  have := mappingKan x G
  have := mappingKan a G
  have := mappingKan b G
  have : (CoconeMaps d G).KanComplex := mappingKan _ _
  have : (ArmSpace (Named (horn₂₀.ι₀₁ ≫ d)) G).KanComplex := mappingKan _ _
  have : (ArmSpace (Named (horn₂₀.ι₀₂ ≫ d)) G).KanComplex := mappingKan _ _
  have := armSourceFibration u G
  obtain ⟨i,hi,il,ir⟩ := strictToPaths (forkMapsPullback d G x u w)
  obtain ⟨j,hj,jl,jr⟩ := moveSpan tv tz p q H K s t m n
  have := (pullbacks (armAt 0 u G) (armAt 0 w G)).1
  have := (pullbacks p q).1
  refine ⟨p,q,i ≫ j,hp,hq,weakComp hi hj,?_,?_⟩
  · rw [Category.assoc i j,jl,← Category.assoc i,il]
    exact armTipEq _ d v G
  · rw [Category.assoc i j,jr,← Category.assoc i,ir]
    exact armTipEq _ d z G

/-- The pushout comparison for the specified horn diagram. Both arm
restrictions and the leg to the pushout carry their composition triangles. -/
theorem pushoutComparison [C.Quasicategory] {x a b z : Vertex C}
    (d : (Λ[2,0] : SSet) ⟶ C) (c : Vertex (cocones d)) (hc : IsColimit d c)
    (l : Edge x a) (r : Edge x b)
    (hl : SSet.yonedaEquiv (horn₂₀.ι₀₁ ≫ d) = l.edge)
    (hr : SSet.yonedaEquiv (horn₂₀.ι₀₂ ≫ d) = r.edge)
    (k : Edge a z)
    (hk : component (legs d c) (horn₂₀.ι₀₁.app _ (stdSimplex.obj₀Equiv.symm 1)) = k.edge)
    (G : Vertex C) :
    ∃ (p : mappingSpace a G ⟶ mappingSpace x G) (q : mappingSpace b G ⟶ mappingSpace x G)
      (e : mappingSpace z G ⟶ pathPullback p q),
      Precomp l.edge p ∧ Precomp r.edge q ∧ Mot.WeakEquivalence e ∧
      Precomp k.edge (e ≫ Span.left p q) := by
  have hz := (componentEnds d c (horn₂₀.ι₀₁.app _ (stdSimplex.obj₀Equiv.symm 1))).2
  rw [hk,k.tgt_eq] at hz
  subst z
  obtain ⟨p,q,j,hp,hq,hj,jl,_⟩ := forkComparison d l r hl hr G
  obtain ⟨i,t,hi,s,u,v⟩ := (MotMapping.universalMaps d G).1 c hc
  have h : Compared d c G i := ⟨t,s,u,v⟩
  have := mappingKan (apex d c) G
  have : (CoconeMaps d G).KanComplex := mappingKan _ _
  have := mappingKan x G
  have := mappingKan a G
  have := mappingKan b G
  have := (pullbacks p q).1
  refine ⟨p,q,i ≫ j,hp,hq,weakComp hi hj,?_⟩
  rw [Category.assoc,← hk]
  exact projectComparison h _ _ jl
end GeoVolumeTwo.MotInverseSmallExtensions
end
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotInverseSmallExtensions
open Mot MotKan MotMappingCore SSet Mot.MappingUniversal MotMappingCore.Pointwise
  MotMappingCore.Pointwise.Comparison Mot.Relations Mot.MappingCore
variable {A B C T J : SSet.{u}}
open Mot.Inverse
open CategoryTheory.Limits
variable {D : SSet.{u}}
open HomotopicalAlgebra
open MotMappingCopowers

lemma precompComposite [C.Quasicategory] {a b c G : Vertex C}
    {f g i : Arrow C} {p : mappingSpace b G ⟶ mappingSpace a G}
    {q : mappingSpace c G ⟶ mappingSpace b G} (hp : Precomp f p) (hq : Precomp g q)
    (z : C _⦋2⦌) (u : C.δ 2 z = f) (v : C.δ 0 z = g) (w : C.δ 1 z = i) :
    Precomp i (q ≫ p) := by
  obtain ⟨s,s₂,s₀,s₁⟩ := hp
  obtain ⟨t,t₂,t₀,t₁⟩ := hq
  let d := SSet.const (X := mappingSpace c G) (Named (SSet.yonedaEquiv.symm z))
  have e (j : Fin 3) :
      d ≫ edgeRestriction C j = SSet.const (Named (SSet.yonedaEquiv.symm (C.δ j z))) := by
    unfold d edgeRestriction
    rw [SSet.const_comp,GeoVolumeTwo.MotYonedaFree.namedPre]
    change SSet.const (Named (stdSimplex.δ j ≫ SSet.yonedaEquiv.symm z)) = _
    rw [stdSimplex.δ_comp_yonedaEquiv_symm]
  obtain ⟨m,h,k,l⟩ := GeoVolumeTwo.MotYonedaFree.Interchange.paste t (q ≫ s) d
    (by rw [t₁,Category.assoc,s₀]) (by rw [t₂,e,v])
    (by rw [Category.assoc,s₂,comp_const,e,u])
  exact ⟨m,by rw [h,e,w],k.trans t₀,by rw [l,Category.assoc,s₁,Category.assoc]⟩

lemma productStep {f g : A ⟶ B} (h : Step f g) (D : SSet.{u}) : Step (f ▷ D) (g ▷ D) := by
  obtain ⟨H,l,k⟩ := h
  refine ⟨CartesianMonoidalCategory.lift ((fst A D ▷ _) ≫ H) (fst _ _ ≫ snd A D),?_,?_⟩
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc,lift_fst,ι₀_comp_assoc,l]; rfl
    · rfl
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc,lift_fst,ι₁_comp_assoc,k]; rfl
    · rfl

lemma whiskerWeak [A.KanComplex] [B.KanComplex] [D.KanComplex]
    (f : A ⟶ B) (hf : Mot.WeakEquivalence f) : Mot.WeakEquivalence (f ▷ D) := by
  obtain ⟨g,h,k⟩ := MotMappingCopowers.inverse f hf
  have := productKan (A := A) (B := D)
  have := productKan (A := B) (B := D)
  apply isoOfInverse _ (g ▷ D)
  · exact .symm _ _ (.rel _ _ (productStep k D))
  · exact .symm _ _ (.rel _ _ (productStep h D))

variable {X Y : SSet.{u}}

/-- Fix the map on the first summand in a homotopy pullback over a coproduct.
The specialization j varies over the second summand alone. -/
lemma fixSummand [A.KanComplex] [B.KanComplex] [C.KanComplex] [X.KanComplex] [Y.KanComplex]
    (p : A ⟶ C) (q : B ⟶ C) (e : A ⟶ X ⊗ Y) (he : Mot.WeakEquivalence e)
    (x : Vertex X)
    (test : ∀ j : Y ⟶ A, Step (fixFirst x Y) (j ≫ e) →
      Contractible (pathPullback (j ≫ p) q)) :
    Contractible (paths (Span.left p q ≫ e ≫ fst X Y) (SSet.const x)) := by
  have := productKan (A := X) (B := Y)
  have := productKan (A := A) (B := B)
  have := productKan (A := Y) (B := B)
  have := productKan (A := X) (B := Y ⊗ B)
  have := pathsKan (fst A B ≫ p) (snd A B ≫ q)
  obtain ⟨r,⟨H,h₀,h₁⟩,⟨K,k₀,k₁⟩⟩ := MotMappingCopowers.inverse e he
  let d := (e ▷ B) ≫ (α_ X Y B).hom
  have wd : Mot.WeakEquivalence d := weakPostIso (whiskerWeak e he) (α_ X Y B)
  let f := (α_ X Y B).inv ≫ fst _ _ ≫ r ≫ p
  let g := snd X _ ≫ snd Y B ≫ q
  have := pathsKan f g
  obtain ⟨m,wm,w⟩ := pathComparison d wd (fst A B ≫ p) (snd A B ≫ q) f g
    ((fst A B ▷ _) ≫ K ≫ p) (fst _ _ ≫ snd A B ≫ q)
    (by rw [ι₀_comp_assoc,← Category.assoc ι₀,k₀,Category.id_comp])
    (by rw [ι₁_comp_assoc,← Category.assoc ι₁,k₁]; rfl) rfl rfl
  have l : m ≫ base f g ≫ fst X (Y ⊗ B) = Span.left p q ≫ e ≫ fst X Y := by
    rw [← Category.assoc,w]; rfl
  rw [← l]
  have h : Step (fixFirst x Y) ((fixFirst x Y ≫ r) ≫ e) :=
    ⟨(fixFirst x Y ▷ _) ≫ H,by rw [ι₀_comp_assoc,h₀,Category.comp_id],
      by rw [ι₁_comp_assoc,h₁,Category.assoc]⟩
  have t := test _ h
  have u := familyFiber f g x t
  have z := pathsAlongWeak m wm (base f g ≫ fst X (Y ⊗ B)) (SSet.const x) u
  rw [comp_const] at z
  exact z

lemma precompFiber [C.Quasicategory] {x y G : Vertex C} {i : Arrow C}
    {r q : mappingSpace y G ⟶ mappingSpace x G}
    (hr : Precomp i r) (hq : Precomp i q) (F : Vertex (mappingSpace x G))
    (h : Contractible (paths q (SSet.const F))) : Contractible (paths r (SSet.const F)) := by
  obtain ⟨a,a₂,a₀,a₁⟩ := hr
  obtain ⟨b,b₂,b₀,b₁⟩ := hq
  obtain ⟨H,s,t⟩ := compareTriangles r q a b (a₂.trans b₂.symm) (a₀.trans b₀.symm) a₁ b₁
  have := mappingKan x G
  have := mappingKan y G
  exact fiberComparison (𝟙 _) weakId r q H s t F h

/-- Remaining fiber after evaluating a map from the coproduct at a fixed
first component. The second component is allowed to vary in families. -/
def GeneratorTest {a u b v w G : Vertex C} (l : Edge a b) (r : Edge u b)
    (s : Edge v b) (t : Edge v w) (F : Vertex (mappingSpace a G)) : Prop :=
  ∀ (e : mappingSpace b G ⟶ mappingSpace a G ⊗ mappingSpace u G)
    (p : mappingSpace b G ⟶ mappingSpace v G) (q : mappingSpace w G ⟶ mappingSpace v G),
    Precomp l.edge (e ≫ fst _ _) → Precomp r.edge (e ≫ snd _ _) →
    Precomp s.edge p → Precomp t.edge q →
    ∀ j : mappingSpace u G ⟶ mappingSpace b G,
      Step (fixFirst F (mappingSpace u G)) (j ≫ e) → Contractible (pathPullback (j ≫ p) q)

theorem extensionViaCocones [C.Quasicategory] {a u b v w z G : Vertex C}
    (l : Edge a b) (r : Edge u b) (s : Edge v b) (t : Edge v w) (k : Edge b z)
    (i : Edge a z) (F : Vertex (mappingSpace a G))
    (d : two ⟶ C) (c : Vertex (cocones d)) (hc : IsColimit d c)
    (hl : component (legs d c) (point false) = l.edge)
    (hr : component (legs d c) (point true) = r.edge)
    (D : (Λ[2,0] : SSet) ⟶ C) (P : Vertex (cocones D)) (hP : IsColimit D P)
    (hs : SSet.yonedaEquiv (horn₂₀.ι₀₁ ≫ D) = s.edge)
    (ht : SSet.yonedaEquiv (horn₂₀.ι₀₂ ≫ D) = t.edge)
    (hk : component (legs D P) (horn₂₀.ι₀₁.app _ (stdSimplex.obj₀Equiv.symm 1)) = k.edge)
    (m : C _⦋2⦌) (m₂ : C.δ 2 m = l.edge) (m₀ : C.δ 0 m = k.edge) (m₁ : C.δ 1 m = i.edge)
    (test : GeneratorTest l r s t F) :
    ∃ R : mappingSpace z G ⟶ mappingSpace a G,
      Precomp i.edge R ∧ Contractible (paths R (SSet.const F)) := by
  obtain ⟨e,he,el,er⟩ := coproductComparison d c hc l r hl hr G
  obtain ⟨p,q,f,hp,hq,hf,fk⟩ := pushoutComparison D P hP s t hs ht k hk G
  have := mappingKan a G
  have := mappingKan u G
  have := mappingKan b G
  have := mappingKan v G
  have := mappingKan w G
  have := mappingKan z G
  have := (pullbacks p q).1
  have h := fixSummand p q e he F (test e p q el er hp hq)
  have g := pathsAlongWeak f hf (Span.left p q ≫ e ≫ fst _ _) (SSet.const F) h
  rw [comp_const] at g
  exact ⟨_,precompComposite el fk m m₂ m₀ m₁,g⟩

namespace Full
open GeoVolumeTwo.MotYonedaFree

def ofIso (i : A ≅ B) : Change A B where
  atLevel n :=
    { toFun := i.hom.app n
      invFun := i.inv.app n
      left_inv := fun x => ConcreteCategory.congr_hom (NatTrans.congr_app i.hom_inv_id n) x
      right_inv := fun x => ConcreteCategory.congr_hom (NatTrans.congr_app i.inv_hom_id n) x }
  natural f x := NatTrans.naturality_apply i.hom f x

lemma restrictionMap {x y G : Vertex A} {f : Arrow A}
    {p : mappingSpace y G ⟶ mappingSpace x G} (hp : Precomp f p) (i : A ⟶ B)
    (l : mappingSpace x G ≅ mappingSpace (i.app _ x) (i.app _ G))
    (r : mappingSpace y G ≅ mappingSpace (i.app _ y) (i.app _ G))
    (hl : l.hom ≫ forgetEndpoints _ _ = forgetEndpoints _ _ ≫ act i)
    (hr : r.hom ≫ forgetEndpoints _ _ = forgetEndpoints _ _ ≫ act i) :
    Precomp (i.app _ f) (r.inv ≫ p ≫ l.hom) := by
  obtain ⟨t,a,b,c⟩ := hp
  refine ⟨r.inv ≫ t ≫ (ihom Δ[2]).map i,?_,?_,?_⟩
  · rw [Category.assoc,GeoVolumeTwo.MotYonedaFree.Transport.postFace,a,SSet.const_comp,
      comp_const,act,namedPost,SSet.yonedaEquiv_symm_comp]
  · rw [Category.assoc,GeoVolumeTwo.MotYonedaFree.Transport.postFace,b,← hr,Iso.inv_hom_id_assoc]
  · rw [Category.assoc,GeoVolumeTwo.MotYonedaFree.Transport.postFace,c,Category.assoc,
      Category.assoc r.inv,Category.assoc p,hl]

lemma forwardIso (P : Vertex A → Prop) (x y : Vertex (fullPart A P : SSet)) :
    ∃ i : mappingSpace x y ≅ mappingSpace x.val y.val,
      i.hom ≫ forgetEndpoints _ _ = forgetEndpoints _ _ ≫ act (fullPart A P).ι := by
  obtain ⟨i,h⟩ := fullMapping P x y
  refine ⟨i.symm,?_⟩
  apply (cancel_epi i.hom).mp
  rw [← Category.assoc,← Category.assoc i.hom,h]
  rw [Category.assoc]; exact i.hom_inv_id_assoc _

lemma fiber [A.Quasicategory] (P : Vertex A → Prop) {x y G : Vertex (fullPart A P : SSet)}
    (f : Edge x y) (r : mappingSpace y.val G.val ⟶ mappingSpace x.val G.val)
    (hr : Precomp f.edge.val r) (F : Vertex (mappingSpace x.val G.val))
    (test : ∀ w : Vertex (mappingSpace x G), (mapOn (fullPart A P).ι x G).app _ w = F →
      ∃ p : mappingSpace y G ⟶ mappingSpace x G, Precomp f.edge p ∧
        Contractible (paths p (SSet.const w))) :
    Contractible (paths r (SSet.const F)) := by
  obtain ⟨l,hl⟩ := forwardIso P x G
  obtain ⟨k,hk⟩ := forwardIso P y G
  have e : mapOn (fullPart A P).ι x G = l.hom := mapExt hl.symm
  obtain ⟨w,hw⟩ := ((ofIso l).atLevel _).surjective F
  obtain ⟨p,hp,h⟩ := test w (by rw [e]; exact hw)
  have t := restrictionMap hp (fullPart A P).ι l k hl hk
  apply precompFiber hr t
  have m : Change.Matched (ofIso k) (ofIso l) p (k.inv ≫ p ≫ l.hom) := by
    intro n z
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (k.hom_inv_id_assoc (p ≫ l.hom)).symm n) z
  rw [← hw]
  exact Change.contract (Change.path m (Change.matConst _ _ w)) h

end Full

open Mot.Monoidal GeoVolumeTwo.MotYonedaFree.Transport

/-- The free-generator comparison needed after the two colimit calculations.
Only the monoidal data at the coproduct and the two images of the discrete
generators are needed here. -/
def FreeFiber : Prop :=
  ∀ {A B G : Vertex SM.{u}} (T : Vertex (Ob A.val))
    (U : Generator (Δ[0] : SSet.{u})) (D : Generator two.{u}) (J : Generator walking.{u})
    (a : Edge A B) (b : Edge U.obj B) (l : Edge D.obj B) (r : Edge D.obj J.obj),
    ProductAt (unname B.val) (send a T)
      (send b (U.atObj (stdSimplex.obj₀Equiv.symm 0))) (send l (D.atObj (point false))) →
    UnitAt (unname B.val) (send l (D.atObj (point true))) →
    (∀ k, Same (send r (D.atObj (point k))) (J.atObj (fun _ => ULift.up k))) →
    ∀ F : Vertex (mappingSpace A G),
      InvertsAt T ((mapOn inc A G).app _ F) → GeneratorTest a b l r F

lemma edgeExtensions {A B : Vertex Ambient.{u}} (T : Vertex (Ob A)) (f : Edge A B)
    (h : ∀ G : Vertex Ambient.{u}, Segal G →
      ∀ r : mappingSpace B G ⟶ mappingSpace A G, Precomp f.edge r →
        ∀ F, InvertsAt T F → Contractible (paths r (SSet.const F))) :
    Extensions f.edge ((eqToHom (congrArg Ob f.src_eq).symm).app _ T) := by
  obtain ⟨e,s,t⟩ := f
  subst A B
  exact h

theorem smallExtensionsOfFreeFiber [Ambient.{u}.Quasicategory] [SM.{u}.Quasicategory]
    (hf : FreeFiber.{u}) {A B : Vertex SM.{u}} (T : Vertex (Ob A.val)) (i : Edge A B)
    (h : Construction T i) :
    Extensions (i.map inc).edge ((eqToHom (congrArg Ob (i.map inc).src_eq).symm).app _ T) := by
  apply edgeExtensions T (i.map inc)
  intro G hG R hR F hF
  let G' : Vertex SM.{u} := ⟨G,by
    intro j
    have hj : j = 𝟙 (op ⦋0⦌) := Subsingleton.elim _ _
    rw [hj,CategoryTheory.Functor.map_id]
    exact hG⟩
  apply Full.fiber Segal (G := G') i R hR F
  intro f hfm
  obtain ⟨U,D,J,b₀,a,b,d,c,hc,ha,hb,l,r,s,p,q,prod,unit,walk,hl,hr,hp,hq,z,z₂,z₀,z₁⟩ := h
  have he : InvertsAt T ((mapOn inc A G').app _ f) := by rw [hfm]; exact hF
  exact extensionViaCocones a b l r q i f d c hc ha hb s p hp hl hr hq z z₂ z₀ z₁
    (hf T U D J a b l r prod unit walk f he)
end GeoVolumeTwo.MotInverseSmallExtensions
end
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotInverseSmallExtensions
open Mot MotKan MotMappingCore SSet Mot.MappingUniversal MotMappingCore.Pointwise
  MotMappingCore.Pointwise.Comparison Mot.Relations Mot.MappingCore
variable {A B C T J : SSet.{u}}
open Mot.Inverse
open CategoryTheory.Limits
variable {D : SSet.{u}}
open HomotopicalAlgebra
open MotMappingCopowers

lemma contractWeak [A.KanComplex] [B.KanComplex] (e : A ⟶ B)
    (he : Mot.WeakEquivalence e) (h : Contractible B) : Contractible A := by
  intro n a
  obtain ⟨b,k⟩ := h n (a ≫ e)
  obtain ⟨d,_,l,_⟩ := (homotopyTest e).mpr he n a b (fst _ _ ≫ a ≫ e) rfl k.symm
  exact ⟨d,l⟩

lemma contractIff [A.KanComplex] [B.KanComplex] (e : A ⟶ B)
    (he : Mot.WeakEquivalence e) : Contractible A ↔ Contractible B := by
  obtain ⟨r,l,k⟩ := MotMappingCopowers.inverse e he
  exact ⟨contractWeak r (isoOfInverse r e (.symm _ _ (.rel _ _ l)) (.symm _ _ (.rel _ _ k))),
    contractWeak e he⟩

lemma timesWeak [A.KanComplex] [B.KanComplex] [C.KanComplex] [D.KanComplex]
    {p : A ⟶ C} {q : B ⟶ D} (hp : Mot.WeakEquivalence p) (hq : Mot.WeakEquivalence q) :
    Mot.WeakEquivalence (times p q) := by
  have := productKan (A := A) (B := B)
  have := productKan (A := C) (B := B)
  have := productKan (A := C) (B := D)
  have := productKan (A := B) (B := C)
  have := productKan (A := D) (B := C)
  have h : Mot.WeakEquivalence ((β_ C B).hom) :=
    (weakIso _).mpr (anodyneIso _ (anodyneExtensions.of_isIso _))
  exact weakComp (whiskerWeak p hp)
    (weakPostIso (weakComp h (whiskerWeak q hq)) (β_ D C))

lemma postTarget [A.KanComplex] [B.KanComplex] [C.KanComplex]
    (f g : A ⟶ B) (e : B ⟶ C) (he : Mot.WeakEquivalence e)
    (h : Contractible (paths (f ≫ e) (g ≫ e))) : Contractible (paths f g) := by
  have := endsFibration B
  have := endsFibration C
  have : (Arr B).KanComplex := inferInstance
  have : (Arr C).KanComplex := inferInstance
  have := productKan (A := B) (B := B)
  have := productKan (A := C) (B := C)
  have := pathsKan f g
  have := pathsKan (f ≫ e) (g ≫ e)
  have w : Mot.WeakEquivalence (act e) := by
    apply GeoVolumeTwo.MotYonedaFree.Transport.cancelWeak
      ((weakIso (src C)).mpr (trivialIso _ (endTrivial C 0)))
    have k : act e ≫ src C = src B ≫ e := ev (𝟙 _) e 0
    rw [k]
    exact weakComp ((weakIso _).mpr (trivialIso _ (endTrivial B 0))) he
  let d := leg f g
  let b := base f g
  have l : (d ≫ act e) ≫ src C = b ≫ f ≫ e := by
    rw [src,ev,← src,show d ≫ src B = b ≫ f from (endsOf (𝟙 _)).1,Category.assoc]
  have r : (d ≫ act e) ≫ tgt C = b ≫ g ≫ e := by
    rw [tgt,ev,← tgt,show d ≫ tgt B = b ≫ g from (endsOf (𝟙 _)).2,Category.assoc]
  let m : paths f g ⟶ paths (f ≫ e) (g ≫ e) := pack b (d ≫ act e) l r
  apply contractWeak m _ h
  have eq : act e ≫ ends (src C) (tgt C) = ends (src B) (tgt B) ≫ times e e :=
    CartesianMonoidalCategory.hom_ext _ _ (ev (𝟙 _) e 0) (ev (𝟙 _) e 1)
  exact GeoVolumeTwo.MotYonedaFree.Restriction.Transformations.Cylinder.Paths.pullWeak
    (show m ≫ leg _ _ = d ≫ act e from rfl)
    (show m ≫ base _ _ = b ≫ 𝟙 _ from rfl)
    (show 𝟙 A ≫ ends (f ≫ e) (g ≫ e) = ends f g ≫ times e e from rfl)
    eq (fiberProductSquare _ _).flip (fiberProductSquare _ _).flip w (timesWeak he he) weakId

def arrowPair (a : T ⟶ Arr A) (b : T ⟶ Arr B) : T ⟶ Arr (A ⊗ B) :=
  curry (CartesianMonoidalCategory.lift (uncurry a) (uncurry b))

lemma arrowPairFst (a : T ⟶ Arr A) (b : T ⟶ Arr B) :
    arrowPair a b ≫ act (fst _ _) = a := by
  apply uncurry_injective
  rw [act,uncurry_natural_right,arrowPair,uncurry_curry,lift_fst]

lemma arrowPairSnd (a : T ⟶ Arr A) (b : T ⟶ Arr B) :
    arrowPair a b ≫ act (snd _ _) = b := by
  apply uncurry_injective
  rw [act,uncurry_natural_right,arrowPair,uncurry_curry,lift_snd]

lemma arrowPairExt {a b : T ⟶ Arr (A ⊗ B)}
    (h : a ≫ act (fst _ _) = b ≫ act (fst _ _))
    (k : a ≫ act (snd _ _) = b ≫ act (snd _ _)) : a = b := by
  apply uncurry_injective
  apply CartesianMonoidalCategory.hom_ext
  · simpa only [act,uncurry_natural_right] using congrArg uncurry h
  · simpa only [act,uncurry_natural_right] using congrArg uncurry k

/-- With both coordinates free, first extend the path starting at the unit.
Its endpoint fixes the required endpoint of the remaining path. -/
theorem diagonalContract [C.KanComplex] (b : Vertex C) :
    Contractible (pathPullback (ends (𝟙 C) (SSet.const b)) (ends (𝟙 C) (𝟙 C))) := by
  intro n a
  let d := a ≫ first _ _
  let z := a ≫ second _ _
  let x := z ≫ act (fst C C)
  let y := z ≫ act (snd C C)
  have s : x ≫ src C = d ≫ fst C C := by
    have h := congrArg (· ≫ fst C C) (endsOf a).1
    exact (ev z (fst C C) 0).trans h
  have t : y ≫ src C = SSet.const b := by
    exact (ev z (snd C C) 0).trans ((congrArg (· ≫ snd C C) (endsOf a).1).trans (comp_const (d ≫ fst _ _) b))
  have u : x ≫ tgt C = d ≫ snd C C := by
    exact (ev z (fst C C) 1).trans (congrArg (· ≫ fst C C) (endsOf a).2)
  have v : y ≫ tgt C = d ≫ snd C C := by
    have h := congrArg (· ≫ snd C C) (endsOf a).2
    exact (ev z (snd C C) 1).trans h
  have : HasLiftingProperty ∂Δ[n].ι (src C) := (MotKan.boundary _).mpr (endTrivial C 0) n
  let sq : CommSq y ∂Δ[n].ι (src C) (SSet.const b) := ⟨t.trans (comp_const _ _).symm⟩
  have : HasLiftingProperty ∂Δ[n].ι (tgt C) := (MotKan.boundary _).mpr (endTrivial C 1) n
  let sq' : CommSq x ∂Δ[n].ι (tgt C) (sq.lift ≫ tgt C) :=
    ⟨by rw [← Category.assoc,sq.fac_left,v,u]⟩
  let l := ends (sq'.lift ≫ src C) (sq.lift ≫ tgt C)
  let p := arrowPair sq'.lift sq.lift
  have ps : p ≫ src _ = l ≫ fst _ _ ≫ ends (𝟙 C) (SSet.const b) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [src,← ev,arrowPairFst]; rfl
    · rw [src,← ev,arrowPairSnd,sq.fac_right]; exact (comp_const (l ≫ fst _ _) b).symm
  have pt : p ≫ tgt _ = l ≫ snd _ _ ≫ ends (𝟙 C) (𝟙 C) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [tgt,← ev,arrowPairFst,sq'.fac_right]; rfl
    · rw [tgt,← ev,arrowPairSnd]; rfl
  refine ⟨pack l p ps pt,over_ext ?_ ?_⟩
  · change ∂Δ[n].ι ≫ l = d
    apply CartesianMonoidalCategory.hom_ext
    · change (∂Δ[n].ι ≫ sq'.lift) ≫ src C = _
      rw [sq'.fac_left,s]
    · change (∂Δ[n].ι ≫ sq.lift) ≫ tgt C = _
      rw [sq.fac_left,v]
  · change ∂Δ[n].ι ≫ p = z
    apply arrowPairExt
    · rw [Category.assoc,arrowPairFst,sq'.fac_left]
    · rw [Category.assoc,arrowPairSnd,sq.fac_left]

lemma relContract [A.KanComplex] [B.KanComplex] {f g : A ⟶ B}
    (h : Rel f g) (p : C ⟶ B) [Fibration p] :
    Contractible (fiberProduct f p) ↔ Contractible (fiberProduct g p) := by
  have k (q : A ⟶ B) : (fiberProduct q p).KanComplex := by
    have : Fibration (first q p) := by
      have hp := (HomotopicalAlgebra.fibration_iff p).mp inferInstance
      apply (HomotopicalAlgebra.fibration_iff _).mpr
      rw [modelCategoryQuillen.fibrations_eq] at hp ⊢
      exact MorphismProperty.of_isPullback (fiberProductSquare q p).flip hp
    exact isFibrant_of_fibration (first q p)
  induction h with
  | refl => rfl
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j
  | rel a b e =>
    have := k a
    have := k b
    obtain ⟨H,s,t⟩ := e
    obtain ⟨v,hv,_⟩ := changeHomotopy p _ _ H s t
    exact contractIff v hv

lemma relEnds {f g : A ⟶ B} (h : Rel f g) {p q : A ⟶ B} (k : Rel p q) :
    Rel (ends f p) (ends g q) := by
  have u : Rel (ends f p) (ends g p) := by
    induction h with
    | refl => exact .refl _
    | symm _ _ _ i => exact .symm _ _ i
    | trans _ _ _ _ _ i j => exact .trans _ _ _ i j
    | rel _ _ e =>
      obtain ⟨H,s,t⟩ := e
      exact .rel _ _ ⟨ends H (fst _ _ ≫ p),CartesianMonoidalCategory.hom_ext _ _ s rfl,
        CartesianMonoidalCategory.hom_ext _ _ t rfl⟩
  refine .trans _ _ _ u ?_
  clear u
  induction k with
  | refl => exact .refl _
  | symm _ _ _ i => exact .symm _ _ i
  | trans _ _ _ _ _ i j => exact .trans _ _ _ i j
  | rel _ _ e =>
    obtain ⟨H,s,t⟩ := e
    exact .rel _ _ ⟨ends (fst _ _ ≫ g) H,CartesianMonoidalCategory.hom_ext _ _ rfl s,
      CartesianMonoidalCategory.hom_ext _ _ rfl t⟩

/-- A path pullback over a pair of objects. The right arm is equivalent to
the diagonal, and on the left the first coordinate varies by an equivalence
while the second is homotopic to a fixed unit. -/
theorem diagonalTest [A.KanComplex] [B.KanComplex] [C.KanComplex] [D.KanComplex]
    (f : A ⟶ C) (g : B ⟶ C) (e : C ⟶ D ⊗ D) (he : Mot.WeakEquivalence e)
    (b : Vertex D)
    (hf : Mot.WeakEquivalence (f ≫ e ≫ fst _ _))
    (hu : Rel (f ≫ e ≫ snd _ _) (SSet.const b))
    (hg : Mot.WeakEquivalence (g ≫ e ≫ fst _ _))
    (hw : Rel (g ≫ e ≫ snd _ _) (g ≫ e ≫ fst _ _)) :
    Contractible (pathPullback f g) := by
  have := productKan (A := A) (B := B)
  have := productKan (A := D) (B := D)
  have := productKan (A := D ⊗ D) (B := D ⊗ D)
  have := endsFibration (D ⊗ D)
  let p := f ≫ e ≫ fst _ _
  let q := g ≫ e ≫ fst _ _
  have l : Rel (f ≫ e) (ends p (SSet.const b)) := relEnds (.refl p) hu
  have r : Rel (g ≫ e) (ends q q) := relEnds (.refl q) hw
  apply postTarget (fst _ _ ≫ f) (snd _ _ ≫ g) e he
  rw [Category.assoc,Category.assoc]
  apply (relContract (relEnds (preRel (fst A B) l) (preRel (snd A B) r))
    (ends (evalAt _ 1 0) (evalAt _ 1 1))).mpr
  have t := pathsAlongWeak (times p q) (timesWeak hf hg)
    (fst D D ≫ ends (𝟙 D) (SSet.const b)) (snd D D ≫ ends (𝟙 D) (𝟙 D)) (diagonalContract b)
  have s : times p q ≫ fst D D ≫ ends (𝟙 D) (SSet.const b) =
      fst A B ≫ ends p (SSet.const b) := by
    apply CartesianMonoidalCategory.hom_ext
    · rfl
    · exact (comp_const (times p q ≫ fst _ _) b).trans (comp_const (fst A B) b).symm
  rw [s] at t
  exact t
end GeoVolumeTwo.MotInverseSmallExtensions
end
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotInverseSmallExtensions
open Mot MotKan MotMappingCore SSet Mot.MappingUniversal MotMappingCore.Pointwise
  MotMappingCore.Pointwise.Comparison Mot.Relations Mot.MappingCore
variable {A B C T J : SSet.{u}}
open Mot.Inverse
open CategoryTheory.Limits
variable {D : SSet.{u}}
open HomotopicalAlgebra
open MotMappingCopowers
open Mot.Monoidal GeoVolumeTwo.MotYonedaFree.Transport

lemma namedUnname (x : Vertex (Mapping A B)) : Named (unname x) = x := nameDecode x

abbrev oneAt (x : Vertex SM.{u}) := Monoidal.ev.app _ x.val

/-- The free comparison with the actual mapping space of the full Segal
subcategory as its domain. It retains the category edge and the entire
triangle witnessing restriction along the generating objects. -/
lemma generatorComparison [SM.{u}.Quasicategory] [Ambient.{u}.Quasicategory]
    {K : SSet.{u}} (U : Generator K) (G : Vertex SM.{u}) :
    ∃ (a : Arrow Categories.{u}) (p : mappingSpace U.obj G ⟶
        mappingSpace (Categories.δ 1 a) (oneAt G))
      (h : mappingSpace U.obj G ⟶ Tri Categories),
      Realizes a (singleton K ≫ U.s) ∧ Categories.δ 0 a = oneAt U.obj ∧
      Mot.WeakEquivalence p ∧
      h ≫ edgeRestriction _ 2 = SSet.const (Named (SSet.yonedaEquiv.symm a)) ∧
      h ≫ edgeRestriction _ 0 = forgetEndpoints _ _ ≫ act (inc ≫ Monoidal.ev) ∧
      h ≫ edgeRestriction _ 1 = p ≫ forgetEndpoints _ _ := by
  obtain ⟨_,a,r,t,w⟩ := U.free
  rw [namedUnname] at t
  specialize w ⟨unname G.val,GeoVolumeTwo.MotYonedaFree.onPart G⟩
  change ∃ (p : mappingSpace (Named (unname U.obj.val)) (Named (unname G.val)) ⟶
      mappingSpace (Categories.δ 1 a) (Monoidal.ev.app _ (Named (unname G.val))))
      (h : mappingSpace (Named (unname U.obj.val)) (Named (unname G.val)) ⟶ Tri Categories),
      Mot.WeakEquivalence p ∧ h ≫ edgeRestriction _ 2 =
        SSet.const (Named (SSet.yonedaEquiv.symm a)) ∧
        h ≫ edgeRestriction _ 0 = forgetEndpoints _ _ ≫ act Monoidal.ev ∧
        h ≫ edgeRestriction _ 1 = p ≫ forgetEndpoints _ _ at w
  rw [namedUnname,namedUnname] at w
  obtain ⟨p,h,hp,s,u,v⟩ := w
  obtain ⟨i,hi⟩ := Full.forwardIso Segal U.obj G
  have := mappingKan U.obj G
  have := mappingKan U.obj.val G.val
  have : Categories.{u}.Quasicategory := MotCategoriesQuasi.quasi
  have := mappingKan (Categories.δ 1 a) (oneAt G)
  have wi : Mot.WeakEquivalence i.hom :=
    (weakIso _).mpr (anodyneIso _ (anodyneExtensions.of_isIso _))
  refine ⟨a,i.hom ≫ p,i.hom ≫ h,r,t,weakComp wi hp,?_,?_,?_⟩
  · rw [Category.assoc,s,comp_const]
  · rw [Category.assoc,u,← Category.assoc,hi,Category.assoc,act,act,
        ← CategoryTheory.Functor.map_comp]
  · rw [Category.assoc,v,Category.assoc]

abbrev raised (C : SSet.{u}) := SSet.uliftFunctor.{u+1,u}.obj (Inverse.core C)
abbrev raisedMap (p : Inverse.core C ⟶ Inverse.core C) :=
  SSet.uliftFunctor.{u+1,u}.map p

lemma raisedKan (C : SSet.{u}) [C.Quasicategory] : (raised C).KanComplex := by
  have : (Inverse.core C).KanComplex := MotCategoriesQuasi.coreKan
  exact MotMappingEnriched.liftKan _

lemma raisedWeak [C.Quasicategory] (p : Inverse.core C ⟶ Inverse.core C)
    (h : Mot.WeakEquivalence p) : Mot.WeakEquivalence (raisedMap p) := by
  have : (Inverse.core C).KanComplex := MotCategoriesQuasi.coreKan
  have : (SSet.uliftFunctor.{u+1,u}.obj (Inverse.core C)).KanComplex := raisedKan C
  exact GeoVolumeTwo.MotYonedaFree.Restriction.weakMatched
    (GeoVolumeTwo.MotYonedaFree.Change.matUp.{u,u+1} p) h

lemma obQuasi (G : Vertex SM.{u}) : (Ob G.val).Quasicategory :=
  ((unname G.val).app (op ⦋0⦌) (nerveEquiv.symm (⟨1⟩ : PointedArity.{u+1})) |>.ob 0).property

abbrev Objects (G : Vertex SM.{u}) := raised (Ob G.val)

lemma objectKan (G : Vertex SM.{u}) : (Objects G).KanComplex := by
  have := obQuasi G
  exact raisedKan _

lemma chooseUnit (G : Vertex SM.{u}) : ∃ e, UnitAt (unname G.val) e := by
  have h : Segal G.val := GeoVolumeTwo.MotYonedaFree.onPart G
  obtain ⟨s,_⟩ := h 0
  let z := s.app (op ⦋0⦌) (fun i => Fin.elim0 i)
  exact ⟨(unitMap (unname G.val)).app _ z,z,⟨Iso.refl _⟩⟩

def Multiplication (G : Vertex SM.{u}) (x : Vertex (Ob G.val))
    (p : Objects G ⟶ Objects G) : Prop :=
  let C := Ob G.val
  let F := unname G.val
  let j := (SmallCategories.core C).ι
  ∃ (t : C ⟶ value F 2) (q : Inverse.core C ⟶ Inverse.core C),
    NaturallyEquivalent (t ≫ projection F 2 0) (SSet.const x) ∧
    NaturallyEquivalent (t ≫ projection F 2 1) (𝟙 C) ∧
    q ≫ j = j ≫ t ≫ fold F ∧ p = raisedMap q

lemma multiplicationWeak (choices : Inverse.Expected.choices.{u}) (G : Vertex SM.{u})
    (x : Vertex (Ob G.val)) (h : Inverse.Invertible (unname G.val) x) :
    ∃ p, Multiplication G x p ∧ Mot.WeakEquivalence p := by
  obtain ⟨e,he⟩ := chooseUnit G
  obtain ⟨t,q,b,s,v,k,_,_,w⟩ := choices
    ⟨unname G.val,GeoVolumeTwo.MotYonedaFree.onPart G⟩ x e he
  have := obQuasi G
  exact ⟨raisedMap q,⟨t,q,s,v,k,rfl⟩,raisedWeak q (w h).2.1⟩

def corePoint {C : SSet.{u}} (x : Vertex C) : Vertex (raised C) :=
  ULift.up ⟨x,by
    intro a
    have e : a = SimplexCategory.σ (0 : Fin 1) := Subsingleton.elim _ _
    rw [e]; exact goodConstant _ _⟩

/-- Evaluation data on the full part. These are intermediate properties
to prove for arity-one evaluation. All equations are on simplicial families. -/
structure Evaluation (G : Vertex SM.{u}) where
  atObj : ∀ {A : Vertex SM.{u}}, Vertex (Ob A.val) → (mappingSpace A G ⟶ Objects G)
  natural : ∀ {A B : Vertex SM.{u}} (a : Edge A B)
    (p : mappingSpace B G ⟶ mappingSpace A G), Precomp a.edge p →
    ∀ T, Rel (p ≫ atObj T) (atObj (send a T))
  same : ∀ {A : Vertex SM.{u}} {x y : Vertex (Ob A.val)}, Same x y →
    Rel (atObj (A := A) x) (atObj (A := A) y)
  valueAt : ∀ {A : Vertex SM.{u}} {T : Vertex (Ob A.val)} (F : Vertex (mappingSpace A G)),
    InvertsAt T ((mapOn inc A G).app _ F) →
      ∃ x, Inverse.Invertible (unname G.val) x ∧
        ∀ U : SSet.{u+1}, Rel (SSet.const (X := U) ((atObj T).app _ F)) (SSet.const (corePoint x))
  preservesUnit : ∀ {A : Vertex SM.{u}} {e : Vertex (Ob A.val)}, UnitAt (unname A.val) e →
    ∃ b, Rel (atObj (A := A) e) (SSet.const b)
  preservesProduct : ∀ {A : Vertex SM.{u}} {x y z : Vertex (Ob A.val)},
    ProductAt (unname A.val) x y z →
    ∀ {V : SSet.{u+1}} (j : V ⟶ mappingSpace A G)
      {X : Vertex (Ob G.val)} {p : Objects G ⟶ Objects G},
    Multiplication G X p → Rel (j ≫ atObj x) (SSet.const (corePoint X)) →
      Rel (j ≫ atObj z) (j ≫ atObj y ≫ p)
  single : ∀ U : Generator (Δ[0] : SSet.{u}), Mot.WeakEquivalence
    (atObj (A := U.obj) (U.atObj (stdSimplex.obj₀Equiv.symm 0)))
  discrete : ∀ D : Generator two.{u}, Mot.WeakEquivalence
    (ends (atObj (A := D.obj) (D.atObj (point false))) (atObj (A := D.obj) (D.atObj (point true))))
  walk : ∀ J : Generator walking.{u},
    Mot.WeakEquivalence (atObj (A := J.obj) (J.atObj (fun _ => ULift.up false))) ∧
    Rel (atObj (A := J.obj) (J.atObj (fun _ => ULift.up true)))
      (atObj (A := J.obj) (J.atObj (fun _ => ULift.up false)))

lemma relWeak [A.KanComplex] [B.KanComplex] {f g : A ⟶ B} (h : Rel f g)
    (w : Mot.WeakEquivalence g) : Mot.WeakEquivalence f :=
  (weakIso _).mpr ((moveIso h).mpr ((weakIso _).mp w))

lemma relChain {f g h : A ⟶ B} (u : Rel f g) (v : Rel g h) : Rel f h :=
  .trans _ _ _ u v

lemma relBack {f g : A ⟶ B} (u : Rel f g) : Rel g f := .symm _ _ u

lemma freeFiberOfEvaluation [SM.{u}.Quasicategory] (choices : Inverse.Expected.choices.{u})
    (E : ∀ G : Vertex SM.{u}, Evaluation G) : FreeFiber.{u} := by
  intro A B G T U D J a b l r prod unit hwalk F hF e p q ha hb hl hr j hj
  let V := mappingSpace U.obj G
  let ev := @Evaluation.atObj _ (E G)
  let d := fun k => ev (A := D.obj) (D.atObj (point k))
  let W := fun k => ev (A := J.obj) (J.atObj (fun _ => ULift.up k))
  let u := U.atObj (stdSimplex.obj₀Equiv.symm 0)
  have := mappingKan U.obj G
  have := mappingKan J.obj G
  have := mappingKan D.obj G
  have := objectKan G
  obtain ⟨X,hX,fx⟩ := (E G).valueAt F hF
  obtain ⟨m,hm,mw⟩ := multiplicationWeak choices G X hX
  have he : Rel (j ≫ e) (fixFirst F V) := relBack (.rel _ _ hj)
  have firstEq : Rel (j ≫ ev (A := B) (send a T)) (SSet.const (corePoint X)) := by
    refine relChain (relBack (preRel j ((E G).natural a _ ha T))) ?_
    have h := post he (fst _ _ ≫ ev (A := A) T)
    have ht : fixFirst F V ≫ fst _ _ ≫ ev (A := A) T = SSet.const ((ev (A := A) T).app _ F) :=
      SSet.const_comp _ _
    rw [ht] at h
    exact relChain h (fx V)
  have secondEq : Rel (j ≫ ev (A := B) (send b u)) (ev (A := U.obj) u) := by
    refine relChain (relBack (preRel j ((E G).natural b _ hb u))) ?_
    exact post he (snd _ _ ≫ ev (A := U.obj) u)
  have left (k : Bool) : Rel ((j ≫ p) ≫ d k) (j ≫ ev (A := B) (send l (D.atObj (point k)))) :=
    preRel j ((E G).natural l _ hl _)
  have right (k : Bool) : Rel (q ≫ d k) (W k) :=
    relChain ((E G).natural r _ hr _) ((E G).same (hwalk k))
  obtain ⟨o,ho⟩ := (E G).preservesUnit unit
  obtain ⟨jw,jr⟩ := (E G).walk J
  have eq : Rel ((j ≫ p) ≫ d false) (ev (A := U.obj) u ≫ m) :=
    relChain (left false) (relChain ((E G).preservesProduct prod j hm firstEq) (post secondEq m))
  have eq' : Rel ((j ≫ p) ≫ d true) (SSet.const o) := by
    have h := preRel j ho
    rw [comp_const] at h
    exact relChain (left true) h
  exact diagonalTest (j ≫ p) q (ends (d false) (d true)) ((E G).discrete D) o
    (relWeak eq (weakComp ((E G).single U) mw)) eq' (relWeak (right false) jw)
    (relChain (right true) (relChain jr (relBack (right false))))
end GeoVolumeTwo.MotInverseSmallExtensions
end
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotInverseSmallExtensions
open Mot MotKan MotMappingCore SSet Mot.MappingUniversal MotMappingCore.Pointwise
  MotMappingCore.Pointwise.Comparison Mot.Relations Mot.MappingCore
variable {A B C T J : SSet.{u}}
open Mot.Inverse
open CategoryTheory.Limits
variable {D : SSet.{u}}
open HomotopicalAlgebra
open MotMappingCopowers
open Mot.Monoidal GeoVolumeTwo.MotYonedaFree.Transport

namespace Core
open MotCategoriesQuasi
def res (f : A ⟶ B) : Inverse.core A ⟶ Inverse.core B :=
  toCore ((SmallCategories.core A).ι ≫ f) (fun a => good_map f (coreEdge a))

def up (f : A ⟶ B) : raised A ⟶ raised B :=
  SSet.uliftFunctor.{u+1,u}.map (res f)

lemma coreLine {x : C _⦋1⦌} (h : Good x) :
    x ∈ (SmallCategories.core C).obj (op ⦋1⦌) := by
  have m := triangleCore (C.σ 0 x) (by
    intro i
    fin_cases i
    · erw [δ_comp_σ_self_apply 0 x]; exact h
    · erw [δ_comp_σ_succ_apply 0 x]; exact h
    · erw [δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) x]; exact goodConstant _ _)
  have k := (MotCategoriesQuasi.core C).map (SimplexCategory.δ (0 : Fin 3)).op m
  change C.δ 0 (C.σ 0 x) ∈ (MotCategoriesQuasi.core C).obj (op ⦋1⦌) at k
  exact (show C.δ 0 (C.σ 0 x) = x from δ_comp_σ_self_apply 0 x) ▸ k

lemma coreStep [A.Quasicategory] [B.Quasicategory] {f g : A ⟶ B}
    (h : NaturallyEquivalent f g) : Step (res f) (res g) := by
  have : (Mapping A B).Quasicategory := MotMappingCore.exponentials.2 _ _
  obtain ⟨e,he⟩ := representative h.some.hom
  have hh : Good e.edge := (good_iff e).mpr (by rw [he]; exact h.some.isIso_hom)
  let M := Mapping A B
  have : (Inverse.core A).KanComplex := coreKan
  have : (Inverse.core M).KanComplex := coreKan
  let E : Inverse.core A ⊗ Inverse.core M ⟶ B :=
    ((SmallCategories.core A).ι ⊗ₘ (SmallCategories.core M).ι) ≫ uncurry (𝟙 M)
  have := productKan (A := Inverse.core A) (B := Inverse.core M)
  let P := toCore E (fun a => good_map E (kanGood _ a))
  let l : Δ[1] ⟶ Inverse.core M := SSet.yonedaEquiv.symm ⟨e.edge,coreLine hh⟩
  have en := cutEnd (𝟙 _) (l ≫ (SmallCategories.core M).ι) e (by
    rw [Category.id_comp, SSet.yonedaEquiv_comp]; unfold l; rw [Equiv.apply_symm_apply]; rfl)
  rw [Category.id_comp] at en
  have endEq (i : Fin 2) (q : A ⟶ B)
      (w : (evalAt M 1 i).app _ (Named (l ≫ (SmallCategories.core M).ι)) = Named q) :
      CartesianMonoidalCategory.lift (𝟙 (Inverse.core A)) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ (Inverse.core A ◁ l) ≫ P = res q := by
    change (evaluate M (stdSimplex.obj₀Equiv.symm i)).app _ (Named (l ≫ (SmallCategories.core M).ι)) = _ at w
    rw [namedEval] at w
    apply (cancel_mono (SmallCategories.core B).ι).mp
    change CartesianMonoidalCategory.lift (𝟙 (Inverse.core A)) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ (Inverse.core A ◁ l) ≫ E = (SmallCategories.core A).ι ≫ q
    have k := SSet.const_comp (X := Inverse.core A) (stdSimplex.obj₀Equiv.symm i)
      (l ≫ (SmallCategories.core M).ι)
    rw [w,constName] at k
    unfold E
    rw [← Category.assoc,← Category.assoc]
    change CartesianMonoidalCategory.lift (SmallCategories.core A).ι
      (SSet.const _ ≫ l ≫ (SmallCategories.core M).ι) ≫ uncurry (𝟙 M) = _
    rw [k]
    change (SmallCategories.core A).ι ≫ (ρ_ _).inv ≫ (A ◁ name q) ≫ uncurry (𝟙 M) = _
    rw [← uncurry_natural_left,Category.comp_id,name,uncurry_curry,Iso.inv_hom_id_assoc]
  exact ⟨_,endEq 0 f en.1,endEq 1 g en.2⟩

lemma equivRel [A.Quasicategory] [B.Quasicategory] {f g : A ⟶ B}
    (h : NaturallyEquivalent f g) : Rel (up f) (up g) :=
  .rel _ _ (GeoVolumeTwo.MotYonedaFree.Restriction.stepMatched
    (GeoVolumeTwo.MotYonedaFree.Change.matUp.{u,u+1} (res f))
    (GeoVolumeTwo.MotYonedaFree.Change.matUp.{u,u+1} (res g)) (coreStep h))

lemma upComp (f : A ⟶ B) (g : B ⟶ C) : up (f ≫ g) = up f ≫ up g := rfl
lemma upId (A : SSet.{u}) : up (𝟙 A) = 𝟙 (raised A) := rfl
lemma upConst (x : Vertex B) : up (SSet.const (X := A) x) =
    SSet.const (corePoint x) := rfl

lemma upWeak [A.Quasicategory] [B.Quasicategory] {f : A ⟶ B}
    (h : CategoricalEquivalence f) : Mot.WeakEquivalence (up f) := by
  have := raisedKan A
  have := raisedKan B
  obtain ⟨g,l,r⟩ := h
  exact isoOfInverse _ (up g) (equivRel l) (equivRel r)

lemma arityQuasi (G : Vertex SM.{u}) (n : ℕ) : (value (unname G.val) n).Quasicategory :=
  ((unname G.val).app (op ⦋0⦌) (nerveEquiv.symm (⟨n⟩ : PointedArity.{u+1})) |>.ob 0).property

lemma zero (G : Vertex SM.{u}) :
    ∃ b, Rel (up (unitMap (unname G.val))) (SSet.const b) := by
  have h : Segal G.val := GeoVolumeTwo.MotYonedaFree.onPart G
  obtain ⟨s,l,_⟩ := h 0
  have := arityQuasi G 0
  have r := post (relBack (equivRel l)) (up (unitMap (unname G.val)))
  let b := s.app (op ⦋0⦌) (fun i => Fin.elim0 i)
  have e : segalMap (unname G.val) 0 ≫ s = SSet.const b := by
    have e' : segalMap (unname G.val) 0 = SSet.const (fun i => Fin.elim0 i) := by
      ext n x; funext i
      exact Fin.elim0 i
    rw [e']; exact SSet.const_comp _ _
  rw [e,upId,Category.id_comp,upConst,SSet.const_comp] at r
  exact ⟨_,r⟩

def pack (A : SSet.{u}) : Inverse.core A ⊗ Inverse.core A ⟶ power A 2 where
  app n := ↾fun x i => if i = 0 then x.1.val else x.2.val
  naturality := by
    intro n m a
    ext x; funext i
    fin_cases i <;> rfl

def combine [A.Quasicategory] (s : power A 2 ⟶ B) :
    raised A ⊗ raised A ⟶ raised B := by
  have : (Inverse.core A).KanComplex := coreKan
  have := productKan (A := Inverse.core A) (B := Inverse.core A)
  let v := toCore (pack A ≫ s) (fun a => good_map _ (kanGood _ a))
  exact { app := fun n => ↾fun x => ULift.up (v.app n (x.1.down,x.2.down))
          naturality := by
            intro n m a
            ext x
            apply ULift.ext
            let y : (Inverse.core A ⊗ Inverse.core A).obj n := (x.1.down,x.2.down)
            exact NatTrans.naturality_apply v a y }

lemma combineSegal (F : MonoidalDiagram.{u}) [(value F 1).Quasicategory]
    (s : power (value F 1) 2 ⟶ value F 2) :
    ends (up (projection F 2 0)) (up (projection F 2 1)) ≫ combine s =
      up (segalMap F 2 ≫ s) := by
  ext n x
  apply ULift.ext
  apply Subtype.ext
  have w : (pack (value F 1)).app n
      (((res (projection F 2 0)).app n x.down),((res (projection F 2 1)).app n x.down)) =
      (segalMap F 2).app n x.down.val := by
    funext i
    fin_cases i <;> rfl
  exact congrArg (s.app n) w

lemma segalDetect (G : Vertex SM.{u}) {V : SSet.{u+1}}
    {a b : V ⟶ raised (value (unname G.val) 2)}
    (h : ∀ i, Rel (a ≫ up (projection (unname G.val) 2 i))
      (b ≫ up (projection (unname G.val) 2 i))) : Rel a b := by
  have := arityQuasi G 1
  have := arityQuasi G 2
  have k : Segal G.val := GeoVolumeTwo.MotYonedaFree.onPart G
  obtain ⟨s,l,_⟩ := k 2
  have e := post (relEnds (h 0) (h 1)) (combine s)
  have z (c : V ⟶ raised (value (unname G.val) 2)) :
      Rel (ends (c ≫ up (projection (unname G.val) 2 0))
        (c ≫ up (projection (unname G.val) 2 1)) ≫ combine s) c := by
    change Rel (c ≫ ends (up (projection (unname G.val) 2 0)) (up (projection (unname G.val) 2 1)) ≫ combine s) c
    rw [combineSegal]
    exact preRel c (equivRel l)
  exact relChain (relBack (z a)) (relChain e (z b))

lemma product (G : Vertex SM.{u}) {V : SSet.{u+1}}
    {w : V ⟶ raised (value (unname G.val) 2)}
    {y : V ⟶ Objects G} {X : Vertex (Ob G.val)} {p : Objects G ⟶ Objects G}
    (m : Multiplication G X p)
    (h : Rel (w ≫ up (projection (unname G.val) 2 0)) (SSet.const (corePoint X)))
    (k : Rel (w ≫ up (projection (unname G.val) 2 1)) y) :
    Rel (w ≫ up (fold (unname G.val))) (y ≫ p) := by
  have := obQuasi G
  obtain ⟨t,q,l,r,d,rfl⟩ := m
  have eq : up t ≫ up (fold (unname G.val)) = raisedMap q := by
    have e : res t ≫ res (fold (unname G.val)) = q :=
      (cancel_mono (SmallCategories.core (Ob G.val)).ι).mp d.symm
    exact congrArg SSet.uliftFunctor.map e
  rw [← eq,← Category.assoc]
  apply post
  apply segalDetect G
  intro i
  fin_cases i
  · have u := preRel y (equivRel l)
    rw [upConst,comp_const] at u
    exact relChain h (relBack u)
  · exact relChain k (relBack (preRel y (equivRel r)))
end Core
end GeoVolumeTwo.MotInverseSmallExtensions
end
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotInverseSmallExtensions
open Mot MotKan MotMappingCore SSet Mot.MappingUniversal MotMappingCore.Pointwise
  MotMappingCore.Pointwise.Comparison Mot.Relations Mot.MappingCore
variable {A B C T J : SSet.{u}}
open Mot.Inverse
open CategoryTheory.Limits
variable {D : SSet.{u}}
open HomotopicalAlgebra
open MotMappingCopowers
open Mot.Monoidal GeoVolumeTwo.MotYonedaFree.Transport

namespace Core
open MotCategoriesQuasi

def splitBack (C : SSet.{u}) [C.Quasicategory] :
    Inverse.core C ⊗ Inverse.core C ⟶ Inverse.core (Mapping two C) := by
  have : (Inverse.core C).KanComplex := coreKan
  have := productKan (A := Inverse.core C) (B := Inverse.core C)
  let f : Bool → (Inverse.core C ⊗ Inverse.core C ⟶ C) :=
    fun i => (if i then snd _ _ else fst _ _) ≫ (SmallCategories.core C).ι
  exact toCore (curry (branches f)) (fun a => good_map _ (kanGood _ a))

lemma splitBackEval [C.Quasicategory] (i : Bool) :
    splitBack C ≫ res (evaluate C (point i)) =
      (if i then snd _ _ else fst _ _) := by
  apply (cancel_mono (SmallCategories.core C).ι).mp
  exact branchEval (fun i => (if i then snd _ _ else fst _ _) ≫ (SmallCategories.core C).ι) i

lemma splitBackLeft [C.Quasicategory] :
    ends (res (evaluate C (point false))) (res (evaluate C (point true))) ≫
      splitBack C = 𝟙 _ := by
  apply (cancel_mono (SmallCategories.core (Mapping two C)).ι).mp
  apply branchExt
  intro i
  change (ends _ _ ≫ splitBack C ≫ res (evaluate C (point i))) ≫ (SmallCategories.core C).ι = _
  rw [splitBackEval]
  cases i <;> rfl

def liftBinary (f : A ⊗ A ⟶ B) :
    SSet.uliftFunctor.{u+1,u}.obj A ⊗ SSet.uliftFunctor.{u+1,u}.obj A ⟶
    SSet.uliftFunctor.{u+1,u}.obj B where
  app n := ↾fun x => ULift.up (f.app n (x.1.down,x.2.down))
  naturality := by
    intro n m a
    ext x
    apply ULift.ext
    let y : (A ⊗ A).obj n := (x.1.down,x.2.down)
    exact NatTrans.naturality_apply f a y

abbrev splitUp (C : SSet.{u}) [C.Quasicategory] := liftBinary (splitBack C)

lemma pairWeak [C.Quasicategory] : Mot.WeakEquivalence
    (ends (up (evaluate C (point false))) (up (evaluate C (point true)))) := by
  have : (Mapping two C).Quasicategory := MotMappingCore.exponentials.2 _ _
  have := raisedKan (Mapping two C)
  have := raisedKan C
  have := productKan (A := raised C) (B := raised C)
  apply isoOfInverse _ (splitUp C)
  · have e := congrArg SSet.uliftFunctor.{u+1,u}.map (splitBackLeft (C := C))
    rw [CategoryTheory.Functor.map_id] at e
    have h : ends (up (evaluate C (point false))) (up (evaluate C (point true))) ≫ splitUp C = 𝟙 _ := e
    rw [h]; exact .refl _
  · have e (i : Bool) : splitUp C ≫ up (evaluate C (point i)) =
        (if i then snd _ _ else fst _ _) := by
      ext n x
      apply ULift.ext
      let y : (Inverse.core C ⊗ Inverse.core C).obj n := (x.1.down,x.2.down)
      have k := ConcreteCategory.congr_hom (NatTrans.congr_app (splitBackEval (C := C) i) n) y
      cases i <;> exact k
    have h : splitUp C ≫ ends (up (evaluate C (point false))) (up (evaluate C (point true))) =
        𝟙 _ := CartesianMonoidalCategory.hom_ext _ _ (e false) (e true)
    rw [h]; exact .refl _

open SSet.HomotopyCategory

abbrev dot (i : Bool) : Vertex walking.{u} := fun _ => ULift.up i
def arrow (i j : Bool) : Edge (dot.{u} i) (dot j) :=
  ⟨fun k => ULift.up (if k = 0 then i else j),by funext k; fin_cases k; rfl,
    by funext k; fin_cases k; rfl⟩

lemma roundTrip (i j : Bool) :
    homMk (arrow.{u} i j) ≫ homMk (arrow j i) = 𝟙 _ := by
  rw [← homMk_id]
  apply homMk_comp_homMk
  refine ⟨fun k => ULift.up (if k = 1 then j else i),?_,?_,?_⟩
  all_goals funext k; fin_cases k <;> rfl

lemma related (i j : Bool) : Same (dot.{u} i) (dot j) :=
  ⟨⟨homMk (arrow i j),homMk (arrow j i),roundTrip i j,roundTrip j i⟩⟩

def shrink : walking.{u} ⊗ walking.{u} ⟶ walking.{u} where
  app _ := ↾fun x i => if (x.2 i).down then x.1 i else ULift.up false
  naturality := by intros; rfl

lemma contraction : NaturallyEquivalent (SSet.const (dot.{u} false)) (𝟙 walking) := by
  have e (i : Bool) :
      (curry shrink.{u}).app _ (dot i) =
        Named (if i then 𝟙 walking else SSet.const (dot false)) := by
    have w : SSet.const (X := 𝟙_ SSet) (dot.{u} i) ≫ curry shrink =
        name (if i then 𝟙 walking else SSet.const (dot false)) := by
      apply uncurry_injective
      rw [uncurry_natural_left,uncurry_curry,name,uncurry_curry]
      cases i <;> rfl
    rw [SSet.const_comp] at w
    simpa [Named] using ConcreteCategory.congr_hom (NatTrans.congr_app w (op ⦋0⦌)) PUnit.unit
  have s : Same ((curry shrink.{u}).app _ (dot false)) ((curry shrink).app _ (dot true)) :=
    ⟨(mapHomotopyCategory (curry shrink)).mapIso (related false true).some⟩
  rw [e,e] at s
  exact s

lemma preAt (x : Vertex A) :
    (MonoidalClosed.pre (SSet.const (X := A) x)).app C = evaluate C x ≫ diagonal A C := by
  apply uncurry_injective
  conv_lhs => rw [← Category.id_comp ((MonoidalClosed.pre _).app C),uncurry_pre_app]
  rw [diagonal,uncurry_natural_left,uncurry_curry]
  rfl

def swapEval (A C : SSet.{u}) : A ⟶ Mapping (Mapping A C) C :=
  curry ((β_ _ _).hom ≫ uncurry (𝟙 (Mapping A C)))

lemma swapAt (x : Vertex A) : (swapEval A C).app _ x = Named (evaluate C x) := by
  have w : SSet.const (X := 𝟙_ SSet) x ≫ swapEval A C = name (evaluate C x) := by
    apply uncurry_injective
    rw [swapEval,uncurry_natural_left,uncurry_curry,name,uncurry_curry]
    rfl
  rw [SSet.const_comp] at w
  simpa [Named] using ConcreteCategory.congr_hom (NatTrans.congr_app w (op ⦋0⦌)) PUnit.unit

lemma sameAt {x y : Vertex A} (s : Same x y) :
    NaturallyEquivalent (evaluate C x) (evaluate C y) := by
  unfold NaturallyEquivalent
  rw [← swapAt,← swapAt]
  exact ⟨(mapHomotopyCategory (swapEval A C)).mapIso s.some⟩

lemma evalPre (f : A ⟶ B) (x : Vertex A) :
    (MonoidalClosed.pre f).app C ≫ evaluate C x = evaluate C (f.app _ x) := by
  rw [atPoint]
  conv_lhs => rw [← Category.id_comp ((MonoidalClosed.pre _).app C),uncurry_pre_app]
  unfold evaluate fixFirst
  rw [← Category.assoc,← SSet.const_comp]
  rfl

lemma evalPost (g : B ⟶ C) (x : Vertex A) :
    (ihom A).map g ≫ evaluate C x = evaluate B x ≫ g := by
  rw [atPoint]
  conv_lhs => rw [← Category.id_comp ((ihom _).map g),uncurry_natural_right]
  rfl

lemma pointContract : NaturallyEquivalent
    (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) := by
  have e : SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0) = 𝟙 _ := by
    ext
  rw [e]
  exact ⟨Iso.refl _⟩

lemma evaluationEquiv (x : Vertex A)
    (h : NaturallyEquivalent (SSet.const (X := A) x) (𝟙 _)) :
    CategoricalEquivalence (evaluate C x) := by
  have t := GeoVolumeTwo.MotYonedaFree.preEquiv h C
  rw [preAt,pre_id,NatTrans.id_app] at t
  refine ⟨diagonal A C,t,?_⟩
  have e : diagonal A C ≫ evaluate C x = 𝟙 _ := by
    rw [atPoint,diagonal,uncurry_curry]; rfl
  rw [e]
  exact ⟨Iso.refl _⟩
end Core
end GeoVolumeTwo.MotInverseSmallExtensions
end

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotInverseSmallExtensions.Family
open Mot MotKan MotMappingCore SSet Mot.MappingUniversal MotMappingCore.Pointwise
  MotMappingCore.Pointwise.Comparison Mot.Relations Mot.MappingCore
open Mot.Inverse MotMappingCopowers Mot.Monoidal GeoVolumeTwo.MotYonedaFree.Transport
open MotInverseCategoryDecoder
variable (D : Decoder.{u})

abbrev atArity (n : ℕ) := MappingCore.evaluate (J := nerve PointedArity.{u+1}) Categories.{u}
  (nerveEquiv.symm (⟨n⟩ : PointedArity.{u+1}))

lemma evalUnname (x : Vertex Ambient.{u}) (n : ℕ) :
    (unname x).app (op ⦋0⦌) (nerveEquiv.symm (⟨n⟩ : PointedArity.{u+1})) = (atArity n).app _ x := by
  unfold unname
  have h := uncurry_natural_left (SSet.const (X := 𝟙_ SSet) x) (𝟙 Ambient.{u})
  rw [Category.comp_id] at h
  erw [h]
  let j : Vertex (nerve PointedArity.{u+1}) := nerveEquiv.symm ⟨n⟩
  let e := (uncurry (𝟙 Ambient.{u})).app (op ⦋0⦌)
  change e (j, (SSet.const (X := 𝟙_ SSet) x).app _ PUnit.unit) =
    e ((SSet.const (X := Ambient) j).app _ x, x)
  simp

lemma arityEq (x : Vertex Ambient.{u}) (n : ℕ) :
    underlying ((atArity n).app _ x) = value (unname x) n :=
  congrArg underlying (evalUnname x n).symm

/-- Evaluate a family of strong monoidal functors at arity n, then evaluate
the resulting family of functors at the object x. -/
def evalFamily (A G : Vertex SM.{u}) (n : ℕ) (x : Vertex (value (unname A.val) n)) :
    mappingSpace A G ⟶ raised (value (unname G.val) n) :=
  mapOn (inc ≫ atArity n) A G ≫ D.d (arityEq A.val n) (arityEq G.val n) ≫
    Core.up (evaluate (value (unname G.val) n) x)

lemma up_eq {X Y A B : SSet.{u}} (f : Mapping X Y ⟶ Mapping A B) : D.U f = Core.up f := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro z
  apply ULift.ext
  apply Subtype.ext
  exact D.U_app f n z

variable {n : ℕ}

abbrev Operation (n : ℕ) := (⟨n⟩ : PointedArity.{u+1}) ⟶ (⟨1⟩ : PointedArity.{u+1})

def side (A : Vertex Ambient.{u}) (f : Operation.{u} n) :
    Edge ((atArity n).app _ A) ((atArity 1).app _ A) :=
  let e := (nerve.edgeMk f).map (unname A)
  ⟨e.edge, e.src_eq.trans (evalUnname A n), e.tgt_eq.trans (evalUnname A 1)⟩

abbrev operation (A : Vertex Ambient.{u}) (f : Operation.{u} n) :=
  functorOf (side A f) (arityEq A n) (arityEq A 1)

/-- Express the diagram square at an arity operation using the original diagram
vertices and the same endpoints as the decoders. -/
lemma aritySquare (A G : Vertex Ambient.{u}) (f : Operation.{u} n) :
    ∃ (d : mappingSpace A G ⟶ mappingSpace ((atArity n).app _ A) ((atArity 1).app _ G))
      (p q : mappingSpace A G ⟶ Mapping Δ[2] Categories),
      p ≫ edgeRestriction _ 2 = SSet.const (nameOf (side A f)) ∧
      p ≫ edgeRestriction _ 0 = forgetEndpoints _ _ ≫ act (atArity 1) ∧
      p ≫ edgeRestriction _ 1 = d ≫ forgetEndpoints _ _ ∧
      q ≫ edgeRestriction _ 2 = forgetEndpoints _ _ ≫ act (atArity n) ∧
      q ≫ edgeRestriction _ 0 = SSet.const (nameOf (side G f)) ∧
      q ≫ edgeRestriction _ 1 = d ≫ forgetEndpoints _ _ := by
  have h := MotInverseDiagramSquares.diagramSquare (unname A) (unname G) (nerve.edgeMk f)
  rw [namedUnname, namedUnname] at h
  obtain ⟨d,p,q,p₂,p₀,p₁,q₂,q₀,q₁⟩ := h
  have hex : ∃ t, p ≫ edgeRestriction Categories 1 =
        t ≫ forgetEndpoints ((unname A).app (op ⦋0⦌) (nerveEquiv.symm ⟨n⟩))
          ((unname G).app (op ⦋0⦌) (nerveEquiv.symm ⟨1⟩)) ∧
      q ≫ edgeRestriction Categories 1 = t ≫ forgetEndpoints _ _ := ⟨d,p₁,q₁⟩
  rw [evalUnname A n, evalUnname G 1] at hex
  obtain ⟨t,l,r⟩ := hex
  exact ⟨t,p,q,p₂,p₀,l,q₂,q₀,r⟩

lemma incFace (A G : Vertex SM.{u}) (n : ℕ) :
    mapOn inc A G ≫ forgetEndpoints _ _ ≫ act (atArity n) =
      mapOn (inc ≫ atArity n) A G ≫ forgetEndpoints _ _ := by
  rw [← Category.assoc, mapOn_forget, mapOn_forget, Category.assoc, act, act,
    ← Functor.map_comp]

lemma relEvalBefore {A B C : SSet.{u}} {T : SSet.{u+1}} (a : T ⟶ L A C) (b : T ⟶ L B C)
    (f : A ⟶ B) (x : Vertex A) (h : Rel a (b ≫ Core.up ((pre f).app C))) :
    Rel (a ≫ Core.up (evaluate C x)) (b ≫ Core.up (evaluate C (f.app _ x))) := by
  have e := post h (Core.up (evaluate C x))
  rw [Category.assoc, ← Core.upComp, Core.evalPre] at e
  exact e

lemma relEvalAfter {A B C : SSet.{u}} {T : SSet.{u+1}} (a : T ⟶ L A C) (b : T ⟶ L A B)
    (f : B ⟶ C) (x : Vertex A) (h : Rel a (b ≫ Core.up ((ihom A).map f))) :
    Rel (a ≫ Core.up (evaluate C x)) (b ≫ Core.up (evaluate B x) ≫ Core.up f) := by
  have e := post h (Core.up (evaluate C x))
  rw [Category.assoc, ← Core.upComp, Core.evalPost, Core.upComp] at e
  exact e

/-- Applying the two composition laws to the common diagonal computes the
same family by restriction in the source and composition in the target. -/
lemma operationRel (A G : Vertex SM.{u}) (f : Operation.{u} n)
    (x : Vertex (value (unname A.val) n)) :
    Rel (evalFamily D A G 1 ((operation A.val f).app _ x))
      (evalFamily D A G n x ≫ Core.up (operation G.val f)) := by
  obtain ⟨d,p,q,p₂,p₀,p₁,q₂,q₀,q₁⟩ := aritySquare A.val G.val f
  let j : mappingSpace A G ⟶ mappingSpace A.val G.val := mapOn inc A G
  have l := D.before (arityEq A.val n) (arityEq A.val 1) (arityEq G.val 1)
    (side A.val f) (mapOn (inc ≫ atArity 1) A G) (j ≫ d) (j ≫ p)
    (by rw [Category.assoc,p₂,comp_const])
    (by rw [Category.assoc,p₀]; exact incFace A G 1)
    (by rw [Category.assoc,p₁,Category.assoc])
  have r := D.after (arityEq G.val n) (arityEq G.val 1) (arityEq A.val n)
    (side G.val f) (mapOn (inc ≫ atArity n) A G) (j ≫ d) (j ≫ q)
    (by rw [Category.assoc,q₂]; exact incFace A G n)
    (by rw [Category.assoc,q₀,comp_const])
    (by rw [Category.assoc,q₁,Category.assoc])
  rw [up_eq] at l r
  let a := (j ≫ d) ≫ D.d (arityEq A.val n) (arityEq G.val 1)
  let b (k : ℕ) := mapOn (inc ≫ atArity k) A G ≫ D.d (arityEq A.val k) (arityEq G.val k)
  exact relChain (relBack (relEvalBefore a (b 1) (operation A.val f) x l))
    (relEvalAfter a (b n) (operation G.val f) x r)

lemma same (G : Vertex SM.{u}) {A : Vertex SM.{u}} {x y : Vertex (Ob A.val)} (s : Same x y) :
    Rel (evalFamily D A G 1 x) (evalFamily D A G 1 y) := by
  have := obQuasi G
  exact preRel (mapOn (inc ≫ atArity 1) A G) (preRel (D.d (arityEq A.val 1) (arityEq G.val 1))
    (Core.equivRel (Core.sameAt (C := Ob G.val) s)))

lemma atOperation (A G : Vertex SM.{u}) (f : Operation.{u} n)
    (x : Vertex (value (unname A.val) n)) {y : Vertex (Ob A.val)}
    (h : Same ((operation A.val f).app _ x) y) :
    Rel (evalFamily D A G 1 y) (evalFamily D A G n x ≫ Core.up (operation G.val f)) :=
  relChain (relBack (same D G (A := A) h)) (operationRel D A G f x)

lemma preservesUnit (G : Vertex SM.{u}) {A : Vertex SM.{u}} {e : Vertex (Ob A.val)}
    (he : UnitAt (unname A.val) e) :
    ∃ b, Rel (evalFamily D A G 1 e) (SSet.const b) := by
  obtain ⟨x,hx⟩ := he
  obtain ⟨b,hb⟩ := Core.zero G
  have t := preRel (evalFamily D A G 0 x) hb
  rw [comp_const] at t
  exact ⟨b,relChain (atOperation D A G (n := 0) (fun _ => none) x hx) t⟩

lemma preservesProduct (G : Vertex SM.{u}) {A : Vertex SM.{u}} {x y z : Vertex (Ob A.val)}
    (hz : ProductAt (unname A.val) x y z)
    {V : SSet.{u+1}} (j : V ⟶ mappingSpace A G)
    {X : Vertex (Ob G.val)} {p : Objects G ⟶ Objects G}
    (m : Multiplication G X p)
    (hx : Rel (j ≫ evalFamily D A G 1 x) (SSet.const (corePoint X))) :
    Rel (j ≫ evalFamily D A G 1 z) (j ≫ evalFamily D A G 1 y ≫ p) := by
  obtain ⟨w,h₀,h₁,h⟩ := hz
  have left := preRel j (atOperation D A G (inert 2 0) w h₀)
  have right := preRel j (atOperation D A G (inert 2 1) w h₁)
  have total := preRel j (atOperation D A G (n := 2) (fun _ => some 0) w h)
  exact relChain total (Core.product G (w := j ≫ evalFamily D A G 2 w)
    (y := j ≫ evalFamily D A G 1 y) m (relChain (relBack left) hx) (relBack right))

open MotInverseDiagramSquares

lemma imageFunctor {A B : Vertex Ambient.{u}} (a : Edge A B) (T : Vertex (Ob A)) :
    (functorOf (a.map (atArity 1)) (arityEq A 1) (arityEq B 1)).app _ T =
      (eqToHom (congrArg Ob a.tgt_eq)).app _
        (image a.edge ((eqToHom (congrArg Ob a.src_eq).symm).app _ T)) := by
  obtain ⟨e,s,t⟩ := a
  subst A B
  rfl

lemma natural (G : Vertex SM.{u}) {A B : Vertex SM.{u}} (a : Edge A B)
    (p : mappingSpace B G ⟶ mappingSpace A G) (hp : Precomp a.edge p)
    (T : Vertex (Ob A.val)) :
    Rel (p ≫ evalFamily D A G 1 T) (evalFamily D B G 1 (send a T)) := by
  obtain ⟨t,h₂,h₀,h₁⟩ := hp
  let P := inc ≫ atArity 1
  have w := D.before (arityEq A.val 1) (arityEq B.val 1) (arityEq G.val 1)
    (a.map P) (mapOn P B G) (p ≫ mapOn P A G) (t ≫ (ihom Δ[2]).map P)
    (by rw [mapFace P t 2, h₂, SSet.const_comp, mapNamedEdge P a]; rfl)
    (by rw [mapFace P t 0, h₀]; rfl)
    (by rw [mapFace P t 1, h₁]; rfl)
  rw [up_eq] at w
  have e : (functorOf (a.map P) (arityEq A.val 1) (arityEq B.val 1)).app _ T = send a T :=
    imageFunctor (a.map inc) T
  rw [← e]
  have k := relEvalBefore ((p ≫ mapOn P A G) ≫ D.d (arityEq A.val 1) (arityEq G.val 1))
    (mapOn P B G ≫ D.d (arityEq B.val 1) (arityEq G.val 1))
    (functorOf (a.map P) (arityEq A.val 1) (arityEq B.val 1)) T w
  exact k

lemma mapOnName {A G : Vertex SM.{u}} (F : Vertex (mappingSpace A G))
    (a : Edge (inc.app _ A) (inc.app _ G))
    (h : (forgetEndpoints _ _).app _ ((mapOn inc A G).app _ F) =
        Named (SSet.yonedaEquiv.symm a.edge)) :
    (forgetEndpoints _ _).app _ ((mapOn (inc ≫ atArity 1) A G).app _ F) =
      MotInverseCategoryDecoder.nameOf (a.map (atArity 1)) := by
  have k := ConcreteCategory.congr_hom (NatTrans.congr_app (incFace A G 1).symm (op ⦋0⦌)) F
  refine k.trans ?_
  change ((ihom Δ[1]).map (atArity 1)).app _
    ((forgetEndpoints _ _).app _ ((mapOn inc A G).app _ F)) = _
  rw [h]
  exact mapNamedEdge (atArity 1) a

lemma valueAt (G : Vertex SM.{u}) {A : Vertex SM.{u}} {T : Vertex (Ob A.val)}
    (F : Vertex (mappingSpace A G)) (h : InvertsAt T ((mapOn inc A G).app _ F)) :
    ∃ x, Inverse.Invertible (unname G.val) x ∧
      ∀ U : SSet.{u+1},
        Rel (SSet.const (X := U) ((evalFamily D A G 1 T).app _ F))
          (SSet.const (corePoint x)) := by
  obtain ⟨a,ha,hi⟩ := h
  obtain ⟨v,hv,hw⟩ := D.vertex (arityEq A.val 1) (arityEq G.val 1) (a.map (atArity 1))
    ((mapOn (inc ≫ atArity 1) A G).app _ F) (mapOnName F a ha)
  refine ⟨_,hi,?_⟩
  intro U
  have k := post (hw U) (Core.up (evaluate (Ob G.val) T))
  rw [SSet.const_comp, SSet.const_comp] at k
  have b : (Core.up (evaluate (Ob G.val) T)).app _ v =
      corePoint ((eqToHom (congrArg Ob a.tgt_eq)).app _
        (image a.edge ((eqToHom (congrArg Ob a.src_eq).symm).app _ T))) := by
    apply ULift.ext
    apply Subtype.ext
    change (evaluate (Ob G.val) T).app _ v.down.val = _
    rw [hv, namedEval]
    exact imageFunctor a T
  rw [b] at k
  exact k

variable [SM.{u}.Quasicategory] [Ambient.{u}.Quasicategory]

/-- The same equivalence computes evaluation at every generating object. -/
lemma freeComparison (G : Vertex SM.{u}) {K : SSet.{u}} (U : Generator K) :
    ∃ f : mappingSpace U.obj G ⟶ raised (Mapping K (Ob G.val)),
      Mot.WeakEquivalence f ∧ ∀ k : Vertex K,
        Rel (evalFamily D U.obj G 1 (U.atObj k)) (f ≫ Core.up (evaluate (Ob G.val) k)) := by
  obtain ⟨a,p,h,⟨s,_,w⟩,v,hp,h₂,h₀,h₁⟩ := generatorComparison U G
  let e : Edge (Categories.δ 1 a) (oneAt U.obj) := ⟨a,rfl,v⟩
  have s' : underlying (Categories.δ 1 a) = K := s
  have he : functorOf e s' (arityEq U.obj.val 1) = singleton K ≫ U.s := w
  let P := mapOn (inc ≫ Monoidal.ev) U.obj G
  have R := D.before s' (arityEq U.obj.val 1) (arityEq G.val 1) e P p h h₂ h₀ h₁
  rw [up_eq,he] at R
  have := mappingKan U.obj G
  have : Categories.{u}.Quasicategory := MotCategoriesQuasi.quasi
  have := mappingKan (Categories.δ 1 a) (oneAt G)
  have := obQuasi G
  have : (Mapping K (Ob G.val)).Quasicategory := MotMappingCore.exponentials.2 _ _
  have := raisedKan (Mapping K (Ob G.val))
  refine ⟨p ≫ D.d s' (arityEq G.val 1),weakComp hp (D.weak s' (arityEq G.val 1)),?_⟩
  intro k
  have r := relEvalBefore (p ≫ D.d s' (arityEq G.val 1))
    (P ≫ D.d (arityEq U.obj.val 1) (arityEq G.val 1)) (singleton K ≫ U.s) k R
  exact relBack r

lemma single (G : Vertex SM.{u}) (U : Generator (Δ[0] : SSet.{u})) :
    Mot.WeakEquivalence (evalFamily D U.obj G 1 (U.atObj (stdSimplex.obj₀Equiv.symm 0))) := by
  obtain ⟨f,w,r⟩ := freeComparison D G U
  have := mappingKan U.obj G
  have := obQuasi G
  have := objectKan G
  have : (Mapping Δ[0] (Ob G.val)).Quasicategory := MotMappingCore.exponentials.2 _ _
  have := raisedKan (Mapping Δ[0] (Ob G.val))
  have k := Core.evaluationEquiv (C := Ob G.val) _ Core.pointContract
  exact relWeak (r (stdSimplex.obj₀Equiv.symm 0)) (weakComp w (Core.upWeak k))

lemma discrete (G : Vertex SM.{u}) (U : Generator two.{u}) :
    Mot.WeakEquivalence (ends (evalFamily D U.obj G 1 (U.atObj (point false)))
      (evalFamily D U.obj G 1 (U.atObj (point true)))) := by
  obtain ⟨f,w,r⟩ := freeComparison D G U
  have := mappingKan U.obj G
  have := obQuasi G
  have := objectKan G
  have := productKan (A := Objects G) (B := Objects G)
  have : (Mapping two (Ob G.val)).Quasicategory := MotMappingCore.exponentials.2 _ _
  have := raisedKan (Mapping two (Ob G.val))
  have k := weakComp w (Core.pairWeak (C := Ob G.val))
  exact relWeak (relEnds (r (point false)) (r (point true))) k

lemma walk (G : Vertex SM.{u}) (J : Generator walking.{u}) :
    Mot.WeakEquivalence (evalFamily D J.obj G 1 (J.atObj (fun _ => ULift.up false))) ∧
    Rel (evalFamily D J.obj G 1 (J.atObj (fun _ => ULift.up true)))
      (evalFamily D J.obj G 1 (J.atObj (fun _ => ULift.up false))) := by
  obtain ⟨f,w,r⟩ := freeComparison D G J
  have := mappingKan J.obj G
  have := obQuasi G
  have := objectKan G
  have : (Mapping walking (Ob G.val)).Quasicategory := MotMappingCore.exponentials.2 _ _
  have := raisedKan (Mapping walking (Ob G.val))
  have k := Core.evaluationEquiv (C := Ob G.val) _ Core.contraction
  refine ⟨relWeak (r (Core.dot false)) (weakComp w (Core.upWeak k)),?_⟩
  have h := Core.equivRel (Core.sameAt (C := Ob G.val) (Core.related true false))
  exact relChain (r (Core.dot true)) (relChain (preRel f h) (relBack (r (Core.dot false))))

/-- Evaluation on the core at arity one, with coherent comparison maps
for precomposition, the monoidal operations and the free generators. -/
def evaluation (G : Vertex SM.{u}) : Evaluation G where
  atObj {A} := evalFamily D A G 1
  natural := natural D G
  same := same D G
  valueAt := valueAt D G
  preservesUnit := preservesUnit D G
  preservesProduct := preservesProduct D G
  single := single D G
  discrete := discrete D G
  walk := walk D G

end GeoVolumeTwo.MotInverseSmallExtensions.Family

namespace GeoVolumeTwo.MotInverseSmallExtensions
open Mot

/-- Conditional on the family comparison in the category of small categories,
every restriction along the constructed arrow has contractible fibers at
functors that send the specified object to an invertible object. -/
theorem smallExtensions_conditional
    (decoder : MotInverseCategoryDecoder.Expected.existsDecoder.{u}) :
    Inverse.Expected.smallExtensions.{u} := by
  intro ambient full choices A B T i construction
  obtain ⟨D⟩ := decoder
  exact smallExtensionsOfFreeFiber (freeFiberOfEvaluation choices (Family.evaluation D))
    T i construction

end GeoVolumeTwo.MotInverseSmallExtensions

universe v8_closure_9fed1d6d0cd1dfd9_u0
theorem _root_.«GeoVolumeTwo».«MotInverseSmallExtensions».«smallExtensions» : _root_.«GeoVolumeTwo».«Mot».«Inverse».«Expected».«smallExtensions».{v8_closure_9fed1d6d0cd1dfd9_u0} :=
  @_root_.«GeoVolumeTwo».«MotInverseSmallExtensions».«smallExtensions_conditional».{v8_closure_9fed1d6d0cd1dfd9_u0} (@_root_.«GeoVolumeTwo».«MotInverseCategoryDecoder».«existsDecoder».{v8_closure_9fed1d6d0cd1dfd9_u0})
