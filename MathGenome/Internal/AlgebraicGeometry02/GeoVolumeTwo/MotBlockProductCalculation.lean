import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotBlockProductCalculation
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotBlockCutFan
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotBlockFiniteDistribution
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotBlockProductCriterion
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotBlockProductDistribution

/-!
# Products after regrouping

The pointwise extension first gives colimits over the category of
partial quotients from the input atoms. Splitting the cuts on the
supports of the blocks gives diagrams on independent state categories.
Their comparison with the joint diagram commutes with the actual
projection legs. This lets us apply the cut and finite distribution
statements to the same cocones.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
noncomputable section
universe u

namespace GeoVolumeTwo.Mot.Based.Blocks.Calculation

namespace Atoms
open scoped SSet.modelCategoryQuillen
open GeoVolumeTwo.MotYonedaFree GeoVolumeTwo.MotMappingCore GeoVolumeTwo.MotMappingExistence
open GeoVolumeTwo.MotMappingPointwise GeoVolumeTwo.Mot.ReductionCompletion
open Regroup SSet MappingUniversal Pointwise Pointwise.Comparison Transport Family Interchange Restriction
variable {n : ℕ} (A X : Listing (⟨n⟩ : PointedArity.{u+2}))

/-- An atom quotient to X with a lift from the test object A. -/
structure Factor where
  part : Into X
  start : A ⟶ atoms _

instance : Category.{0} (Factor A X) where
  Hom P Q := {f : P.part ⟶ Q.part // P.start ≫ (source X).map f = Q.start}
  id P := ⟨𝟙 _,by erw [CategoryTheory.Functor.map_id,Category.comp_id]⟩
  comp f g := ⟨f.val ≫ g.val,by erw [Functor.map_comp,← Category.assoc,f.property,g.property]⟩
  id_comp f := Subtype.ext (Category.id_comp _)
  comp_id f := Subtype.ext (Category.comp_id _)
  assoc f g h := Subtype.ext (Category.assoc ..)

def middle : Factor A X ⥤ Into X where
  obj P := P.part
  map f := f.val

def liftLeg : (Functor.const _).obj A ⟶ middle A X ⋙ source X where
  app P := P.start
  naturality _ _ f := (Category.id_comp _).trans f.property.symm

def composite (P : Factor A X) : A ⟶ X := P.start ≫ (Regroup.legs X).app P.part

lemma composite_eq {P Q : Factor A X} (f : P ⟶ Q) : composite A X P = composite A X Q := by
  unfold composite
  erw [← f.property,Category.assoc,(Regroup.legs X).naturality]
  erw [Functor.const_obj_map,Category.comp_id]

/-- The discrete category of possible composites, with the same universes as Listing. -/
structure Output : Type (u+1) where
  arrow : A ⟶ X

instance : Category.{0} (Output A X) where
  Hom U V := PLift (U = V)
  id _ := ⟨rfl⟩
  comp f g := ⟨f.down.trans g.down⟩

instance (x y : Output A X) : Subsingleton (x ⟶ y) :=
  inferInstanceAs (Subsingleton (PLift (x = y)))

def collapse : Factor A X ⥤ Output A X where
  obj P := ⟨composite A X P⟩
  map f := ⟨congrArg Output.mk (composite_eq A X f)⟩

section Retract
variable (i : A ⟶ atoms _) (q : atoms _ ⟶ A) (iq : i ≫ q = 𝟙 A)

def center : Output A X ⥤ Factor A X where
  obj v := ⟨⟨(q ≫ v.arrow).run Set.univ⟩,i⟩
  map f := eqToHom (congrArg (fun v : Output A X => (⟨⟨(q ≫ v.arrow).run Set.univ⟩,i⟩ : Factor A X)) f.down)
  map_id _ := rfl
  map_comp _ _ := (eqToHom_trans _ _).symm

include iq in
lemma section_eq : center A X i q ⋙ collapse A X = 𝟭 _ := by
  have obj (v : Output A X) : (center A X i q ⋙ collapse A X).obj v = v := by
    change Output.mk (i ≫ quotient X ((q ≫ v.arrow).run Set.univ)) = v
    erw [quotient_unique,← Category.assoc,iq,Category.id_comp]
  apply CategoryTheory.Functor.ext obj

lemma step_eq {P Q : Factor A X} (g : P ⟶ Q) :
    q ≫ Q.start = (q ≫ P.start) ≫ (source X).map g.val := by
  erw [Category.assoc,g.property]
  rfl

include iq in
def contract : collapse A X ⋙ center A X i q ⟶ 𝟭 _ where
  app P := by
    let h := q ≫ P.start
    have e : cut (⟨n⟩ : PointedArity.{u+2}) (h.run Set.univ) = h := quotient_unique _ _
    refine ⟨⟨h.run Set.univ,(triangle X _ _ _).mp ?_⟩,?_⟩
    · change cut (⟨n⟩ : PointedArity.{u+2}) (h.run Set.univ) ≫ quotient X P.part.bits =
        quotient X ((q ≫ composite A X P).run Set.univ)
      rw [e,quotient_unique]
      exact Category.assoc _ _ _
    · change i ≫ cut (⟨n⟩ : PointedArity.{u+2}) (h.run Set.univ) = P.start
      rw [e]
      dsimp [h]
      rw [← Category.assoc,iq,Category.id_comp]
  naturality {P Q} g := by
    apply Subtype.ext
    apply SliceMap.ext
    have w : ((center A X i q).map ((collapse A X).map g)).val.keep = Set.univ := by
      suffices ∀ {v w : Output A X} (e : v ⟶ w),
          ((center A X i q).map e).val.keep = Set.univ from this _
      intro v w e
      obtain rfl := e.down
      rfl
    change ((center A X i q).map ((collapse A X).map g)).val.keep ∩ (q ≫ Q.start).run Set.univ =
      (q ≫ P.start).run Set.univ ∩ g.val.keep
    rw [w,Set.univ_inter,step_eq A X q g]
    change (cut (⟨n⟩ : PointedArity.{u+2}) g.val.keep).run ((q ≫ P.start).run Set.univ) = _
    rw [cut_run,Set.inter_comm]

end Retract

/-- The section factors each arrow through the chosen retraction of A.
The natural transformation from the resulting factorization to the given
one induces a homotopy on nerves. -/
theorem collapse_weak (h : elementary n (nerveEquiv.symm A)) :
    WeakEquivalence (nerveMap (collapse A X)) := by
  obtain ⟨i,q,iq⟩ := elementary_retract A h
  let r := collapse A X
  let s := center A X i q
  have e : nerveMap s ≫ nerveMap r = 𝟙 _ := by
    change nerveMap (s ⋙ r) = _
    rw [show s ⋙ r = 𝟭 _ from section_eq A X i q iq]
    rfl
  apply (testsWeak _).mp
  intro K _
  refine Function.bijective_iff_has_inverse.mpr ⟨pull (nerveMap s) K,?_,?_⟩
  · intro z
    induction z using Quot.inductionOn with
    | _ f => exact congrArg (Quot.mk _) (show nerveMap s ≫ nerveMap r ≫ f = f by
        rw [← Category.assoc,e,Category.id_comp])
  · intro z
    induction z using Quot.inductionOn with
    | _ f =>
      apply Quot.sound
      exact ⟨prism (contract A X i q iq) ≫ f,by rw [← Category.assoc,prism_start]; rfl,
        by rw [← Category.assoc,prism_end]; rfl⟩

/-- The path model of arrows from A to the atom diagram receives the nerve of
Factor. We record every path as a factorization, keeping its two arrow coordinates. -/
abbrev diag := nerveMap (source X)
abbrev tests := Evaluated (nerveEquiv.symm A) (diag X)
abbrev points : tests A X ⟶ nerve (Into X) := MappingUniversal.base _ _
abbrev lines : tests A X ⟶ Mapping Δ[1] (K n) := MappingUniversal.leg _ _

def decode : nerve (Factor A X) ⟶ tests A X :=
  MappingUniversal.pack (nerveMap (middle A X)) (arrowFamily (liftLeg A X))
    (by erw [src,family_source]) (family_target _)

def components : Cells (SSet.const (nerveEquiv.symm A)) (points A X ≫ diag X) :=
  cells (lines A X) ((endsOf (𝟙 (tests A X))).1.trans (comp_const _ _))
    (endsOf (𝟙 (tests A X))).2

section Record
variable {V : SSet.{u+1}} (ptr : V ⟶ nerve (Into X))
    (α : Cells (SSet.const (nerveEquiv.symm A)) (ptr ≫ diag X))

abbrev chain {l : SimplexCategoryᵒᵖ} (x : V.obj l) :
    ComposableArrows (Into X) l.unop.len := ptr.app l x

def liftChain {l : SimplexCategoryᵒᵖ} (x : V.obj l) :
    ComposableArrows (Factor A X) l.unop.len where
  obj i := ⟨(chain X ptr x).obj i,(α.chain x).app i⟩
  map {i j} f := ⟨(chain X ptr x).map f,by
    have h := (α.chain x).naturality f
    exact h.symm.trans (Category.id_comp _)⟩
  map_id i := Subtype.ext ((chain X ptr x).map_id i)
  map_comp f g := Subtype.ext ((chain X ptr x).map_comp f g)

lemma factor_ext {P Q : Factor A X} (m : P.part = Q.part)
    (s : ComposableArrows.mk₁ P.start = ComposableArrows.mk₁ Q.start) : P = Q := by
  cases P; cases Q
  dsimp at m s
  subst_vars
  cases mk_inj s
  rfl

lemma map_ext {P Q R S : Factor A X} (p : P = R) (q : Q = S)
    {f : P ⟶ Q} {g : R ⟶ S} (h : HEq f.val g.val) : HEq f g := by
  subst R S
  exact heq_of_eq (Subtype.ext (eq_of_heq h))

def record : V ⟶ nerve (Factor A X) where
  app _ := ↾(liftChain A X ptr α)
  naturality := by
    intro l k f
    apply ConcreteCategory.hom_ext
    intro x
    let z := V.map f x
    have m : (chain X ptr z) = ((nerve _).map f (chain X ptr x)) :=
      NatTrans.naturality_apply ptr f x
    let w : ComposableArrows (Factor A X) k.unop.len :=
      (nerve _).map f (liftChain A X ptr α x)
    have h (i) : (liftChain A X ptr α z).obj i = w.obj i := by
      apply factor_ext
      · exact Functor.congr_obj m i
      · exact ((α.chain_raw z i).trans
          (by rw [show vAt z i = _ from vAt_map f x i]; exact (α.chain_raw x _).symm))
    refine Functor.hext h ?_
    intro i j g
    apply map_ext _ _ (h i) (h j)
    exact (show ∀ (p q : ComposableArrows (Into X) k.unop.len),
        p = q → HEq (p.map g) (q.map g) from by rintro _ _ rfl; rfl) _ _ m

lemma record_line (x : Vertex V) :
    ComposableArrows.mk₁ (node (record A X ptr α) x).start =
      ComposableArrows.mk₁ (α.app x) := by
  refine (α.chain_raw x 0).trans ?_
  rw [vAt_zero]

end Record

abbrev encode := record A X (points A X) (components A X)

lemma path_by_lines {C : Type u} [Category.{0} C] {T U : SSet.{u}} {p q : T ⟶ nerve C}
    {f g : U ⟶ paths p q}
    (h : f ≫ MappingUniversal.base p q = g ≫ MappingUniversal.base p q)
    (k : ∀ x, line (f ≫ MappingUniversal.leg p q) x = line (g ≫ MappingUniversal.leg p q) x) : f = g := by
  apply over_ext h
  obtain ⟨s,t⟩ := endsOf f
  rw [h] at s t
  exact path_ext s t (endsOf g).1 (endsOf g).2 k

lemma record_path {V : SSet.{u+1}} (ptr : V ⟶ nerve (Into X))
    (e : V ⟶ Mapping Δ[1] (K n))
    (s : e ≫ evalAt _ 1 0 = SSet.const (nerveEquiv.symm A))
    (t : e ≫ evalAt _ 1 1 = ptr ≫ diag X) (x : Vertex V) :
    line (record A X ptr (cells e s t) ≫ arrowFamily (liftLeg A X)) x = line e x := by
  rw [line_pre,family_line]
  exact (record_line A X ptr (cells e s t) x).trans (cells_line e s t x)

lemma encode_decode : encode A X ≫ decode A X = 𝟙 _ := by
  refine path_by_lines ?_ ?_
  · rfl
  intro x
  change line (encode A X ≫ arrowFamily (liftLeg A X)) x = line (lines A X) x
  exact record_path A X (points A X) (lines A X)
    ((endsOf (𝟙 (tests A X))).1.trans (comp_const _ _)) (endsOf (𝟙 (tests A X))).2 x

abbrev homSpace := mappingSpace (C := K n) (nerveEquiv.symm A) (nerveEquiv.symm X)

def arrowsOut : (Functor.const (Output A X)).obj A ⟶ (Functor.const _).obj X where
  app v := v.arrow
  naturality v w f := by
    obtain rfl := f.down
    exact (Category.id_comp _).trans (Category.comp_id _).symm

def fromOutput : nerve (Output A X) ⟶ homSpace A X :=
  MappingUniversal.pack (toUnit _) (arrowFamily (arrowsOut A X))
    (by erw [src,family_source]) (by erw [tgt,family_target])

abbrev outPath : homSpace A X ⟶ Mapping Δ[1] (K n) := forgetEndpoints _ _

section Outputs
variable {V : SSet.{u+1}}
    (α : Cells (T := V) (C := Listing (⟨n⟩ : PointedArity.{u+2}))
      (SSet.const (nerveEquiv.symm A)) (SSet.const (nerveEquiv.symm X)))

def output (x : Vertex V) : Output A X := ⟨α.app x⟩

lemma same_output {x y : Vertex V} (e : Edge x y) :
    output A X α x = output A X α y := by
  have h := α.nat e
  have aux (B : Listing (⟨n⟩ : PointedArity.{u+2})) :
      edgeHom (SSet.const (nerveEquiv.symm B)) e = 𝟙 _ := by
    apply mk_inj
    rw [edge_raw]
    refine ComposableArrows.ext₁ rfl rfl ?_
    erw [eqToHom_refl,Category.id_comp,Category.comp_id]
    rfl
  erw [aux,aux,Category.id_comp,Category.comp_id] at h
  exact congrArg Output.mk h.symm

def toOutput : V ⟶ nerve (Output A X) where
  app l := ↾fun x => {
    obj := fun i => output A X α (vAt x i)
    map := fun f => ⟨same_output A X α (eAt x f)⟩ }
  naturality := by
    intro l k f
    apply ConcreteCategory.hom_ext; intro x
    exact CategoryTheory.Functor.ext (fun i => congrArg (output A X α) (vAt_map f x i))
      (by intros; exact Subsingleton.elim _ _)

lemma toOutput_node (x : Vertex V) :
    node (toOutput A X α) x = output A X α x := congrArg (output A X α) (vAt_zero x 0)

lemma outArrow (e : V ⟶ Mapping Δ[1] (K n))
    (s : e ≫ evalAt _ 1 0 = SSet.const (nerveEquiv.symm A))
    (t : e ≫ evalAt _ 1 1 = SSet.const (nerveEquiv.symm X)) :
    ∃ a : V ⟶ nerve (Output A X), ∀ x, ComposableArrows.mk₁ (node a x).arrow = line e x := by
  refine ⟨toOutput A X (cells e s t),fun x => ?_⟩
  rw [toOutput_node]
  exact cells_line e s t x
end Outputs

lemma output_ext {T : SSet.{u+1}} {p q : T ⟶ homSpace A X}
    (e : ∀ x, line (p ≫ outPath A X) x = line (q ≫ outPath A X) x) :
    p = q := by
  refine path_by_lines ?_ e
  exact Subsingleton.elim _ _

theorem fromOutput_iso : IsIso (fromOutput A X) := by
  obtain ⟨a,ha⟩ := outArrow A X (outPath A X)
    (MappingUniversal.mem (𝟙 (homSpace A X))).1 (MappingUniversal.mem (𝟙 (homSpace A X))).2
  refine ⟨a,?_,?_⟩
  · have h (x : Vertex (nerve (Output A X))) :
        node (fromOutput A X ≫ a) x = node (𝟙 _) x := by
      have w := ha ((fromOutput A X).app _ x)
      erw [← line_pre] at w
      exact congrArg Output.mk (mk_inj (w.trans (family_line (arrowsOut A X) x)))
    apply nerve_ext h
    intro x y e
    exact (conj_eqToHom_iff_heq _ _ (h x) (h y)).mp (Subsingleton.elim _ _)
  · apply output_ext A X
    intro x
    change line (a ≫ arrowFamily (arrowsOut A X)) x = line (outPath A X) x
    rw [line_pre,family_line]
    exact ha x

def outputIso : nerve (Output A X) ≅ homSpace A X :=
  letI := fromOutput_iso A X
  asIso (fromOutput A X)

/- Composition in a nerve is forced by the two outer edges. -/
section
variable {D : Type u} [Category.{0} D] {T : SSet.{u}}

def twoSimplex (H : T ⟶ Mapping Δ[2] (nerve D)) (x : Vertex T) : ComposableArrows D 2 :=
  (uncurry H).app (op ⦋2⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌),
    T.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op x)

lemma face (H : T ⟶ Mapping Δ[2] (nerve D)) (x : Vertex T) (i : Fin 3) :
    (nerve D).δ i (twoSimplex H x) = line (H ≫ edgeRestriction _ i) x := by
  unfold line twoSimplex edgeRestriction
  rw [uncurry_pre_app]
  erw [SimplicialObject.δ,← NatTrans.naturality_apply (uncurry H)]
  change (uncurry H).app _ (_,T.map (SimplexCategory.δ i).op
    (T.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op x)) = _
  rw [← Functor.map_comp_apply]
  rw [Subsingleton.elim ((SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op ≫ (SimplexCategory.δ i).op)
    (SimplexCategory.σ 0).op]
  rfl

lemma composite_line {P Q R : D} (f : P ⟶ Q) (g : Q ⟶ R)
    (H : T ⟶ Mapping Δ[2] (nerve D)) (x : Vertex T)
    (hf : line (H ≫ edgeRestriction _ 2) x = ComposableArrows.mk₁ f)
    (hg : line (H ≫ edgeRestriction _ 0) x = ComposableArrows.mk₁ g) :
    line (H ≫ edgeRestriction _ 1) x = ComposableArrows.mk₁ (f ≫ g) := by
  rw [← face] at hf hg ⊢
  have h : twoSimplex H x = ComposableArrows.mk₂ f g := by
    apply ComposableArrows.ext₂_of_arrow
    · apply ComposableArrows.arrowEquiv.symm.injective
      rw [nerve.δ₂_two] at hf
      exact hf
    · apply ComposableArrows.arrowEquiv.symm.injective
      rw [nerve.δ₂_zero] at hg
      exact hg
  rw [h,nerve.δ₁_mk₂_eq]
end

lemma iso_tests {U V : SSet.{u}} (f : U ⟶ V) [IsIso f] : Tests f := by
  apply testsTrivial
  intro P Q i _
  infer_instance

/-- Pullback along a split epimorphism is injective on homotopy classes.
Bijectivity for the composite then makes both pullbacks bijective. -/
lemma testsRetract {U V W : SSet.{u}} (f : U ⟶ V) (s : V ⟶ U) (g : V ⟶ W)
    (h : s ≫ f = 𝟙 _) (e : Tests (f ≫ g)) : Tests g := by
  intro K _
  have j := e K
  rw [pullComp] at j
  have aux : Function.Injective (pull f K) := by
    refine Function.LeftInverse.injective (g := pull s K) ?_
    intro x
    change (pull s K ∘ pull f K) x = x
    rw [← pullComp,h]
    induction x using Quot.inductionOn with
    | _ m => exact congrArg (Quot.mk _) (Category.id_comp _)
  exact (Function.Bijective.of_comp_iff' ⟨aux,j.2.of_comp⟩ _).mp j

/-- The comparison triangle determines the composite on each vertex.
Thus precomposing with the split epimorphism `decode` gives the map on
nerves induced by `collapse`, followed by the mapping space isomorphism. -/
lemma componentWeak (ha : elementary n (nerveEquiv.symm A))
    (g : tests A X ⟶ homSpace A X)
    (H : tests A X ⟶ Mapping Δ[2] (K n))
    (s : H ≫ edgeRestriction _ 2 = lines A X)
    (t : H ≫ edgeRestriction _ 0 = points A X ≫ arrowFamily (Regroup.legs X))
    (d : H ≫ edgeRestriction _ 1 = g ≫ outPath A X) :
    WeakEquivalence g := by
  apply (testsWeak _).mp
  refine testsRetract (decode A X) (encode A X) g (encode_decode A X) ?_
  have e : decode A X ≫ g = nerveMap (collapse A X) ≫ fromOutput A X := by
    apply output_ext A X
    intro x
    let P := nerveEquiv x
    let z := (decode A X).app (op ⦋0⦌) x
    have h₁ : line (H ≫ edgeRestriction _ 2) z = ComposableArrows.mk₁ P.start := by
      erw [s]
      exact (line_pre (decode A X) (lines A X) x).symm.trans (family_line (liftLeg A X) x)
    have h₂ : line (H ≫ edgeRestriction _ 0) z =
        ComposableArrows.mk₁ ((Regroup.legs X).app P.part) := by
      erw [t,line_pre,family_line]; rfl
    erw [Category.assoc,line_pre]
    erw [← d]
    refine (composite_line P.start ((Regroup.legs X).app P.part) H z h₁ h₂).trans ?_
    change _ = line (nerveMap (collapse A X) ≫ arrowFamily (arrowsOut A X)) x
    rw [line_pre,family_line]
    rfl
  rw [e]
  exact ((testsWeak _).mpr (collapse_weak A X ha)).comp (iso_tests (outputIso A X).hom)

/-- Compute the pointwise extension at a listing by its atom quotients,
retaining the cocone legs induced by the quotient maps. -/
theorem colimits {C : SSet.{u+1}} [C.Quasicategory]
    (p : K n ⟶ C) (hp : PointwiseExtension (Basic n).ι p)
    (X : Listing (⟨n⟩ : PointedArity.{u+2})) : AtomColimit X p := by
  have : (K.{u} n).Quasicategory :=
    inferInstanceAs (nerve (Listing (⟨n⟩ : PointedArity.{u+2}))).Quasicategory
  let j := (Basic n).ι
  obtain ⟨c,hx,hl⟩ := realizeCocone (diag X) (nerveEquiv.symm X) (arrowFamily (Regroup.legs X))
    (family_source _) (family_const _ _)
  obtain ⟨D⟩ := comparison j (diag X) c
  have step (b : Vertex (Basic n : SSet)) : WeakEquivalence (D.component b) := by
    obtain ⟨H,s,t,d⟩ := D.componentTriangles b
    erw [hl] at t
    suffices ∀ g : Evaluated (j.app _ b) (diag X) ⟶ mappingSpace (j.app _ b) c.val.1,
        H ≫ edgeRestriction _ 1 = g ≫ forgetEndpoints _ _ → WeakEquivalence g from this _ d
    rw [hx]
    intro g e
    obtain ⟨B,hB⟩ := nerveEquiv.symm.surjective b.val
    obtain ⟨z,hz⟩ := b
    change nerveEquiv.symm B = z at hB
    subst z
    have he := hz (𝟙 _)
    erw [CategoryTheory.Functor.map_id,ConcreteCategory.id_apply] at he
    exact componentWeak B X he g H s t e
  have w := objectDescentOfStep Transformations.relativeStep j (diag X) c D step (j ≫ p)
  obtain ⟨d,hd,k⟩ := imageOfTests j (diag X) p hp c D w (assembly j p hp (diag X))
  refine ⟨d,hd.1.trans (congrArg (p.app _) hx),?_,k⟩
  exact (legsImage hd).trans (congrArg (· ≫ act p) hl)

end Atoms

open Regroup

section States
variable {n : PointedArity.{u+1}} (X : Listing n)

/-- The product keeps the active and inactive states of each output, including
the two distinct states of a block with no inputs. -/
abbrev States := ∀ b : Fin X.count, State X (some b)
abbrev part (b : Fin X.count) : States X ⥤ State X (some b) :=
  Pi.eval (fun b => State X (some b)) b

def used : Set (Fin n.size) := ⋃ b, support X b

lemma inUsed (b : Fin X.count) : support X b ⊆ used X := Set.subset_iUnion _ b

lemma supports_disjoint : Pairwise fun b c => Disjoint (support X b) (support X c) := by
  intro b c h
  apply Set.disjoint_left.mpr
  intro i hi hj
  exact h (Option.some.inj ((show X.route i = some b from hi).symm.trans hj))

def reduceAll : Into X ⥤ States X where
  obj P b := (reduceBlock X b).obj ((onBlock X b).obj P)
  map f b := (reduceBlock X b).map ((onBlock X b).map f)
  map_id P := by
    funext b
    exact (onBlock X b ⋙ reduceBlock X b).map_id P
  map_comp f g := by
    funext b
    exact (onBlock X b ⋙ reduceBlock X b).map_comp f g

def allKeep {P Q : States X} (f : P ⟶ Q) : Set (Fin n.size) :=
  {i | ∀ b, X.route i = some b → i ∈ (f b).keep}

lemma allKeep_part {P Q : States X} (f : P ⟶ Q) {b : Fin X.count} {i : Fin n.size}
    (h : X.route i = some b) : i ∈ allKeep X f ↔ i ∈ (f b).keep := by
  refine ⟨fun hi => hi b h,fun hi c hc => ?_⟩
  cases Option.some.inj (h.symm.trans hc)
  exact hi

/-- Extend cuts by identities on unused inputs. -/
def inflateAll : States X ⥤ Into X where
  obj P := ⟨{b | (P b).active}⟩
  map {P Q} f := ⟨allKeep X f,by
    ext b
    change (P b).active ↔ (Q b).active ∧ support X b ⊆ allKeep X f
    rw [(f b).rule]
    exact ⟨fun h => ⟨h.1,fun i e => (allKeep_part X f e).mpr (h.2 i e)⟩,
      fun h => ⟨h.1,fun i e => (allKeep_part X f e).mp (h.2 e)⟩⟩⟩
  map_id P := by
    apply SliceMap.ext
    ext i
    exact ⟨fun _ => trivial, fun _ _ _ => trivial⟩
  map_comp f g := by
    apply SliceMap.ext
    ext i
    exact ⟨fun h => ⟨fun b e => (h b e).1,fun b e => (h b e).2⟩,
      fun h b e => ⟨h.1 b e,h.2 b e⟩⟩

lemma sectionAll : inflateAll X ⋙ reduceAll X = 𝟭 _ := by
  apply Functor.hext
  · intro P; rfl
  · intro P Q f
    apply heq_of_eq
    funext b
    apply StateMap.ext
    ext i
    change (X.route i = some b → i ∈ allKeep X f) ↔ i ∈ (f b).keep
    by_cases e : X.route i = some b
    · rw [imp_iff_right e, allKeep_part X f e]
    · simp [e,(f b).outside i e]

lemma keep_used {P Q : Into X} (f : P ⟶ Q) :
    f.keep ∩ used X = used X ∩ allKeep X ((reduceAll X).map f) := by
  ext i
  refine ⟨fun h => ⟨h.2, fun _ _ _ => h.1⟩, fun h => ⟨?_,h.1⟩⟩
  obtain ⟨b,hb⟩ := Set.mem_iUnion.mp h.1
  exact h.2 b hb hb

structure Splitting (s : Set (Fin n.size)) where
  D : Listing n
  q : atoms n ⟶ D
  i : D ⟶ atoms n
  qi : q ≫ i = cut n s
  iq : i ≫ q = 𝟙 D

def chosen (s : Set (Fin n.size)) : Splitting (n := n) s :=
  Classical.choice (by
    obtain ⟨D,q,i,qi,iq⟩ := split_cut (n := n) s
    exact ⟨⟨D,q,i,qi,iq⟩⟩)

abbrev totalSplit := chosen (n := n) (used X)
abbrev partSplit (b : Fin X.count) := chosen (n := n) (support X b)

def combined : States X ⥤ Listing n where
  obj _ := (totalSplit X).D
  map f := (totalSplit X).i ≫ cut n (allKeep X f) ≫ (totalSplit X).q
  map_id P := by
    change (totalSplit X).i ≫ cut n (((inflateAll X).map (𝟙 P)).keep) ≫ (totalSplit X).q = _
    rw [CategoryTheory.Functor.map_id]
    change (totalSplit X).i ≫ cut n Set.univ ≫ (totalSplit X).q = 𝟙 _
    rw [cut_id,Category.id_comp,(totalSplit X).iq]
  map_comp f g := by
    change (totalSplit X).i ≫ cut n (((inflateAll X).map (f ≫ g)).keep) ≫ (totalSplit X).q = _
    rw [Functor.map_comp]
    change (totalSplit X).i ≫ cut n (allKeep X f ∩ allKeep X g) ≫ (totalSplit X).q = _
    rw [← cut_comp, Category.assoc (cut n _), ← Category.assoc _ (totalSplit X).i,
      move_cut_back _ _ (totalSplit X).qi (totalSplit X).iq,Category.assoc]

def combinedMap : source X ⟶ reduceAll X ⋙ combined X where
  app _ := (totalSplit X).q
  naturality _ _ f := by
    let S := totalSplit X
    change cut n f.keep ≫ S.q = S.q ≫ S.i ≫ cut n (allKeep X ((reduceAll X).map f)) ≫ S.q
    rw [← Category.assoc S.q,S.qi,← Category.assoc,cut_comp,← keep_used,
      ← cut_comp,Category.assoc,(split_absorb _ _ S.qi S.iq).1]

def combinedBack : combined X ⟶ inflateAll X ⋙ source X where
  app _ := (totalSplit X).i
  naturality _ _ f := move_cut_back _ _ (totalSplit X).qi (totalSplit X).iq (allKeep X f)

def combinedLegs : combined X ⟶ (Functor.const _).obj X :=
  combinedBack X ≫ CategoryTheory.Functor.whiskerLeft (inflateAll X) (Regroup.legs X)

lemma combined_factor (P : Into X) :
    (combinedMap X).app P ≫ (combinedLegs X).app ((reduceAll X).obj P) =
      (Regroup.legs X).app P := by
  let S := totalSplit X
  change S.q ≫ S.i ≫ quotient X P.bits = quotient X P.bits
  rw [← Category.assoc,S.qi,cut_quotient]
  congr 1
  ext b
  exact ⟨fun h => h.1,fun hb => ⟨hb,inUsed X b⟩⟩

abbrev localPart (b : Fin X.count) : State X (some b) ⥤ Listing n :=
  let S := partSplit X b
  partDiagram X S.q S.i S.qi S.iq (some b)
abbrev localMap (b : Fin X.count) : source (block X b) ⟶ reduceBlock X b ⋙ localPart X b :=
  let S := partSplit X b
  blockMap X S.q S.i S.qi S.iq b rfl
abbrev localLegs (b : Fin X.count) : localPart X b ⟶ (Functor.const _).obj (block X b) :=
  let S := partSplit X b
  partLegs X S.q S.i S.qi S.iq b

def localBack (b : Fin X.count) : localPart X b ⟶ inflate X b ⋙ source (block X b) where
  app _ := (partSplit X b).i
  naturality _ _ f := move_cut_back _ _ (partSplit X b).qi (partSplit X b).iq f.keep

lemma local_factor (b : Fin X.count) (P : Into (block X b)) :
    (localMap X b).app P ≫ (localLegs X b).app ((reduceBlock X b).obj P) =
      (Regroup.legs (block X b)).app P :=
  block_factor X _ _ (partSplit X b).qi (partSplit X b).iq b rfl P

lemma combined_back (Q : States X) :
    (combinedBack X).app Q ≫ (combinedMap X).app ((inflateAll X).obj Q) =
      𝟙 ((combined X).obj Q) :=
  (totalSplit X).iq

lemma local_back (b : Fin X.count) (Q : State X (some b)) :
    (localBack X b).app Q ≫ (localMap X b).app ((inflate X b).obj Q) =
      𝟙 ((localPart X b).obj Q) :=
  (partSplit X b).iq

lemma cut_by_part (b : Fin X.count) {P Q : States X} (f : P ⟶ Q) :
    cut n (allKeep X f) ≫ (partSplit X b).q =
      (partSplit X b).q ≫ (localPart X b).map (f b) := by
  let S := partSplit X b
  change _ = S.q ≫ S.i ≫ cut n (f b).keep ≫ S.q
  have e : support X b ∩ (f b).keep = allKeep X f ∩ support X b := by
    ext i
    exact ⟨fun h => ⟨(allKeep_part X f h.1).mpr h.2,h.1⟩,
      fun h => ⟨h.2,(allKeep_part X f h.2).mp h.1⟩⟩
  rw [← Category.assoc S.q,S.qi,← Category.assoc,cut_comp,e,
    ← cut_comp,Category.assoc,(split_absorb _ _ S.qi S.iq).1]

def comparePart (b : Fin X.count) : combined X ⟶ part X b ⋙ localPart X b where
  app _ := (totalSplit X).i ≫ (partSplit X b).q
  naturality _ _ f := by
    erw [← Category.assoc, (combinedBack X).naturality f]
    change ((totalSplit X).i ≫ cut n (allKeep X f)) ≫ (partSplit X b).q =
      ((totalSplit X).i ≫ (partSplit X b).q) ≫ (localPart X b).map (f b)
    erw [Category.assoc,cut_by_part,Category.assoc]
    rfl

lemma compare_legs (b : Fin X.count) (P : States X) :
    (comparePart X b).app P ≫ (localLegs X b).app (P b) =
      (combinedLegs X).app P ≫ Regroup.projection X b := by
  let S := totalSplit X
  let T := partSplit X b
  change (S.i ≫ T.q) ≫ (localLegs X b).app (P b) =
    (S.i ≫ (Regroup.legs X).app ((inflateAll X).obj P)) ≫ Regroup.projection X b
  erw [Category.assoc,Category.assoc,projected_leg]
  exact congrArg (S.i ≫ ·) (local_factor X b ((onBlock X b).obj ((inflateAll X).obj P)))

abbrev stateIndex (b : Fin X.count) := nerve (State X (some b))

lemma partBijective (l : SimplexCategoryᵒᵖ) :
    Function.Bijective (fun x : (nerve (States X)).obj l => fun b =>
      (nerveMap (part X b)).app l x) := by
  let join : (∀ b, (stateIndex X b).obj l) → (nerve (States X)).obj l :=
    fun f => CategoryTheory.Functor.pi' (C := fun b => State X (some b))
      (A := Fin (l.unop.len+1)) f
  exact Function.bijective_iff_has_inverse.mpr ⟨join,fun _ => rfl,fun _ => rfl⟩

end States

section
variable {n : PointedArity.{u+2}} (X : Listing n)

lemma stateSmall (b : Fin X.count) : Small.{u} (stateIndex X b).N := by
  let E := State X (some b)
  have : Small.{u} E := small_of_injective (f := fun P : E => P.active)
    (fun _ _ h => State.ext h)
  have : ∀ n, Small.{u} ((nerve E).nonDegenerate n) := by
    intro k
    let I := Fin (k + 1)
    let data := Σ o : I → E, ∀ i j : I, (i ⟶ j) → (o i ⟶ o j)
    suffices Small.{u} ((nerve E).obj (op ⦋k⦌)) from
      small_of_injective (f := fun x : (nerve E).nonDegenerate k => x.val) Subtype.val_injective
    change Small.{u} (I ⥤ E)
    apply small_of_injective (f := fun F : I ⥤ E => (⟨F.obj,fun _ _ f => F.map f⟩ : data))
    rintro ⟨o,a,_,_⟩ ⟨p,d,_,_⟩ e
    obtain ⟨h,w⟩ := Sigma.mk.inj e
    dsimp only at h w
    subst p
    have q := eq_of_heq w
    apply CategoryTheory.Functor.hext
    · intro; rfl
    intro i j f
    exact heq_of_eq (congrFun (congrFun (congrFun q i) j) f)
  apply small_of_surjective (f := fun x : Σ k, (nerve E).nonDegenerate k =>
    SSet.N.mk x.2.val x.2.property)
  intro x
  obtain ⟨k,y,rfl⟩ := x.mk_surjective
  exact ⟨⟨k,y⟩,rfl⟩

end

open GeoVolumeTwo.MotYonedaFree GeoVolumeTwo.MotMappingCore GeoVolumeTwo.MotMappingExistence
open GeoVolumeTwo.MotMappingPointwise GeoVolumeTwo.Mot.ReductionCompletion
open Transport MappingUniversal Pointwise Pointwise.Comparison Family Contraction Border
set_option backward.isDefEq.respectTransparency false

section Prisms
variable {A B D : Type (u+1)} [Category.{0} A] [Category.{0} B] [Category.{0} D]
  {C : SSet.{u+1}} {F G H : A ⥤ B} (p : nerve B ⟶ C) (α : F ⟶ G)

/-- A natural transformation followed by a simplicial diagram, as an edge in
the category of diagrams. -/
def edgeOf : Vertex (Mapping Δ[1] (Mapping (nerve A) C)) :=
  Named (turn (Regroup.arrowFamily α ≫ act p))

lemma edgeEnds :
    (evalAt _ 1 0).app _ (edgeOf p α) = Named (nerveMap F ≫ p) ∧
    (evalAt _ 1 1).app _ (edgeOf p α) = Named (nerveMap G ≫ p) := by
  unfold edgeOf
  rw [turnEndpoint,turnEndpoint,ev,ev,Regroup.family_source,Regroup.family_target]
  exact ⟨rfl,rfl⟩

lemma edgeOf_eq : edgeOf p α = Named (curry (Regroup.prism α ≫ p)) := by
  apply congrArg Named
  apply uncurry_injective
  rw [turn,uncurry_curry,uncurry_curry,act,uncurry_natural_right,Regroup.arrowFamily,
    uncurry_curry]
  simp

lemma lineRead {J : SSet.{u+1}} (a : J ⟶ Mapping Δ[1] (nerve B)) (x : Vertex J) :
    SSet.yonedaEquiv (unname (a.app _ x)) = Regroup.line a x := by
  rw [unname,← SSet.const_comp,uncurry_natural_left]
  change (uncurry a).app _ (Regroup.unitEdge.edge,
      J.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) = _
  rw [Subsingleton.elim (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (SimplexCategory.σ 0)]
  rfl

lemma componentName (x : Vertex (nerve A)) :
    (Regroup.arrowFamily α).app _ x =
      Named (SSet.yonedaEquiv.symm (nerve.edgeMk (α.app (nerveEquiv x))).edge) := by
  have e : unname ((Regroup.arrowFamily α).app _ x) =
      SSet.yonedaEquiv.symm (nerve.edgeMk (α.app (nerveEquiv x))).edge := by
    apply SSet.yonedaEquiv.injective
    rw [lineRead,Regroup.family_line,Equiv.apply_symm_apply]
    rfl
  rw [← e,namedUnname]

lemma edgeAt (x : Vertex (nerve A)) :
    ((ihom Δ[1]).map (Diagram.evaluate C x)).app _ (edgeOf p α) =
      Named (SSet.yonedaEquiv.symm (nerve.edgeMk (α.app (nerveEquiv x))).edge ≫ p) := by
  rw [edgeOf,namedPost,Diagram.evaluate,← turnAt,turnTwice,← namedPost,← componentName]
  rfl

lemma familySection (r : D ⥤ A) :
    nerveMap r ≫ Regroup.arrowFamily α = Regroup.arrowFamily (Functor.whiskerLeft r α) := by
  apply Regroup.path_ext _ _ (Regroup.family_source _) (Regroup.family_target _)
  · intro x
    rw [Regroup.line_pre,Regroup.family_line,Regroup.family_line]
    rfl
  · rw [Category.assoc, Regroup.family_source]; rfl
  · rw [Category.assoc, Regroup.family_target]; rfl

lemma edgePre (r : D ⥤ A) :
    ((ihom Δ[1]).map ((MonoidalClosed.pre (nerveMap r)).app C)).app _ (edgeOf p α) =
      edgeOf p (Functor.whiskerLeft r α) := by
  rw [edgeOf,namedPost,← turnPre,← Category.assoc, familySection]
  rfl

lemma edgeExt {F' G' : A ⥤ B} (β : F' ⟶ G') (h : F = F') (k : G = G')
    (l : ∀ a, ComposableArrows.mk₁ (α.app a) = ComposableArrows.mk₁ (β.app a)) :
    edgeOf p α = edgeOf p β := by
  subst F' G'
  have e : α = β := NatTrans.ext (funext fun a => Regroup.mk_inj (l a))
  rw [e]

lemma edgeConst (A : Type (u+1)) [Category.{0} A] {X Y : B} (f : X ⟶ Y) :
    ((ihom Δ[1]).map (diagonal (nerve A) C)).app _
      (Named (SSet.yonedaEquiv.symm (nerve.edgeMk f).edge ≫ p)) =
    edgeOf p ((Functor.const A).map f) := by
  have h : Regroup.arrowFamily ((Functor.const A).map f) =
      SSet.const (Named (SSet.yonedaEquiv.symm (nerve.edgeMk f).edge)) := by
    let r : A ⥤ B := (Functor.const A).obj X
    have er : nerveMap r = SSet.const (nerveEquiv.symm X) := by
      ext l c
      apply Functor.hext
      · intro; rfl
      · intros; rfl
    have e := familySection ((Functor.const B).map f) r
    rw [er,SSet.const_comp,componentName] at e
    exact e.symm
  rw [edgeOf,h,SSet.const_comp,act,namedPost,namedPost,Interchange.Descent.turnConstant]

open SSet in
private def diagramSimplex {n : ℕ} (V : ComposableArrows (A ⥤ B) n) :
    nerve A ⊗ Δ[n] ⟶ nerve B where
  app l := ↾fun x =>
    let v := (stdSimplex.asOrderHom x.2).monotone.functor ⋙ V
    { obj := fun i => (v.obj i).obj (x.1.obj i)
      map := fun {i j} f => (v.obj i).map (x.1.map f) ≫ (v.map f).app (x.1.obj j)
      map_id := by intro i; simp
      map_comp := by
        intro i j k f g
        simp only [Functor.map_comp,NatTrans.comp_app,Category.assoc]
        rw [← Category.assoc ((v.map f).app _),← NatTrans.naturality,Category.assoc] }
  naturality := by intros; rfl

lemma edgeId (F : A ⥤ B) :
    edgeOf p (𝟙 F) = frozen Δ[1] (Named (nerveMap F ≫ p)) := by
  have h : Regroup.prism (𝟙 F) = fst _ _ ≫ nerveMap F := by
    change diagramSimplex (ComposableArrows.mk₁ (𝟙 F)) = _
    rw [← nerve.σ₀_mk₀_eq]
    ext l c
    apply Functor.hext
    · intro; rfl
    · intro i j f
      change F.map (c.1.map f) ≫ 𝟙 _ ≍ F.map (c.1.map f)
      rw [Category.comp_id]
  rw [edgeOf_eq,h,frozen,diagonalNamed]
  apply congrArg Named
  apply uncurry_injective
  rw [uncurry_curry,constName,uncurry_natural_left,name,uncurry_curry]
  rfl

private lemma diagramFace (V : ComposableArrows (A ⥤ B) 2) (i : Fin 3) :
    (edgeRestriction (Mapping (nerve A) C) i).app _
      (Named (curry (diagramSimplex V ≫ p))) =
    Named (curry (diagramSimplex ((nerve (A ⥤ B)).δ i V) ≫ p)) := by
  rw [edgeRestriction,namedPre,← curry_natural_left]
  rfl

lemma edgeTriangle (β : G ⟶ H) :
    Triangle (edgeOf p α) (edgeOf p β) (edgeOf p (α ≫ β)) := by
  refine ⟨Named (curry (diagramSimplex (ComposableArrows.mk₂ α β) ≫ p)), ?_, ?_, ?_⟩
  · rw [diagramFace,nerve.δ₂_mk₂_eq,edgeOf_eq]; rfl
  · rw [diagramFace,nerve.δ₀_mk₂_eq,edgeOf_eq]; rfl
  · rw [diagramFace,nerve.δ₁_mk₂_eq,edgeOf_eq]; rfl

end Prisms

section Transfer
variable {A B C : SSet.{u+1}} [C.Quasicategory]

/-- Restrict transformations into a constant along an index map and then
compose with the given comparison of diagrams. -/
lemma restrictAlong (r : A ⟶ B) (f : A ⟶ C) (g : B ⟶ C)
    (a : Vertex (Arr (Mapping A C)))
    (ha : (evalAt _ 1 0).app _ a = Named f ∧
      (evalAt _ 1 1).app _ a = Named (r ≫ g)) (y : Vertex C) :
    ∃ (b : mappingSpace (Named g) ((diagonal B C).app _ y) ⟶
        mappingSpace (Named f) ((diagonal A C).app _ y))
      (s : mappingSpace (Named g) ((diagonal B C).app _ y) ⟶ Tri (Mapping A C)),
      s ≫ edgeRestriction _ 2 = SSet.const a ∧
      s ≫ edgeRestriction _ 0 = forgetEndpoints _ _ ≫ act ((MonoidalClosed.pre r).app C) ∧
      s ≫ edgeRestriction _ 1 = b ≫ forgetEndpoints _ _ := by
  let q := (MonoidalClosed.pre r).app C
  let d := forgetEndpoints (Named g) ((diagonal B C).app _ y)
  have ds : d ≫ evalAt _ 1 0 = SSet.const (Named g) := (mem (𝟙 _)).1
  have dt : d ≫ evalAt _ 1 1 = SSet.const ((diagonal B C).app _ y) := (mem (𝟙 _)).2
  have h : SSet.const a ≫ tgt _ = (d ≫ act q) ≫ src _ := by
    rw [tgt,src,ev,ds,SSet.const_comp,SSet.const_comp,ha.2,namedPre]
  obtain ⟨s,sl,sr⟩ := Comparison.compose _ _ h
  have hs : (s ≫ edgeRestriction _ 1) ≫ src _ = SSet.const (Named f) := by
    rw [(faceEnds s).1,sl,src,SSet.const_comp,ha.1]
  have ht : (s ≫ edgeRestriction _ 1) ≫ tgt _ =
      SSet.const ((diagonal A C).app _ y) := by
    rw [(faceEnds s).2.1,sr,tgt,ev,dt,SSet.const_comp,preDiagApp]
  exact ⟨restrictTo _ hs ht,s,sl,sr,rfl⟩

/-- Splitting a comparison of diagrams suffices to descend a colimit.
The two comparison maps on transformations into a constant compose to
the identity up to homotopy. Use two-out-of-six with the large colimit. -/
lemma splitColimit (r : A ⟶ B) (s : B ⟶ A) (rs : s ≫ r = 𝟙 B)
    (f : A ⟶ C) (g : B ⟶ C)
    (a : Vertex (Arr (Mapping A C))) (b : Vertex (Arr (Mapping B C)))
    (ha : (evalAt _ 1 0).app _ a = Named f ∧ (evalAt _ 1 1).app _ a = Named (r ≫ g))
    (hb : (evalAt _ 1 0).app _ b = Named g ∧ (evalAt _ 1 1).app _ b = Named (s ≫ f))
    (split : Triangle b ((act ((MonoidalClosed.pre s).app C)).app _ a)
      (frozen Δ[1] (Named g)))
    (c : Vertex (cocones f)) (d : Vertex (cocones g))
    (hx : apex f c = apex g d) (hc : IsColimit f c)
    (comm : Triangle a ((act ((MonoidalClosed.pre r).app C)).app _ d.val.2) c.val.2) :
    IsColimit g d := by
  obtain ⟨z,zl,zr,zm⟩ := comm
  obtain ⟨j,jl,jr,jm⟩ := split
  apply (isColimit_iff g d).mpr
  intro y
  obtain ⟨e,t,tl,tr,tm⟩ := compositeCocone g d y
  obtain ⟨i,u,ul,ur,um⟩ := restrictAlong r f g a ha y
  obtain ⟨k,v,vl,vr,vm⟩ := restrictAlong s g f b hb y
  have := mappingKan (apex g d) y
  have := mappingKan (Named g) ((diagonal B C).app _ y)
  have := mappingKan (Named f) ((diagonal A C).app _ y)
  let q := (MonoidalClosed.pre r).app C
  let p := (MonoidalClosed.pre s).app C
  refine ⟨e,t,weakThree e i k ?_ ?_,tl,tr,tm⟩
  · obtain ⟨w,wl,wr,wm⟩ := Interchange.paste (t ≫ (ihom Δ[2]).map q) (e ≫ u)
      (SSet.const z) (by rw [postFace,tm,Category.assoc,Category.assoc,ur])
      (by rw [postFace,tl,SSet.const_comp,SSet.const_comp,zr])
      (by rw [Category.assoc,ul,SSet.comp_const,SSet.const_comp,zl])
    have h := (isColimit_iff f c).mp hc y
    rw [hx] at h
    obtain ⟨l,o,hl,ol,or',om⟩ := h
    apply Transport.comparisonWeak hl o w om
    · rw [wm,Category.assoc,um,Category.assoc]
    · rw [ol,wl,SSet.const_comp,zm]
    · rw [or',wr,postFace,tr,actComp,show diagonal B C ≫ q = _ from preDiag r C]
  · obtain ⟨w,wl,wr,wm⟩ := Interchange.paste (u ≫ (ihom Δ[2]).map p) (i ≫ v)
      (SSet.const j) (by rw [postFace,um,Category.assoc,Category.assoc,vr])
      (by rw [postFace,ul,SSet.const_comp,SSet.const_comp,jr])
      (by rw [Category.assoc,vl,SSet.comp_const,SSet.const_comp,jl])
    let D := mappingSpace (Named g) ((diagonal B C).app _ y)
    let h := forgetEndpoints (Named g) ((diagonal B C).app _ y)
    have idw : WeakEquivalence (𝟙 D) := (MotKan.weakIso _).mpr
      (MotKan.anodyneIso _ (SSet.anodyneExtensions.of_isIso _))
    have qp : q ≫ p = 𝟙 _ := by
      simpa only [pre_map,pre_id,NatTrans.comp_app,NatTrans.id_app] using
        congrArg (fun t => (MonoidalClosed.pre t).app C) rs
    apply Transport.comparisonWeak idw (deg 0 h) w
    · rw [Category.id_comp]; exact degId 0 h 1 (.inr rfl)
    · rw [wm,Category.assoc,vm,Category.assoc]
    · rw [wl,SSet.const_comp,jm,deg0 h _ (mem (𝟙 _)).1]
    · rw [wr,postFace,ur,actComp,show (MonoidalClosed.pre r).app C ≫ p = 𝟙 _ from qp,
        act,CategoryTheory.Functor.map_id,Category.comp_id]
      exact degId 0 h 0 (.inl rfl)

end Transfer

section ChangeIndex
variable {A B D : Type (u+1)} [Category.{0} A] [Category.{0} B] [Category.{0} D]
  {C : SSet.{u+1}} {F : A ⥤ D} {G : B ⥤ D} (p : nerve D ⟶ C)

lemma nerveSection (r : A ⥤ B) (s : B ⥤ A) (rs : s ⋙ r = 𝟭 B) :
    nerveMap s ≫ nerveMap r = 𝟙 (nerve B) := by
  change nerveMap (s ⋙ r) = _
  rw [rs]
  rfl

lemma edgeSplit (r : A ⥤ B) (s : B ⥤ A) (rs : s ⋙ r = 𝟭 B)
    (α : F ⟶ r ⋙ G) (β : G ⟶ s ⋙ F)
    (back : ∀ t, ComposableArrows.mk₁ (β.app t ≫ α.app (s.obj t)) =
      ComposableArrows.mk₁ (𝟙 (G.obj t))) :
    Triangle (edgeOf p β) ((act ((MonoidalClosed.pre (nerveMap s)).app C)).app _ (edgeOf p α))
      (frozen Δ[1] (Named (nerveMap G ≫ p))) := by
  have k := edgeTriangle p β (Functor.whiskerLeft s α)
  have w : edgeOf p (β ≫ Functor.whiskerLeft s α) = edgeOf p (𝟙 G) := by
    refine edgeExt p _ _ rfl ?_ back
    change (s ⋙ r) ⋙ G = G
    rw [rs]
    rfl
  rw [w,edgeId] at k
  rw [act,edgePre]
  exact k

lemma edgeComm (r : A ⥤ B) (α : F ⟶ r ⋙ G)
    (X : D) (c : F ⟶ (Functor.const A).obj X) (d : G ⟶ (Functor.const B).obj X)
    (fac : ∀ t, α.app t ≫ d.app (r.obj t) = c.app t) :
    Triangle (edgeOf p α) ((act ((MonoidalClosed.pre (nerveMap r)).app C)).app _ (edgeOf p d))
      (edgeOf p c) := by
  have k := edgeTriangle p α (Functor.whiskerLeft r d)
  have w : α ≫ Functor.whiskerLeft r d = c := NatTrans.ext (funext fac)
  rw [w] at k
  rw [act,edgePre]
  exact k

lemma edgeRestrictEnds (r : A ⥤ B) (α : F ⟶ r ⋙ G) :
    (evalAt _ 1 0).app _ (edgeOf p α) = Named (nerveMap F ≫ p) ∧
    (evalAt _ 1 1).app _ (edgeOf p α) = Named (nerveMap r ≫ nerveMap G ≫ p) :=
  edgeEnds p α

lemma edgeCocone (X : D) (d : G ⟶ (Functor.const B).obj X) :
    ∃ e : Vertex (cocones (nerveMap G ≫ p)),
      e.val.1 = p.app (op ⦋0⦌) (nerveEquiv.symm X) ∧ e.val.2 = edgeOf p d := by
  obtain ⟨e,ex,el⟩ := realizeCocone (nerveMap G ≫ p) (p.app (op ⦋0⦌) (nerveEquiv.symm X))
    (arrowFamily d ≫ act p) (by rw [src,ev,family_source])
    (by rw [tgt,ev,family_const,SSet.const_comp])
  exact ⟨e,ex,by rw [← legsName _ e,el]; rfl⟩

end ChangeIndex

section Descent
variable {n : ℕ} {C : SSet.{u+1}} [C.Quasicategory]
  (X : Listing (⟨n⟩ : PointedArity.{u+2})) (p : K n ⟶ C)

def StateColimit {A : Type (u+1)} [Category.{0} A]
    (G : A ⥤ Listing (⟨n⟩ : PointedArity.{u+2})) (d : G ⟶ (Functor.const A).obj X) : Prop :=
  ∃ c : Vertex (cocones (nerveMap G ≫ p)),
    c.val.1 = p.app (op ⦋0⦌) (nerveEquiv.symm X) ∧ c.val.2 = edgeOf p d ∧ IsColimit _ c

lemma stateDescent (h : AtomColimit X p)
    {A : Type (u+1)} [Category.{0} A]
    (r : Into X ⥤ A) (s : A ⥤ Into X) (rs : s ⋙ r = 𝟭 A)
    (G : A ⥤ Listing (⟨n⟩ : PointedArity.{u+2})) (d : G ⟶ (Functor.const A).obj X)
    (α : source X ⟶ r ⋙ G) (β : G ⟶ s ⋙ source X)
    (back : ∀ t, ComposableArrows.mk₁ (β.app t ≫ α.app (s.obj t)) =
      ComposableArrows.mk₁ (𝟙 (G.obj t)))
    (fac : ∀ t, α.app t ≫ d.app (r.obj t) = (Regroup.legs X).app t) :
    StateColimit X p G d := by
  obtain ⟨c,hx,hl,hc⟩ := h
  obtain ⟨e,ex,he⟩ := edgeCocone p X d
  have hleg : c.val.2 = edgeOf p (Regroup.legs X) := by rw [← legsName _ c,hl]; rfl
  refine ⟨e,ex,he,splitColimit (nerveMap r) (nerveMap s) (nerveSection r s rs)
    (nerveMap (source X) ≫ p) (nerveMap G ≫ p) (edgeOf p α) (edgeOf p β)
    (edgeRestrictEnds p r α) (edgeRestrictEnds p s β) (edgeSplit p r s rs α β back)
    c e (hx.trans ex.symm) hc ?_⟩
  rw [he,hleg]
  exact edgeComm p r α X (Regroup.legs X) d fac

/-- Descend both the joint diagram and each block diagram along their
split changes of index. The specified legs will enter the comparison triangles. -/
theorem stateColimits
    (h : ∀ Y : Listing (⟨n⟩ : PointedArity.{u+2}), AtomColimit Y p) :
    StateColimit X p (combined X) (combinedLegs X) ∧
    ∀ b, StateColimit (block X b) p (localPart X b) (localLegs X b) := by
  constructor
  · exact stateDescent X p (h X) (reduceAll X) (inflateAll X) (sectionAll X)
      (combined X) (combinedLegs X) (combinedMap X) (combinedBack X)
      (fun t => congrArg ComposableArrows.mk₁ (combined_back X t)) (combined_factor X)
  · intro b
    exact stateDescent _ p (h _) (reduceBlock X b) (inflate X b) (section_block X b)
      (localPart X b) (localLegs X b) (localMap X b) (localBack X b)
      (fun t => congrArg ComposableArrows.mk₁ (local_back X b t)) (local_factor X b)

end Descent

section Comparisons
variable {n : ℕ} {C : SSet.{u+1}}
  (X : Listing (⟨n⟩ : PointedArity.{u+2})) (p : K n ⟶ C)

abbrev valueAt (D : Listing (⟨n⟩ : PointedArity.{u+2})) :=
  p.app (op ⦋0⦌) (nerveEquiv.symm D)

abbrev projectValue (b : Fin X.count) : Vertex (Mapping Δ[1] C) :=
  Named (SSet.yonedaEquiv.symm (nerve.edgeMk (Regroup.projection X b)).edge ≫ p)

abbrev localValues (b : Fin X.count) := nerveMap (localPart X b) ≫ p

/-- The two composites have a common third edge because the underlying
natural transformations agree before applying the simplicial map. -/
lemma projectionTriangles (b : Fin X.count) :
    ∃ w : Vertex (Mapping Δ[1] (Mapping (nerve (States X)) C)),
      Triangle (edgeOf p (combinedLegs X))
        ((act (diagonal (nerve (States X)) C)).app _ (projectValue X p b)) w ∧
      Triangle (edgeOf p (comparePart X b))
        ((act ((MonoidalClosed.pre (nerveMap (part X b))).app C)).app _
          (edgeOf p (localLegs X b))) w := by
  rw [projectValue,act,act,edgeConst,edgePre]
  let f := (Functor.const (States X)).map (Regroup.projection X b)
  have w : comparePart X b ≫ Functor.whiskerLeft (part X b) (localLegs X b) =
      combinedLegs X ≫ f := NatTrans.ext (funext (compare_legs X b))
  refine ⟨_,edgeTriangle p (combinedLegs X) f,?_⟩
  rw [← w]
  exact edgeTriangle _ _ _

end Comparisons

/-- At every tuple of states the comparison edges are the projections
from the union of the supports onto its pairwise disjoint parts. -/
lemma pointwiseFan
    {n : ℕ} {C : SSet.{u+1}} [C.Quasicategory]
    (X : Listing (⟨n⟩ : PointedArity.{u+2})) (h : 2 ≤ X.count)
    (p : K n ⟶ C) (ht : Terminal (p.app _ (root n))) (hp : ProductTest n p)
    (x : Vertex (nerve (States X))) :
    FiniteFan ((nerveMap (combined X) ≫ p).app _ x)
      (fun b => (nerveMap (localPart X b) ≫ p).app _ ((nerveMap (part X b)).app _ x))
      (fun b => ((ihom Δ[1]).map (Diagram.evaluate C x)).app _ (edgeOf p (comparePart X b))) := by
  let S := totalSplit X
  let T := partSplit X
  have eq : (nerveMap (combined X) ≫ p).app _ x = p.app (op ⦋0⦌) (nerveEquiv.symm S.D) :=
    congrArg (p.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  have eq' (b : Fin X.count) :
      (nerveMap (localPart X b) ≫ p).app _ ((nerveMap (part X b)).app _ x) =
        p.app (op ⦋0⦌) (nerveEquiv.symm (T b).D) :=
    congrArg (p.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  rw [eq,funext eq',funext (fun b => edgeAt p (comparePart X b) x)]
  refine cutFan h p ht hp (support X) (supports_disjoint X) (used X) rfl
    S.D (fun b => (T b).D) S.q S.i (fun b => (T b).q) (fun b => (T b).i)
    S.iq (fun b => (T b).iq) ?_ ?_
  · intro t
    rw [S.qi,cut_run]
  · intro b t
    rw [(T b).qi,cut_run]

section Regrouped
variable {C : SSet.{u+1}} {n m : ℕ} (a : (⟨n⟩ : PointedArity.{u+2}) ⟶ ⟨m⟩) (p : K n ⟶ C)

abbrev grouped := (reindex a).obj (atoms ⟨m⟩)
abbrev oneBlock (i : Fin m) := (reindex a).obj (single (inert.{u+2} m i))
abbrev leg (i : Fin m) : grouped a ⟶ oneBlock a i := (reindex a).map (projectAtom i)

lemma grouped_route (j : Fin n) : (grouped a).route j = a j := by
  change (a j).bind some = a j
  cases a j <;> rfl

lemma block_route (i : Fin m) (j : Fin n) :
    (oneBlock a i).route j = if a j = some i then some (0 : Fin 1) else none := by
  change (a j).bind (inert.{u+2} m i) = _
  cases a j <;> simp [inert]

lemma leg_run (i : Fin m) (s : Set (Fin m)) :
    (leg a i).run s = { _t | i ∈ s } := rfl

lemma grouped_leg (i : Fin m) :
    (productArrows m ≫ (ihom Δ[1]).map (shape.map a.op ≫ p)).app _ ⟨i⟩ =
      Named (SSet.yonedaEquiv.symm (nerve.edgeMk (leg a i)).edge ≫ p) := by
  change ((ihom Δ[1]).map (shape.map a.op ≫ p)).app _
    (Named (SSet.yonedaEquiv.symm (nerve.edgeMk (projectAtom.{u} i)).edge)) = _
  rw [namedPost,← Category.assoc,SSet.yonedaEquiv_symm_comp]
  have e : (shape.map a.op).app _ (nerve.edgeMk (projectAtom.{u} i)).edge =
      (nerve.edgeMk (leg a i)).edge := nerveMap_app_mk₁ (reindex a) (projectAtom i)
  rw [e]
  rfl

lemma oneBlock_eq (i : Fin m) : oneBlock a i = Regroup.block (grouped a) i := by
  apply congrArg (Listing.mk 1)
  funext j
  change (oneBlock a i).route j =
    if (grouped a).route j = some i then some (0 : Fin 1) else none
  rw [grouped_route,block_route]

lemma projection_eq (i : Fin m) :
    (nerve.edgeMk (leg a i)).edge = (nerve.edgeMk (Regroup.projection (grouped a) i)).edge := by
  have aux {A D E : Listing (⟨n⟩ : PointedArity.{u+2})} (f : A ⟶ D) (g : A ⟶ E)
      (h : D = E) (e : HEq f g) : (nerve.edgeMk f).edge = (nerve.edgeMk g).edge := by
    subst E
    cases eq_of_heq e
    rfl
  apply aux _ _ (oneBlock_eq a i)
  apply eqOperation (f := leg a i) (g := Regroup.projection (grouped a) i) rfl _ rfl
  funext j
  change (oneBlock a i).route j =
    if (grouped a).route j = some i then some (0 : Fin 1) else none
  rw [grouped_route,block_route]

lemma groupedObjects :
    productObjects m ≫ shape.map a.op ≫ p =
      productFamily (fun b : Fin m =>
        SSet.const (p.app _ (nerveEquiv.symm (Regroup.block (grouped a) b)))) := by
  apply Regroup.discreteExt
  intro b
  change (shape.map a.op ≫ p).app _
      ((SSet.const (X := 𝟙_ SSet) (nerveEquiv.symm (single (inert.{u+2} m b)))).app _
        PUnit.unit) =
    (SSet.const (X := 𝟙_ SSet) (p.app _ (nerveEquiv.symm (Regroup.block (grouped a) b)))).app _
      PUnit.unit
  erw [constVertex,constVertex,← oneBlock_eq]
  rfl

lemma groupedArrows :
    productArrows m ≫ (ihom Δ[1]).map (shape.map a.op ≫ p) =
      productFamily (fun b : Fin m => SSet.const (Named
        (SSet.yonedaEquiv.symm (nerve.edgeMk (Regroup.projection (grouped a) b)).edge ≫ p))) := by
  apply Regroup.discreteExt
  intro b
  rw [grouped_leg,projection_eq]
  exact (constVertex (A := 𝟙_ SSet) _ PUnit.unit).symm

theorem projectedTest (h : FiniteFan (p.app _ (nerveEquiv.symm (grouped a)))
    (fun b => p.app _ (nerveEquiv.symm (Regroup.block (grouped a) b)))
    (fun b => Named (SSet.yonedaEquiv.symm (nerve.edgeMk
      (Regroup.projection (grouped a) b)).edge ≫ p))) :
    ProductTest m (shape.map a.op ≫ p) := by
  unfold ProductTest
  rw [groupedObjects,groupedArrows]
  exact h

end Regrouped

section Application
variable {n m : ℕ} {C : SSet.{u+1}} [C.Quasicategory]

/-- A listing is the product of its separate block values. The comparison
uses the projections of the actual listing, also for empty supports. -/
theorem listingFan
    (hc : HasSmallColimits.{u+1,u} C)
    (prod : C ⊗ C ⟶ C) (ha : Adj (lift (𝟙 C) (𝟙 C)) prod) (hs : Separate prod)
    (X : Listing (⟨n⟩ : PointedArity.{u+2})) (hm : 2 ≤ X.count)
    (p : K n ⟶ C) (ht : Terminal (p.app _ (root n))) (hp : ProductTest n p)
    (h : ∀ Y : Listing (⟨n⟩ : PointedArity.{u+2}), AtomColimit Y p) :
    FiniteFan (valueAt p X) (fun b => valueAt p (block X b)) (projectValue X p) := by
  obtain ⟨⟨c,hx,hl,hc'⟩,parts⟩ := stateColimits X p h
  unfold StateColimit at parts
  choose d dx dl hd using parts
  have he (b : Fin X.count) :
      (evalAt _ 1 0).app _ (projectValue X p b) = c.val.1 ∧
      (evalAt _ 1 1).app _ (projectValue X p b) = (d b).val.1 := by
    rw [hx,dx]
    exact Cuts.ends p (Regroup.projection X b)
  have w := finiteDistribution hc prod ha hs hm (nerve (States X)) (stateIndex X)
    (fun _ => inferInstance) (stateSmall X) (fun b => nerveMap (part X b))
    (partBijective X) (nerveMap (combined X) ≫ p) (localValues X p) c d hc' hd
    (fun b => edgeOf p (comparePart X b)) (fun b => edgeEnds p (comparePart X b))
    (pointwiseFan X hm p ht hp) (projectValue X p) he
    (by intro b; rw [hl,dl]; exact projectionTriangles X p b)
  rw [hx,funext dx] at w
  exact w

/-- The root needed for the regrouped right extension is preserved by every pointed map. -/
lemma reindexRoot (a : (⟨n⟩ : PointedArity.{u+2}) ⟶ ⟨m⟩) :
    (shape.map a.op).app _ (root m) = root n := by
  have e : (reindex a).obj (nil _) = nil _ := by
    apply congrArg (Listing.mk 0)
    funext i
    change (a i).bind (fun _ => none) = none
    cases a i <;> rfl
  exact ComposableArrows.ext₀ e

theorem testFromColimits
    (hc : HasSmallColimits.{u+1,u} C)
    (prod : C ⊗ C ⟶ C) (ha : Adj (lift (𝟙 C) (𝟙 C)) prod) (hs : Separate prod)
    (a : (⟨n⟩ : PointedArity.{u+2}) ⟶ ⟨m⟩) (p : K n ⟶ C)
    (ht : Terminal (p.app _ (root n))) (hp : ProductTest n p)
    (h : ∀ Y : Listing (⟨n⟩ : PointedArity.{u+2}), AtomColimit Y p) :
    ProductTest m (shape.map a.op ≫ p) := by
  by_cases hm : 2 ≤ m
  · exact projectedTest a p (listingFan hc prod ha hs (grouped a) hm p ht hp h)
  · exact regroupLow (by omega) a p ht

end Application

end GeoVolumeTwo.Mot.Based.Blocks.Calculation

namespace GeoVolumeTwo.Mot.Based.Blocks
open Motivic

/-- The product test for the regrouped diagram, with the original
pointwise extension and the product test on the input atoms. -/
theorem productCalculation : Expected.productCalculation.{u} := by
  intro k _ M t ht et y hy L R h₁ h₂ hLR ff F hF sm hsm hs n m a p hy' he hp
  obtain ⟨prod,hprod,hsep⟩ := productDistribution M t ht et hy L R h₁ h₂ hLR ff F hF sm hsm hs
  obtain ⟨_,hq⟩ := M.line.generated.1.1
  have : (H M).Quasicategory := hq.1
  have hroot : Terminal (p.app _ (root n)) := hy' ▸ hy
  exact Calculation.testFromColimits M.line.generated.1.2 prod hprod hsep
    a p hroot hp (Calculation.Atoms.colimits p he)

end GeoVolumeTwo.Mot.Based.Blocks
