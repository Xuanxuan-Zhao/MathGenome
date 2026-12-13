import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSegalResolution
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSegalDiagrams
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingEnriched
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingUniversal
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingCore
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotKan

open CategoryTheory Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotSegalLocality
open Mot MotCategoriesComparison Weighted
variable {A B C T U : SSet.{u}}

/-- The horizontal simplicial set of vertical T-families. -/
def families (C T : SSet.{u}) : SSet.{u} where
  obj k := T ⟶ (gamma.obj C).obj k
  map f := ↾fun g => g ≫ (gamma.obj C).map f
  map_id := by intros; ext g : 3; simp
  map_comp := by intros; ext g : 3; simp

def along (C : SSet.{u}) (j : T ⟶ U) : families C U ⟶ families C T where
  app _ := ↾fun g => j ≫ g
  naturality := by intros; ext g : 3; exact (Category.assoc _ _ _).symm

def evaluateFamily (f : A ⟶ families C T) : Weighted.Cone A C T where
  component x := f.app _ (SSet.yonedaEquiv x)
  natural a x := by
    erw [← SSet.yonedaEquiv_naturality]
    exact NatTrans.naturality_apply f a.op _

def assembleFamily (q : Weighted.Cone A C T) : A ⟶ families C T where
  app _ := ↾fun x => q.component (SSet.yonedaEquiv.symm x)
  naturality := by
    intro n m a
    ext x : 3
    change q.component (SSet.yonedaEquiv.symm (A.map a.unop.op x)) = _
    rw [← SSet.yonedaEquiv_symm_naturality_left,q.natural]
    rfl

def encode (f : A ⟶ families C T) : T ⟶ sections A C where
  app _ := ↾fun t => reparam (evaluateFamily f) (SSet.yonedaEquiv.symm t)
  naturality := by
    intro n m a
    ext t : 3
    change reparam _ (SSet.yonedaEquiv.symm (T.map a.unop.op t)) = _
    rw [← SSet.yonedaEquiv_symm_naturality_left]
    apply Weighted.Cone.ext
    funext k x
    exact Category.assoc _ _ _

def decodeCone (g : T ⟶ sections A C) : Weighted.Cone A C T where
  component x :=
    { app m := ↾fun t => SSet.yonedaEquiv ((g.app m t).component x)
      naturality := by
        intro m l a
        ext t
        change SSet.yonedaEquiv ((g.app l (T.map a t)).component x) = _
        rw [NatTrans.naturality_apply]
        exact (SSet.yonedaEquiv_naturality a.unop _).symm } 
  natural := by
    intro m n a x
    ext k t
    change SSet.yonedaEquiv ((g.app k t).component _) = _
    erw [Weighted.Cone.natural,SSet.yonedaEquiv_comp]
    rfl

def transpose : (A ⟶ families C T) ≃ (T ⟶ sections A C) where
  toFun := encode
  invFun g := assembleFamily (decodeCone g)
  left_inv f := by
    ext n x : 4
    change (decodeCone (encode f)).component (SSet.yonedaEquiv.symm x) = _
    ext m t
    change SSet.yonedaEquiv (SSet.yonedaEquiv.symm t ≫
      f.app n (SSet.yonedaEquiv (SSet.yonedaEquiv.symm x))) = _
    erw [Equiv.apply_symm_apply,SSet.yonedaEquiv_comp,Equiv.apply_symm_apply]
    rfl
  right_inv g := by
    ext n t : 4
    apply Weighted.Cone.ext
    funext k x
    change SSet.yonedaEquiv.symm t ≫ (decodeCone g).component
      (SSet.yonedaEquiv.symm (SSet.yonedaEquiv x)) = _
    rw [Equiv.symm_apply_apply]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp,Equiv.apply_symm_apply]
    rfl

lemma horizontal (f : B ⟶ families C T) (i : A ⟶ B) :
    transpose (i ≫ f) = transpose f ≫ restrictionMap C i := by
  ext m t : 4
  apply Weighted.Cone.ext
  funext k x
  change SSet.yonedaEquiv.symm t ≫ f.app _ (i.app _ (SSet.yonedaEquiv x)) =
    SSet.yonedaEquiv.symm t ≫ f.app _ (SSet.yonedaEquiv (x ≫ i))
  rw [SSet.yonedaEquiv_comp]

lemma vertical (f : A ⟶ families C U) (j : T ⟶ U) :
    transpose (f ≫ along C j) = j ≫ transpose f := by
  ext m t : 4
  apply Weighted.Cone.ext
  funext k x
  change SSet.yonedaEquiv.symm t ≫ j ≫ (evaluateFamily f).component x =
    SSet.yonedaEquiv.symm (j.app m t) ≫ (evaluateFamily f).component x
  rw [← SSet.yonedaEquiv_symm_comp,Category.assoc]

lemma familyLift (i : A ⟶ B) (j : T ⟶ U)
    [HasLiftingProperty j (restrictionMap C i)] : HasLiftingProperty i (along C j) := by
  refine ⟨fun {f g} s => ?_⟩
  have t : CommSq (transpose g) j (restrictionMap C i) (transpose f) :=
    ⟨by rw [← horizontal,← vertical,s.w]⟩
  refine ⟨⟨transpose.symm t.lift,transpose.injective ?_,transpose.injective ?_⟩⟩
  · rw [horizontal,Equiv.apply_symm_apply,t.fac_right]
  · rw [vertical,Equiv.apply_symm_apply,t.fac_left]

theorem familyTrivial (matching : SegalDiagrams.Expected.matching.{u})
    (C : SSet.{u}) [C.Quasicategory] (j : T ⟶ U) (hj : anodyneExtensions j) :
    Mot.Kan.Trivial (along C j) := by
  apply (MotKan.boundary _).mp
  intro n
  have : HasLiftingProperty j (restrictionMap C ∂Δ[n].ι) :=
    hj _ ((HomotopicalAlgebra.fibration_iff _).mp (matching C n))
  exact familyLift _ _

theorem sectionLift (matching : SegalDiagrams.Expected.matching.{u})
    (C : SSet.{u}) [C.Quasicategory] (i : A ⟶ B) [Mono i]
    (j : T ⟶ U) (hj : anodyneExtensions j) :
    HasLiftingProperty j (restrictionMap C i) := by
  refine ⟨fun {f g} s => ?_⟩
  have : HasLiftingProperty i (along C j) := familyTrivial matching C j hj i
    (show Mono i from inferInstance)
  have t : CommSq (transpose.symm g) i (along C j) (transpose.symm f) :=
    ⟨transpose.injective (by rw [vertical,horizontal,Equiv.apply_symm_apply,
      Equiv.apply_symm_apply,s.w])⟩
  refine ⟨⟨transpose t.lift,?_,?_⟩⟩
  · rw [← vertical,t.fac_right,Equiv.apply_symm_apply]
  · rw [← horizontal,t.fac_left,Equiv.apply_symm_apply]

theorem sectionFibration (matching : SegalDiagrams.Expected.matching.{u})
    (C : SSet.{u}) [C.Quasicategory] (i : A ⟶ B) [Mono i] :
    HomotopicalAlgebra.Fibration (restrictionMap C i) := by
  apply (modelCategoryQuillen.fibration_iff _).mpr
  intro _ _ _ hi
  simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨k⟩⟩ := hi
  exact sectionLift matching C i _ (anodyneExtensions.horn_ι k)

theorem sectionsKan (matching : SegalDiagrams.Expected.matching.{u})
    (C : SSet.{u}) [C.Quasicategory] (A : SSet.{u}) : (sections A C).KanComplex := by
  apply MotMappingCore.kanOfExtensions
  intro T U j hj f
  have : HasLiftingProperty (Limits.initial.to A) (along C j) :=
    familyTrivial matching C j hj _ (show Mono (Limits.initial.to A) from inferInstance)
  have s : CommSq (Limits.initial.to _) (Limits.initial.to A) (along C j)
      (transpose.symm f) := ⟨by subsingleton⟩
  exact ⟨transpose s.lift,by rw [← vertical,s.fac_right,Equiv.apply_symm_apply]⟩

namespace Triangle
open MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open MotMappingCore Mot.MappingUniversal MotMappingCore.Pointwise
open MotMappingCore.Pointwise.Comparison

variable (a : Relations.Arrow C) (z : Vertex C)

lemma endpoint (i : Fin 2) :
    SSet.const (X := T) (edge a) ≫ evalAt C 1 i.rev = SSet.const (C.δ i a) := by
  rw [← end_uncurry,edge,constName,uncurry_natural_left,name,uncurry_curry]
  ext m t
  change C.map (m.unop.const ⦋1⦌ i.rev).op a =
    C.map (m.unop.const ⦋0⦌ 0).op (C.map (SimplexCategory.δ i).op a)
  rw [← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp]
  fin_cases i <;> rfl

/-- A prescribed diagonal with a compatible family of factorizations on the boundary. -/
def Fills : Prop :=
  ∀ (n : ℕ) (q : Δ[n] ⟶ mappingSpace (start a) z) (t : (∂Δ[n] : SSet) ⟶ Tri C),
    t ≫ edgeRestriction C 2 = SSet.const (edge a) →
    t ≫ edgeRestriction C 1 = ∂Δ[n].ι ≫ q ≫ forgetEndpoints _ _ →
    ∃ u : Δ[n] ⟶ Tri C, ∂Δ[n].ι ≫ u = t ∧ u ≫ edgeRestriction C 2 = SSet.const (edge a) ∧
      u ≫ edgeRestriction C 1 = q ≫ forgetEndpoints _ _

def fixed : mappingSpace (start a) z ⟶ Arr C ⊗ Arr C :=
  ends (SSet.const (edge a)) (forgetEndpoints _ _)

def outer (C : SSet.{u}) := ends (edgeRestriction C 2) (edgeRestriction C 1)
abbrev factorizations := fiberProduct (fixed a z) (outer C)
abbrev diagonalMap : factorizations a z ⟶ mappingSpace (start a) z := first _ _
abbrev triangleMap : factorizations a z ⟶ Tri C := second _ _

lemma fixedFaces :
    triangleMap a z ≫ edgeRestriction C 2 = SSet.const (edge a) ∧
    triangleMap a z ≫ edgeRestriction C 1 = diagonalMap a z ≫ forgetEndpoints _ _ := by
  have w := (fiberProductSquare (fixed a z) (outer C)).w.symm
  exact ⟨(congrArg (· ≫ fst _ _) w).trans (comp_const (diagonalMap a z) (edge a)),
    congrArg (· ≫ snd _ _) w⟩

def packTriangle (q : T ⟶ mappingSpace (start a) z) (t : T ⟶ Tri C)
    (l : t ≫ edgeRestriction C 2 = SSet.const (edge a))
    (r : t ≫ edgeRestriction C 1 = q ≫ forgetEndpoints _ _) : T ⟶ factorizations a z :=
  pairOver q t (CartesianMonoidalCategory.hom_ext _ _ ((comp_const q _).trans l.symm) r.symm)

lemma trivialDiagonal (h : Fills a z) : Mot.Kan.Trivial (diagonalMap a z) := by
  apply (MotKan.boundary _).mp
  intro n
  refine ⟨fun {f g} sq => ?_⟩
  obtain ⟨u,e,l,r⟩ := h n g (f ≫ triangleMap a z)
    (by rw [Category.assoc,(fixedFaces a z).1,comp_const])
    (by rw [Category.assoc,(fixedFaces a z).2,← Category.assoc,sq.w,Category.assoc])
  exact ⟨⟨packTriangle a z g u l r,over_ext sq.w.symm e,rfl⟩⟩

def remaining : factorizations a z ⟶ mappingSpace (stop a) z :=
  restrictTo (triangleMap a z ≫ edgeRestriction C 0)
    (by rw [← (faceEnds _).2.2,(fixedFaces a z).1]; exact endpoint a 0)
    (by rw [← (faceEnds _).2.1,(fixedFaces a z).2,(mem _).2])

lemma trivialRemaining [C.Quasicategory] : Mot.Kan.Trivial (remaining a z) := by
  intro U V i hi
  have : Mono i := hi
  refine ⟨fun {f g} sq => ?_⟩
  obtain ⟨u,l,r,m⟩ := liftSpine i (SSet.const (edge a)) (g ≫ forgetEndpoints _ _)
    (f ≫ triangleMap a z) ((endpoint a 0).trans (mem g).1.symm)
    (by rw [Category.assoc,(fixedFaces a z).1,comp_const,comp_const])
    (by rw [Category.assoc,← Category.assoc i,← sq.w,Category.assoc]; rfl)
  let d := restrictTo (x := start a) (y := z) (u ≫ edgeRestriction C 1)
    (by rw [(faceEnds _).1,l]; exact endpoint a 1)
    (by rw [(faceEnds _).2.1,r,(mem _).2])
  have w : i ≫ d = f ≫ diagonalMap a z := by
    apply mapExt
    rw [Category.assoc,Category.assoc f,← (fixedFaces a z).2,← Category.assoc f,← m,Category.assoc]
    rfl
  refine ⟨⟨packTriangle a z d u l rfl,over_ext w m,mapExt ?_⟩⟩
  rw [Category.assoc]
  exact r

theorem orthogonal [C.Quasicategory] (h : Fills a z) : Relations.Orthogonal a z := by
  have : HasLiftingProperty (Limits.initial.to _) (remaining a z) :=
    trivialRemaining a z (Limits.initial.to (mappingSpace (stop a) z)) (by
      change Mono _; infer_instance)
  have s : CommSq (Limits.initial.to _) (Limits.initial.to _) (remaining a z)
      (𝟙 (mappingSpace (stop a) z)) := ⟨by subsingleton⟩
  have := mappingKan (start a) z
  have := mappingKan (stop a) z
  refine ⟨s.lift ≫ diagonalMap a z,⟨s.lift ≫ triangleMap a z,?_,?_,?_⟩,
    (MotKan.weakIso _).mpr ((MotKan.sectionIso _ (trivialRemaining a z) _ s.fac_right).comp
      (MotKan.trivialIso _ (trivialDiagonal a z h)))⟩
  · rw [Category.assoc,(fixedFaces a z).1,comp_const]
  · change (s.lift ≫ remaining a z) ≫ forgetEndpoints _ _ = _
    rw [s.fac_right,Category.id_comp]
  · rw [Category.assoc,(fixedFaces a z).2,Category.assoc]

lemma fillsOfGood [C.Quasicategory] (h : Good a) : Fills a z := by
  intro n q t l r
  have u : Good ((MotMappingCore.Pointwise.flip Δ[n] C 1).symm (SSet.const (edge a))) := by
    apply MotMappingCore.Pointwise.detect
    intro t
    rw [eval_flip,← SSet.const_comp,comp_const,edge,constName,uncurry_natural_left,name,
      uncurry_curry,show toUnit (𝟙_ SSet.{u}) = 𝟙 _ from
        SemiCartesianMonoidalCategory.toUnit_unique _ _,
      whiskerLeft_id,Category.id_comp,Iso.inv_hom_id_assoc,Equiv.apply_symm_apply]
    exact h
  obtain ⟨v,b,d,w⟩ := liftLeft ∂Δ[n].ι (SSet.const (edge a)) (q ≫ forgetEndpoints _ _) t
    ((endpoint a 1).trans (mem q).1.symm) u (by rw [l,comp_const]) r
  exact ⟨v,w,b,d⟩

end Triangle
open Strict MotMappingCore.Pointwise MonoidalClosed MonoidalCategory SSet.HomotopyCategory
attribute [local instance] uliftCategory


def isoPanel (F : WalkingIso.{u+1} ⥤ Diagrams.{u})
    (h : ∀ t k, ((F.obj t).obj k).KanComplex) :
    simplexIndex.{u}.op ⊗ coherentIso.{u+1} ⟶ Spaces.{u} where
  app m := ↾fun x => fromDiagram (n := m.unop)
    ((x.2 ⋙ F).prod' (indices x.1) ⋙ Functor.uncurry.obj (𝟭 Diagrams.{u})) (fun _ => h _ _)
  naturality := by
    intro m l f
    ext x
    change fromDiagram (n := l.unop)
      (((f.unop.toOrderHom.toFunctor ⋙ x.2) ⋙ F).prod'
        (indices (simplexIndex.op.map f.unop.op x.1)) ⋙ Functor.uncurry.obj (𝟭 Diagrams.{u}))
          (fun _ => h _ _) =
      CoherentSimplex.restrict f.unop (fromDiagram (n := m.unop)
        ((x.2 ⋙ F).prod' (indices x.1) ⋙ Functor.uncurry.obj (𝟭 Diagrams.{u})) (fun _ => h _ _))
    rw [fromDiagram_nat]
    congr 1
    rw [indices_nat]
    rfl

lemma panelEdge (F : WalkingIso.{u+1} ⥤ Diagrams.{u})
    (h : ∀ t k, ((F.obj t).obj k).KanComplex)
    (G : Fin 2 ⥤ Diagrams.{u}) (k : ∀ t j, ((G.obj t).obj j).KanComplex)
    (w : coherentIso.hom.edge ⋙ F = G) :
    (curry (isoPanel F h)).app _ coherentIso.hom.edge =
      SSet.yonedaEquiv (curry (cylinder G k)) := by
  subst G
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp,Equiv.symm_apply_apply]
  apply uncurry_injective
  rw [uncurry_natural_left,uncurry_curry,uncurry_curry]
  rfl

lemma goodShape (i : A ⟶ B) [IsIso i] (a : Relations.Arrow simplicialSpaces.{u})
    (ha : IsShape i a) : Good a := by
  obtain ⟨h,rfl⟩ := ha
  let E : weight A ≅ weight B :=
    ((Functor.whiskeringRight _ _ _).obj (CategoryTheory.Functor.const _)).mapIso (asIso i)
  let F := WalkingIso.fromIso.{u+1} E
  have k : ∀ t j, ((F.obj t).obj j).KanComplex := by
    intro t j
    induction t using WalkingIso.rec
    · exact h 0 j
    · exact h 1 j
  have w : coherentIso.hom.edge ⋙ F = ComposableArrows.mk₁ (weightMap i) :=
    (ComposableArrows.mk₁_hom (coherentIso.hom.edge ⋙ F)).symm
  rw [← panelEdge F k _ h w]
  apply good_map
  apply (good_iff coherentIso.hom).mpr
  exact ⟨homMk coherentIso.inv, by rw [homMk_comp_homMk coherentIso.homInvId,homMk_id],
    by rw [homMk_comp_homMk coherentIso.invHomId,homMk_id]⟩

lemma shortSpine (n : ℕ) (hn : n ≤ 1) : IsIso (Spine.chain.{u} n).ι := by
  let j : Δ[n] ⟶ (Spine.chain.{u} n).toSSet :=
    { app := fun _ => ↾fun x => ⟨x, by
        intro i k
        have e := ((stdSimplex.objEquiv x).toOrderHom i).isLt
        change _ < n + 1 at e
        omega⟩
      naturality := by intros; rfl }
  exact ⟨j,rfl,rfl⟩

lemma smallTests (s : Option ℕ → Relations.Arrow simplicialSpaces.{u}) (hs : IsTests s)
    (n : ℕ) (hn : n ≤ 1) (y : Vertex simplicialSpaces.{u}) :
    Triangle.Fills (s (some n)) y := by
  have : Spaces.{u}.Quasicategory := MotMappingCore.spaces.1
  have : simplicialSpaces.{u}.Quasicategory := MotMappingCore.exponentials.2 _ _
  have := shortSpine.{u} n hn
  exact Triangle.fillsOfGood _ _ (goodShape _ _ (hs.2 n))

theorem localityOfFillers
    (complete : ∀ (a : Relations.Arrow simplicialSpaces.{u}), IsShape endpointInclusion a →
      ∀ (C : SSet.{u}) [C.Quasicategory] (y : Vertex simplicialSpaces.{u}),
      IsGamma C y → Triangle.Fills a y)
    (segal : ∀ (n : ℕ), 2 ≤ n → ∀ (a : Relations.Arrow simplicialSpaces.{u}),
      IsShape (Spine.chain n).ι a →
      ∀ (C : SSet.{u}) [C.Quasicategory] (y : Vertex simplicialSpaces.{u}),
      IsGamma C y → Triangle.Fills a y) :
    Expected.locality.{u} := by
  intro s hs C hC y hy a ha
  have : Spaces.{u}.Quasicategory := MotMappingCore.spaces.1
  have : simplicialSpaces.{u}.Quasicategory := MotMappingCore.exponentials.2 _ _
  apply Triangle.orthogonal
  obtain ⟨k,rfl⟩ := ha
  cases k with
  | none => exact complete _ hs.1 C y hy
  | some n =>
    by_cases hn : n ≤ 1
    · exact smallTests s hs n hn y
    · exact segal n (by omega) _ (hs.2 n) C y hy


namespace Extension
open MotMappingEnriched SimplexCategory

variable {n : ℕ} {W : SSet.{u}}


variable {Y : Diagrams.{u}}

def lower (i : Fin (n+1)) : ⦋n+1⦌ ⟶ ⦋n+1⦌ := σ i ≫ δ i.succ

lemma lower_eq (i : Fin (n+1)) (k : Fin (n+2)) (h : k ≤ i.castSucc) :
    (lower i).toOrderHom k = k := by
  simp only [lower, σ, δ, mkHom, comp_toOrderHom, Hom.toOrderHom_mk, OrderHom.comp_coe,
    Function.comp_apply, Fin.predAboveOrderHom_coe, Fin.predAbove_of_le_castSucc i k h]
  change i.succ.succAbove (k.castPred (by exact ne_of_lt (lt_of_le_of_lt h (Fin.castSucc_lt_last i)))) = k
  erw [Fin.succAbove_of_castSucc_lt,Fin.castSucc_castPred]
  exact Fin.castSucc_lt_succ_iff.mpr h

lemma absorbs (i j : Fin (n+1)) (h : j < i) :
    lower j ≫ lower i ≫ lower j = lower i ≫ lower j := by
  obtain ⟨g,w⟩ := eq_σ_comp_of_not_injective' (lower i ≫ lower j) j (by
    change (lower j).toOrderHom ((lower i).toOrderHom j.castSucc) =
      (lower j).toOrderHom ((lower i).toOrderHom j.succ)
    rw [lower_eq i j.castSucc (by simp; exact h.le),lower_eq i j.succ (by change j.val + 1 ≤ i.val; exact h)]
    simp [lower,σ])
  rw [w]
  simp [lower,δ_comp_σ_succ_assoc]

lemma project (s : Finset (Fin (n+1))) :
    ∃ p : ⦋n+1⦌ ⟶ ⦋n+1⦌, (∀ i ∈ s, lower i ≫ p = p) ∧
      (∀ (Z : SSet.{u}) (x : Z _⦋n+1⦌), (∀ i ∈ s, Z.map (lower i).op x = x) →
        Z.map p.op x = x) := by
  induction s using Finset.induction_on_max with
  | empty => exact ⟨𝟙 _,by simp,by simp⟩
  | insert i s hi ih =>
    obtain ⟨p,e,f⟩ := ih
    refine ⟨lower i ≫ p,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · simp [lower,δ_comp_σ_succ_assoc]
      calc
        _ = lower j ≫ lower i ≫ lower j ≫ p := by rw [e j hj]
        _ = _ := by rw [← Category.assoc (lower i),← Category.assoc,absorbs _ _ (hi j hj),
          Category.assoc,e j hj]
    · intro Z x hx
      rw [op_comp,Functor.map_comp,ConcreteCategory.comp_apply,
        f Z x (fun j hj => hx j (Finset.mem_insert_of_mem hj)),hx i (by simp)]

def fixed (Y : Diagrams.{u}) (s : Set (Fin (n+1))) :
    (Y.obj (op ⦋n+1⦌)).Subcomplex where
  obj m := {x | ∀ i ∉ s, (Y.map (lower i).op).app m x = x}
  map := by
    intro m l a x h i hi
    rw [NatTrans.naturality_apply,h i hi]

lemma fixed_inter (Y : Diagrams.{u}) (s t : Set (Fin (n+1))) :
    fixed Y (s ∩ t) = fixed Y s ⊓ fixed Y t := by
  ext m x
  change (∀ i ∉ s ∩ t, _) ↔ (∀ i ∉ s, _) ∧ (∀ i ∉ t, _)
  simp only [Set.mem_inter_iff]
  grind


lemma covered_of_retract (D P : W.Subcomplex) (h : anodyneExtensions D.ι)
    (r : W ⟶ W) (hr : ∀ m x, r.app m x ∈ P.obj m)
    (hd : ∀ m x, x ∈ D.obj m → r.app m x ∈ D.obj m)
    (hp : ∀ m x, x ∈ P.obj m → r.app m x = x) :
    Faces.Covered D P := by
  let a : W ⟶ P.toSSet := Subcomplex.lift r (by
    rintro m _ ⟨x,rfl⟩; exact hr m x)
  let b : D.toSSet ⟶ (D ⊓ P).toSSet := Subcomplex.lift (D.ι ≫ r) (by
    rintro m _ ⟨x,rfl⟩; exact ⟨hd m _ x.property,hr m _⟩)
  have e : P.ι ≫ a = 𝟙 _ := by
    ext m x; apply Subtype.ext; exact hp m _ x.property
  let l := Subcomplex.homOfLE (show D ⊓ P ≤ D from inf_le_left)
  have k : l ≫ b = 𝟙 _ := by
    ext m x; apply Subtype.ext; exact hp m _ x.property.2
  refine ⟨inf_le_right,?_⟩
  intro X Z p hp'
  have := h p hp'
  refine ⟨fun {f g} sq => ?_⟩
  let j := Subcomplex.homOfLE (show D ⊓ P ≤ P from inf_le_right)
  have q : CommSq (b ≫ f) D.ι p (a ≫ g) := by
    constructor
    rw [Category.assoc,sq.w,← Category.assoc]
    rfl
  refine ⟨⟨P.ι ≫ q.lift,?_,?_⟩⟩
  · change j ≫ P.ι ≫ q.lift = f
    rw [← Category.assoc,show j ≫ P.ι = l ≫ D.ι from rfl,Category.assoc,q.fac_left,
      ← Category.assoc,k,Category.id_comp]
  · rw [Category.assoc,q.fac_right,← Category.assoc,e,Category.id_comp]

lemma covered (D : Domain Y) (s : Set (Fin (n+1)))
    (h : anodyneExtensions (D.part ⦋n+1⦌).ι) :
    Faces.Covered (D.part ⦋n+1⦌) (fixed Y s) := by
  classical
  obtain ⟨p,e,f⟩ := project.{u} (sᶜ.toFinset)
  apply covered_of_retract _ _ h (Y.map p.op)
  · intro m x i hi
    rw [← ConcreteCategory.comp_apply,← NatTrans.comp_app,← Functor.map_comp,
      ← op_comp,e i (by simpa)]
  · exact fun _ _ hx => D.stable p hx
  · intro m x hx
    exact f (Y ⋙ (evaluation _ _).obj m) x (fun i hi => hx i (by simpa using hi))

def latching (Y : Diagrams.{u}) (d : ℕ) : (Y.obj (op ⦋d⦌)).Subcomplex :=
  match d with
  | 0 => ⊥
  | n+1 => (Finset.univ.image (fun i : Fin (n+1) => ({i}ᶜ : Set (Fin (n+1))))).sup (fixed Y)

lemma relative (D : Domain Y) (d : ℕ) (h : anodyneExtensions (D.part ⦋d⦌).ι) :
    anodyneExtensions (D.part ⦋d⦌ ⊔ latching Y d).ι := by
  cases d with
  | zero => rw [latching,sup_bot_eq]; exact h
  | succ n =>
    apply Faces.relative _ (fixed Y) (fixed_inter Y) _ _ h
    exact fun _ _ _ _ => covered D _ h


lemma latch_iff {m : SimplexCategoryᵒᵖ} (x : (Y.obj (op ⦋n+1⦌)).obj m) :
    x ∈ (latching Y (n+1)).obj m ↔ ∃ i : Fin (n+1), (Y.map (lower i).op).app m x = x := by
  simp only [latching, Finset.sup_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion,
    Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s,⟨i,rfl⟩,hi⟩
    exact ⟨i,hi i (by simp)⟩
  · rintro ⟨i,h⟩
    refine ⟨{i}ᶜ,⟨i,rfl⟩,?_⟩
    intro j hj
    simp at hj
    subst j
    exact h

open Limits
variable {Z : Diagrams.{u}} {k l d : SimplexCategory}

structure Stage (Y Z : Diagrams.{u}) (n : ℕ) where
  app (k : SimplexCategory) : k.len < n → (Y.obj (op k) ⟶ Z.obj (op k))
  nat {k l : SimplexCategory} (f : k ⟶ l) (hk : k.len < n) (hl : l.len < n) :
    Y.map f.op ≫ app k hk = app l hl ≫ Z.map f.op

def SmallImage (n : ℕ) (f : k ⟶ l) := (image f).len < n

attribute [local instance] isSplitEpi_of_epi
lemma smallFac (a : k ⟶ d) (b : d ⟶ l) (hd : d.len < n) :
    SmallImage n (a ≫ b) := by
  let e := section_ (factorThruImage (a ≫ b))
  have eq : (e ≫ a) ≫ b = image.ι (a ≫ b) := by
    rw [Category.assoc]; exact (congrArg (e ≫ ·) (image.fac (a ≫ b)).symm).trans (by rw [← Category.assoc,show e ≫ _ = 𝟙 _ from IsSplitEpi.id _,Category.id_comp])
  have : Mono (e ≫ a) := mono_of_mono_fac eq
  exact lt_of_le_of_lt (len_le_of_mono (e ≫ a)) hd

namespace Stage
variable (P : Stage Y Z n)

def through (f : k ⟶ l) (h : SmallImage n f) : Y.obj (op l) ⟶ Z.obj (op k) :=
  Y.map (image.ι f).op ≫ P.app _ h ≫ Z.map (factorThruImage f).op

lemma fac (a : k ⟶ d) (b : d ⟶ l) (hd : d.len < n) :
    P.through (a ≫ b) (smallFac a b hd) = Y.map b.op ≫ P.app d hd ≫ Z.map a.op := by
  have hi : (image a).len < n := lt_of_le_of_lt (len_le_of_mono (image.ι a)) hd
  have w : image.ι a ≫ b = (section_ (factorThruImage a) ≫ factorThruImage (a ≫ b)) ≫
      image.ι (a ≫ b) := by
    rw [Category.assoc,image.fac,← Category.assoc]; congr 1
    exact ((congrArg (section_ (factorThruImage a) ≫ ·) (image.fac a).symm).trans (by rw [← Category.assoc,IsSplitEpi.id,Category.id_comp])).symm
  let c := section_ (factorThruImage a) ≫ factorThruImage (a ≫ b)
  have hc : factorThruImage a ≫ c = factorThruImage (a ≫ b) := by
    rw [← cancel_mono (image.ι (a ≫ b)),Category.assoc,← show image.ι a ≫ b = c ≫ _ from w,
      ← Category.assoc,image.fac,image.fac]
  have hh := smallFac a b hd
  unfold through
  rw [← hc,op_comp,Functor.map_comp,← Category.assoc (P.app _ hh),← P.nat c hi hh,
    ← Category.assoc,← Category.assoc,← Functor.map_comp,← op_comp,← show image.ι a ≫ b = c ≫ _ from w,
    op_comp,Functor.map_comp,Category.assoc,Category.assoc,← Category.assoc (Y.map (image.ι a).op),P.nat (image.ι a) hi hd,
    Category.assoc,← Functor.map_comp,← op_comp,image.fac]

lemma congrThrough {a b : k ⟶ l} {ha : SmallImage n a} {hb : SmallImage n b} (w : a = b) :
    P.through a ha = P.through b hb := by subst b; rfl

lemma pre (a : k ⟶ d) (b : d ⟶ l) (hb : SmallImage n b) (h : SmallImage n (a ≫ b)) :
    P.through (a ≫ b) h = P.through b hb ≫ Z.map a.op := by
  have w : (a ≫ factorThruImage b) ≫ image.ι b = a ≫ b := by simp
  have e := P.fac (a ≫ factorThruImage b) (image.ι b) hb
  refine (P.congrThrough (hb := _) w.symm).trans (e.trans ?_)
  rw [through,op_comp,Functor.map_comp,Category.assoc,Category.assoc]

lemma post (a : k ⟶ d) (b : d ⟶ l) (ha : SmallImage n a) (h : SmallImage n (a ≫ b)) :
    P.through (a ≫ b) h = Y.map b.op ≫ P.through a ha := by
  have w : factorThruImage a ≫ image.ι a ≫ b = a ≫ b := by simp
  have e := P.fac (factorThruImage a) (image.ι a ≫ b) ha
  refine (P.congrThrough (hb := _) w.symm).trans (e.trans ?_)
  rw [through,op_comp,Functor.map_comp,Category.assoc]

lemma smallSource (a : k ⟶ l) (h : k.len < n) : SmallImage n a :=
  lt_of_le_of_lt (len_le_of_epi (factorThruImage a)) h

lemma smallTarget (a : k ⟶ l) (h : l.len < n) : SmallImage n a :=
  lt_of_le_of_lt (len_le_of_mono (image.ι a)) h

lemma source (a : k ⟶ l) (h : k.len < n) :
    P.through a (smallSource a h) = Y.map a.op ≫ P.app k h := by
  simpa using P.fac (𝟙 k) a h

lemma target (a : k ⟶ l) (h : l.len < n) :
    P.through a (smallTarget a h) = P.app l h ≫ Z.map a.op := by
  simpa using P.fac a (𝟙 l) h

lemma smallPre (a : k ⟶ d) (b : d ⟶ l) (hb : SmallImage n b) : SmallImage n (a ≫ b) := by
  simpa using smallFac (a ≫ factorThruImage b) (image.ι b) hb

lemma smallPost (a : k ⟶ d) (b : d ⟶ l) (ha : SmallImage n a) : SmallImage n (a ≫ b) := by
  simpa using smallFac (factorThruImage a) (image.ι a ≫ b) ha


lemma smallLower (i : Fin (n+1)) : SmallImage (n+1) (lower i) :=
  smallFac (σ i) (δ i.succ) (Nat.lt_succ_self n)

lemma compare {m : SimplexCategoryᵒᵖ} (x : (Y.obj (op k)).obj m)
    (a b : k ⟶ k) (ha : SmallImage n a) (hb : SmallImage n b)
    (fa : (Y.map a.op).app m x = x) (fb : (Y.map b.op).app m x = x)
    (w : a ≫ b ≫ a = b ≫ a) :
    (P.through a ha).app m x = (P.through b hb).app m x := by
  have hab := smallPost b a hb
  have e := P.congrThrough (ha := smallPost a (b ≫ a) ha) (hb := hab) w
  rw [P.post _ _ ha,P.post _ _ hb,op_comp,Functor.map_comp] at e
  have eq := ConcreteCategory.congr_hom (NatTrans.congr_app e m) x
  simp only [NatTrans.comp_app,ConcreteCategory.comp_apply,fa,fb] at eq
  exact eq

lemma uniqueFixed {m : SimplexCategoryᵒᵖ} (P : Stage Y Z (n+1))
    (x : (Y.obj (op ⦋n+1⦌)).obj m) (i j : Fin (n+1))
    (hi : (Y.map (lower i).op).app m x = x) (hj : (Y.map (lower j).op).app m x = x) :
    (P.through (lower i) (smallLower i)).app m x =
      (P.through (lower j) (smallLower j)).app m x := by
  rcases lt_trichotomy i j with h|rfl|h
  · exact P.compare x _ _ _ _ hi hj (absorbs _ _ h)
  · rfl
  · exact (P.compare x _ _ _ _ hj hi (absorbs _ _ h)).symm

lemma relation (a : k ⟶ d) (b : d ⟶ l) (ha : SmallImage n a) (hb : SmallImage n b) :
    Y.map b.op ≫ P.through a ha = P.through b hb ≫ Z.map a.op :=
  (P.post a b ha (smallPre a b hb)).symm.trans (P.pre a b hb _)

end Stage

structure Data (D : Domain Y) (Z : Diagrams.{u}) where
  app (k : SimplexCategory) : (D.part k).toSSet ⟶ Z.obj (op k)
  nat {k l : SimplexCategory} (f : k ⟶ l) {m : SimplexCategoryᵒᵖ}
    (x : (D.part l).toSSet.obj m) :
      (app k).app m ⟨_,D.stable f x.property⟩ = (Z.map f.op).app m ((app l).app m x)

variable {D : Domain Y} (g : Data D Z)
structure Partial (g : Data D Z) (n : ℕ) extends Stage Y Z n where
  agree (k : SimplexCategory) (h : k.len < n) : (D.part k).ι ≫ app k h = g.app k

namespace Partial
open Stage
variable {g} (P : Partial g n)
lemma onDomain (a : k ⟶ l) (h : SmallImage n a) {m : SimplexCategoryᵒᵖ}
    (x : (D.part l).toSSet.obj m) :
    (P.through a h).app m x.val = (Z.map a.op).app m ((g.app l).app m x) := by
  let y := (⟨_,D.stable (image.ι a) x.property⟩ : (D.part (image a)).toSSet.obj m)
  have w := ConcreteCategory.congr_hom (NatTrans.congr_app (P.agree (image a) h) m) y
  change (P.app _ h).app m ((Y.map (image.ι a).op).app m x.val) = _ at w
  unfold through
  simp only [NatTrans.comp_app,ConcreteCategory.comp_apply,w]
  unfold y
  rw [g.nat,← ConcreteCategory.comp_apply,← NatTrans.comp_app,← Functor.map_comp,← op_comp,image.fac]


lemma failsMono (a : ⦋n⦌ ⟶ k) (ha : SmallImage n a) :
    ¬ Function.Injective a.toOrderHom := by
  rw [← SimplexCategory.mono_iff_injective]
  intro h
  have : Mono (factorThruImage a) := mono_of_mono_fac (image.fac a)
  exact Nat.not_le_of_lt ha (len_le_of_mono (factorThruImage a))

lemma delete (a : ⦋n+1⦌ ⟶ k) (ha : SmallImage (n+1) a) :
    ∃ i : Fin (n+1), lower i ≫ a = a := by
  obtain ⟨i,b,w⟩ := eq_σ_comp_of_not_injective a (failsMono a ha)
  exact ⟨i,by rw [w]; simp [lower,δ_comp_σ_succ_assoc]⟩

lemma noZero (a : ⦋0⦌ ⟶ k) (ha : SmallImage 0 a) : False :=
  Nat.not_lt_zero _ ha

variable {m : SimplexCategoryᵒᵖ}

lemma hit (a : ⦋n⦌ ⟶ k) (ha : SmallImage n a) (x : (Y.obj (op k)).obj m) :
    (Y.map a.op).app m x ∈ (latching Y n).obj m := by
  cases n with
  | zero => exact (noZero a ha).elim
  | succ n =>
    obtain ⟨i,w⟩ := delete a ha
    exact (latch_iff _).mpr ⟨i,by
      rw [← ConcreteCategory.comp_apply,← NatTrans.comp_app,← Functor.map_comp,← op_comp,w]⟩

def Value (x : (Y.obj (op ⦋n⦌)).obj m) (v : (Z.obj (op ⦋n⦌)).obj m) : Prop :=
  (∃ h, (g.app ⦋n⦌).app m ⟨x,h⟩ = v) ∨
  ∃ (a : ⦋n⦌ ⟶ ⦋n⦌) (ha : SmallImage n a), (Y.map a.op).app m x = x ∧
    (P.through a ha).app m x = v

abbrev patch (D : Domain Y) (n : ℕ) := D.part ⦋n⦌ ⊔ latching Y n

lemma existsValue (x : (patch D n).toSSet.obj m) : ∃ v, P.Value x.val v := by
  rcases (show x.val ∈ (D.part ⦋n⦌).obj m ∨ x.val ∈ (latching Y n).obj m from x.property)
    with h | h
  · exact ⟨_,Or.inl ⟨h,rfl⟩⟩
  cases n with
  | zero => exact False.elim h
  | succ n =>
    obtain ⟨i,hi⟩ := (latch_iff _).mp h
    exact ⟨_,Or.inr ⟨_,smallLower i,hi,rfl⟩⟩

lemma domainFixed (x : (D.part ⦋n⦌).toSSet.obj m)
    (a : ⦋n⦌ ⟶ ⦋n⦌) (ha : SmallImage n a) (e : (Y.map a.op).app m x.val = x.val) :
    (P.through a ha).app m x.val = (g.app ⦋n⦌).app m x := by
  rw [P.onDomain a ha x,← g.nat]
  exact congrArg _ (Subtype.ext e)

lemma reduceFixed (P : Partial g (n+1)) (x : (Y.obj (op ⦋n+1⦌)).obj m)
    (a : ⦋n+1⦌ ⟶ ⦋n+1⦌) (ha : SmallImage (n+1) a) (e : (Y.map a.op).app m x = x) :
    ∃ i : Fin (n+1), (Y.map (lower i).op).app m x = x ∧
      (P.through (lower i) (smallLower i)).app m x = (P.through a ha).app m x := by
  obtain ⟨i,w⟩ := delete a ha
  refine ⟨i,?_,?_⟩
  · exact (congrArg ((Y.map (lower i).op).app m) e.symm).trans (by
      rw [← ConcreteCategory.comp_apply,← NatTrans.comp_app,← Functor.map_comp,← op_comp,w,e])
  · have eq := P.congrThrough (ha := smallPre _ _ ha) (hb := ha) w
    rw [P.post _ _ (smallLower i)] at eq
    simpa only [NatTrans.comp_app,ConcreteCategory.comp_apply,e] using
      ConcreteCategory.congr_hom (NatTrans.congr_app eq m) x

lemma unique {x : (Y.obj (op ⦋n⦌)).obj m} {v w : (Z.obj (op ⦋n⦌)).obj m}
    (h : P.Value x v) (k : P.Value x w) : v = w := by
  rcases h with ⟨h,rfl⟩|⟨a,ha,e,rfl⟩ <;> rcases k with ⟨k,rfl⟩|⟨b,hb,f,rfl⟩
  · rfl
  · exact (P.domainFixed ⟨x,h⟩ b hb f).symm
  · exact P.domainFixed ⟨x,k⟩ a ha e
  cases n with
  | zero => exact (noZero a ha).elim
  | succ n =>
    obtain ⟨i,hi,u⟩ := P.reduceFixed x a ha e
    obtain ⟨j,hj,v⟩ := P.reduceFixed x b hb f
    exact u.symm.trans ((P.uniqueFixed x i j hi hj).trans v)


def prescribed : (patch D n).toSSet ⟶ Z.obj (op ⦋n⦌) where
  app m := ↾fun x => (P.existsValue x).choose
  naturality := by
    intro m l b
    ext x
    apply P.unique (P.existsValue _).choose_spec
    change P.Value ((Y.obj (op ⦋n⦌)).map b x.val)
      ((Z.obj (op ⦋n⦌)).map b (P.existsValue x).choose)
    rcases (P.existsValue x).choose_spec with ⟨h,w⟩|⟨a,ha,e,w⟩
    · exact Or.inl ⟨(D.part _).map b h,by rw [← w]; exact NatTrans.naturality_apply (g.app ⦋n⦌) b ⟨x.val,h⟩⟩
    · exact Or.inr ⟨a,ha,by rw [NatTrans.naturality_apply,e],by rw [NatTrans.naturality_apply,w]⟩

lemma incoming (a : k ⟶ ⦋n⦌) (ha : SmallImage n a) :
    P.prescribed ≫ Z.map a.op = (patch D n).ι ≫ P.through a ha := by
  ext m x
  change (Z.map a.op).app m (P.existsValue x).choose = (P.through a ha).app m x.val
  rcases (P.existsValue x).choose_spec with ⟨h,w⟩|⟨b,hb,e,w⟩
  · rw [← w]; exact (P.onDomain a ha ⟨_,h⟩).symm
  · rw [← w,← ConcreteCategory.comp_apply,← NatTrans.comp_app,← P.relation a b ha hb,
      NatTrans.comp_app,ConcreteCategory.comp_apply,e]

lemma outgoing (a : ⦋n⦌ ⟶ k) (ha : SmallImage n a) (x : (Y.obj (op k)).obj m) :
    P.prescribed.app m ⟨_,Or.inr (hit a ha x)⟩ = (P.through a ha).app m x := by
  apply P.unique (P.existsValue _).choose_spec
  cases n with
  | zero => exact (noZero a ha).elim
  | succ n =>
    obtain ⟨i,w⟩ := delete a ha
    refine Or.inr ⟨_,smallLower i,?_,?_⟩
    · rw [← ConcreteCategory.comp_apply,← NatTrans.comp_app,← Functor.map_comp,← op_comp,w]
    · rw [← ConcreteCategory.comp_apply,← NatTrans.comp_app,← P.post _ _ _ (smallPre _ _ ha),
        P.congrThrough (hb := ha) w]

lemma smallBoundary {k : SimplexCategory} (x : (∂Δ[n] : SSet.{u}).obj (op k)) :
    SmallImage n (stdSimplex.objEquiv x.val) := by
  let a := stdSimplex.objEquiv x.val
  have h : ¬ Epi a := by rw [SimplexCategory.epi_iff_surjective]; exact x.property
  apply len_lt_of_mono (image.ι a)
  intro w
  have := (isIso_iff_of_mono (image.ι a)).mpr (congrArg SimplexCategory.len w.symm)
  apply h
  have e : Epi (factorThruImage a ≫ image.ι a) := inferInstance
  rwa [image.fac] at e

variable {C : SSet.{u}} {g : Data D (gamma.obj C)}
def matchingMap (P : Partial g n) : (∂Δ[n] : SSet) ⟶ families C (Y.obj (op ⦋n⦌)) where
  app m := ↾fun x => P.through (stdSimplex.objEquiv x.val) (smallBoundary x)
  naturality := by
    intro m l a
    ext x : 3
    exact P.pre a.unop (stdSimplex.objEquiv x.val) (smallBoundary x)
      (smallPre _ _ (smallBoundary x))

def atLevel (C : SSet.{u}) (f : W ⟶ (gamma.obj C).obj (op ⦋n⦌)) :
    Δ[n] ⟶ families C W where
  app m := ↾fun x => f ≫ (gamma.obj C).map (stdSimplex.objEquiv x).op
  naturality := by
    intro m l a
    ext x : 3
    change f ≫ (gamma.obj C).map (a.unop ≫ stdSimplex.objEquiv x).op = _
    rw [op_comp,Functor.map_comp,← Category.assoc]
    rfl

lemma matchingSquare (P : Partial g n) :
    CommSq P.matchingMap ∂Δ[n].ι (along C (patch D n).ι) (atLevel C P.prescribed) := by
  constructor
  ext m x : 4
  exact (P.incoming _ (smallBoundary x)).symm

lemma smallOfNotEpi (a : k ⟶ ⦋n⦌) (h : ¬ Epi a) : SmallImage n a := by
  apply len_lt_of_mono (image.ι a)
  intro w
  have := (isIso_iff_of_mono (image.ι a)).mpr (congrArg SimplexCategory.len w.symm)
  have e : Epi (factorThruImage a ≫ image.ι a) := inferInstance
  rw [image.fac] at e
  exact h e

lemma liftLevel [C.Quasicategory] (matching : SegalDiagrams.Expected.matching.{u})
    (P : Partial g n) (h : anodyneExtensions (D.part ⦋n⦌).ι) :
    ∃ f : Y.obj (op ⦋n⦌) ⟶ (gamma.obj C).obj (op ⦋n⦌),
      (patch D n).ι ≫ f = P.prescribed ∧
      ∀ {k : SimplexCategory} (a : k ⟶ ⦋n⦌) (ha : SmallImage n a),
        f ≫ (gamma.obj C).map a.op = P.through a ha := by
  have : HasLiftingProperty ∂Δ[n].ι (along C (patch D n).ι) :=
    familyTrivial matching C _ (relative D n h) _ (show Mono _ from inferInstance)
  let q := P.matchingSquare
  let z : (Δ[n] : SSet.{u}) _⦋n⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)
  refine ⟨q.lift.app _ z,?_,?_⟩
  · have e := ConcreteCategory.congr_hom (NatTrans.congr_app q.fac_right _) z
    change (patch D n).ι ≫ q.lift.app _ z = P.prescribed ≫ (gamma.obj C).map (𝟙 (op ⦋n⦌)) at e
    rw [CategoryTheory.Functor.map_id,Category.comp_id] at e
    exact e
  · intro k a ha
    have hna : ¬ Epi a := by
      intro hh
      have : Epi (image.ι a) := epi_of_epi_fac (image.fac a)
      exact Nat.not_le_of_lt ha (len_le_of_epi (image.ι a))
    let x : (∂Δ[n] : SSet.{u}).obj (op k) :=
      ⟨stdSimplex.objEquiv.symm a, by rw [SimplexCategory.epi_iff_surjective] at hna; exact hna⟩
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app q.fac_left _) x
    have w : Δ[n].map a.op z = x.val := by
      apply stdSimplex.objEquiv.injective
      change a ≫ 𝟙 _ = a
      exact Category.comp_id a
    change q.lift.app (op k) x.val = P.through a ha at e
    have v := NatTrans.naturality_apply q.lift a.op z
    rw [w,e] at v
    exact v.symm


section
variable (P : Partial g n) (f : Y.obj (op ⦋n⦌) ⟶ (gamma.obj C).obj (op ⦋n⦌))

lemma outgoingEq (hf : (patch D n).ι ≫ f = P.prescribed)
    (a : ⦋n⦌ ⟶ k) (ha : SmallImage n a) :
    Y.map a.op ≫ f = P.through a ha := by
  ext m x
  have e := P.outgoing a ha (m := m) x
  rw [← hf] at e
  exact e

def nextApp (k : SimplexCategory) (hk : k.len < n+1) :
    Y.obj (op k) ⟶ (gamma.obj C).obj (op k) := by
  by_cases h : k.len < n
  · exact P.app k h
  · have w : k = ⦋n⦌ := SimplexCategory.ext (by change k.len = n; omega)
    subst k
    exact f

lemma next_old (k : SimplexCategory) (hk : k.len < n) :
    P.nextApp f k (Nat.lt_succ_of_lt hk) = P.app k hk := by
  unfold nextApp
  rw [dite_eq_left hk]

lemma next_new : P.nextApp f ⦋n⦌ (Nat.lt_succ_self n) = f := by
  unfold nextApp
  rw [dite_eq_right (Nat.lt_irrefl n)]

lemma nextNat (hf : (patch D n).ι ≫ f = P.prescribed)
    (w : ∀ {k : SimplexCategory} (a : k ⟶ ⦋n⦌) (ha : SmallImage n a),
      f ≫ (gamma.obj C).map a.op = P.through a ha)
    (a : k ⟶ l) (hk : k.len < n+1) (hl : l.len < n+1) :
    Y.map a.op ≫ P.nextApp f k hk = P.nextApp f l hl ≫ (gamma.obj C).map a.op := by
  by_cases h : k.len < n
  · rw [next_old _ _ _ h]
    by_cases e : l.len < n
    · rw [next_old _ _ _ e,P.nat]
    have u : l = ⦋n⦌ := SimplexCategory.ext (by change l.len = n; omega)
    subst l
    rw [next_new,w a (smallSource a h),P.source a h]
  have u : k = ⦋n⦌ := SimplexCategory.ext (by change k.len = n; omega)
  subst k
  rw [next_new]
  by_cases e : l.len < n
  · rw [next_old _ _ _ e,P.outgoingEq f hf a (smallTarget a e),P.target a e]
  have v : l = ⦋n⦌ := SimplexCategory.ext (by change l.len = n; omega)
  subst l
  rw [next_new]
  by_cases t : Epi a
  · rw [eq_id_of_epi a]; simp
  have b := smallOfNotEpi a t
  rw [P.outgoingEq f hf a b,w a b]

theorem advance [C.Quasicategory] (matching : SegalDiagrams.Expected.matching.{u})
    (h : anodyneExtensions (D.part ⦋n⦌).ι) :
    ∃ Q : Partial g (n+1), ∀ k hk, Q.app k (Nat.lt_succ_of_lt hk) = P.app k hk := by
  obtain ⟨v,hv,w⟩ := P.liftLevel matching h
  refine ⟨⟨⟨P.nextApp v,fun a => P.nextNat v hv w a⟩,?_⟩,P.next_old v⟩
  intro k hk
  change (D.part k).ι ≫ P.nextApp v k hk = _
  by_cases e : k.len < n
  · rw [next_old _ _ _ e,P.agree]
  have u : k = ⦋n⦌ := SimplexCategory.ext (by change k.len = n; omega)
  subst k
  rw [next_new]
  ext m x
  let y : (patch D n).toSSet.obj m := ⟨x.val,Or.inl x.property⟩
  have eq := ConcreteCategory.congr_hom (NatTrans.congr_app hv m) y
  exact eq.trans (P.unique (P.existsValue y).choose_spec (Or.inl ⟨x.property,rfl⟩))

end
end Partial
section
variable {C : SSet.{u}} [C.Quasicategory]
    (matching : SegalDiagrams.Expected.matching.{u})
    (h : ∀ n, anodyneExtensions (D.part ⦋n⦌).ι)
    (g : Data D (gamma.obj C))

include matching h in
lemma tower : ∃ F : ∀ n, Partial g n,
    ∀ n k hk, (F (n+1)).app k (Nat.lt_succ_of_lt hk) = (F n).app k hk := by
  let start : Partial g 0 :=
    ⟨⟨fun k hk => (Nat.not_lt_zero _ hk).elim,fun _ hk => (Nat.not_lt_zero _ hk).elim⟩,
      fun k hk => (Nat.not_lt_zero _ hk).elim⟩
  let next (n : ℕ) (P : Partial g n) := (P.advance matching (h n)).choose
  let F : ∀ n, Partial g n := Nat.rec start next
  exact ⟨F,fun n => ((F n).advance matching (h n)).choose_spec⟩

include matching h in
/-- Boundary matching suffices for extension against *all* columnwise anodyne
subdiagrams. The degree induction uses the relative latching subcomplex. -/
theorem extend : ∃ f : Y ⟶ gamma.obj C, ∀ k, (D.part k).ι ≫ f.app (op k) = g.app k := by
  obtain ⟨F,e⟩ := tower matching h g
  have stable (k : SimplexCategory) (n : ℕ) (hn : k.len < n) :
      (F (k.len+1)).app k (Nat.lt_succ_self _) = (F n).app k hn := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ m hm ih => exact ih.trans (e m k hm).symm
  refine ⟨⟨fun k => (F (k.unop.len+1)).app k.unop (Nat.lt_succ_self _),?_⟩,fun k =>
    (F (k.len+1)).agree k _⟩
  intro k l a
  let N := max k.unop.len l.unop.len + 1
  rw [stable k.unop N (by unfold N; omega),stable l.unop N (by unfold N; omega)]
  exact (F N).nat a.unop _ _

end

open MorphismProperty in
lemma monoOfAnodyne : anodyneExtensions.{u} ≤ monomorphisms SSet := by
  rw [anodyneExtensions_eq_retracts_transfiniteCompositions, retracts_le_iff,
    transfiniteCompositions_le_iff, pushouts_le_iff, coproducts_le_iff]
  exact modelCategoryQuillen.J_le_monomorphisms

variable {X : Diagrams.{u}}

abbrev imageDomain (i : X ⟶ Y) : Domain Y where
  part k := Subcomplex.range (i.app (op k))
  stable := by
    rintro k l a m _ ⟨x,rfl⟩
    exact ⟨(X.map a.op).app m x,ConcreteCategory.congr_hom
      (NatTrans.congr_app (i.naturality a.op) m) x⟩

def imageData (i : X ⟶ Y) [∀ k, Mono (i.app k)] (f : X ⟶ Z) : Data (imageDomain i) Z where
  app k := inv (Subcomplex.toRange (i.app (op k))) ≫ f.app (op k)
  nat := by
    intro k l a m x
    let u := inv (Subcomplex.toRange (i.app (op l)))
    have e : (i.app (op l)).app m (u.app m x) = x.val := by
      have t := ConcreteCategory.congr_hom (NatTrans.congr_app
        (IsIso.inv_hom_id (Subcomplex.toRange (i.app (op l)))) m) x
      exact congrArg Subtype.val t
    let y : (imageDomain i |>.part k).toSSet.obj m := ⟨_,(imageDomain i).stable a x.property⟩
    let v := inv (Subcomplex.toRange (i.app (op k)))
    have w : (X.map a.op).app m (u.app m x) = v.app m y := by
      apply (CategoryTheory.mono_iff_injective ((Subcomplex.toRange (i.app (op k))).app m)).mp
        inferInstance
      rw [← ConcreteCategory.comp_apply (g := (Subcomplex.toRange (i.app (op k))).app _)
        (f := v.app m),← NatTrans.comp_app]
      unfold v
      rw [IsIso.inv_hom_id]
      apply Subtype.ext
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (i.naturality a.op) m)
        (u.app m x)).trans (congrArg ((Y.map a.op).app m) e)
    change (f.app _).app m (v.app m y) = (Z.map a.op).app m ((f.app _).app m (u.app m x))
    rw [← w]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality a.op) m) _

theorem extendMap (matching : SegalDiagrams.Expected.matching.{u})
    (C : SSet.{u}) [C.Quasicategory] (i : X ⟶ Y)
    (hi : ∀ k, anodyneExtensions (i.app k)) (f : X ⟶ gamma.obj C) :
    ∃ g : Y ⟶ gamma.obj C, i ≫ g = f := by
  have : ∀ k, Mono (i.app k) := fun k => monoOfAnodyne _ (hi k)
  have h (n : ℕ) : anodyneExtensions ((imageDomain i).part ⦋n⦌).ι :=
    cancel_anodyne (Subcomplex.toRange (i.app (op ⦋n⦌))) _ (anodyneExtensions.of_isIso _) (hi _)
  obtain ⟨g,e⟩ := extend matching h (imageData i f)
  refine ⟨g,?_⟩
  apply NatTrans.ext
  funext k
  change (Subcomplex.toRange (i.app k) ≫ ((imageDomain i).part k.unop).ι) ≫ g.app k = _
  rw [Category.assoc,e k.unop]
  exact IsIso.hom_inv_id_assoc _ _


open MonoidalCategory CartesianMonoidalCategory
def interval (X : Diagrams.{u}) : Diagrams.{u} where
  obj k := X.obj k ⊗ Δ[1]
  map a := X.map a ▷ _
  map_id := by intros; simp
  map_comp := by intros; simp

def time (X : Diagrams.{u}) (s : Fin 2) : X ⟶ interval X where
  app k := MotKan.endpoint (X.obj k) s
  naturality := by intros; rfl

def cylinderMap (i : X ⟶ Y) : interval X ⟶ interval Y where
  app k := i.app k ▷ _
  naturality := by
    intro k l a
    change (X.map a ▷ _) ≫ (i.app l ▷ _) = (i.app k ▷ _) ≫ (Y.map a ▷ _)
    rw [← comp_whiskerRight,← comp_whiskerRight,i.naturality]

lemma time_natural (i : X ⟶ Y) (s : Fin 2) :
    time X s ≫ cylinderMap i = i ≫ time Y s := rfl

lemma endPushout {A B P : SSet.{u}} (i : A ⟶ B) [Mono i]
    (b : B ⟶ P) (c : A ⊗ Δ[1] ⟶ P) (po : IsPushout i ι₀ b c)
    (j : P ⟶ B ⊗ Δ[1]) (e : b ≫ j = ι₀) (d : c ≫ j = i ▷ _) :
    anodyneExtensions j := by
  let v : (𝟙_ SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  have hv : anodyneExtensions v :=
    anodyneExtensions.comp_mem _ (λ_ Δ[1]).hom (endpoint_anodyne (𝟙_ SSet) 0)
      (anodyneExtensions.of_isIso _)
  let sq : (curriedTensor SSet).PushoutObjObj i v :=
    { pt := P
      inl := (ρ_ B).hom ≫ b
      inr := c
      isPushout := by
        apply IsPushout.mk'
        · exact congrArg ((ρ_ A).hom ≫ ·) po.w
        · intro T f g h k
          apply po.hom_ext _ k
          exact (cancel_epi (ρ_ B).hom).mp (by rw [← Category.assoc,← Category.assoc]; exact h)
        · intro T f g h
          have w : i ≫ (ρ_ B).inv ≫ f = ι₀ ≫ g := congrArg ((ρ_ A).inv ≫ ·) h
          exact ⟨po.desc _ _ w,by rw [Category.assoc,po.inl_desc,Iso.hom_inv_id_assoc],
            po.inr_desc _ _ w⟩
      ι := j
      inl_ι := by rw [Category.assoc,e]; rfl
      inr_ι := d }
  exact anodyneExtensions_pushoutObjObjι sq hv


lemma homotopyExtension (matching : SegalDiagrams.Expected.matching.{u})
    (C : SSet.{u}) [C.Quasicategory] (i : X ⟶ Y) (hi : ∀ k, Mono (i.app k))
    (g : Y ⟶ gamma.obj C) (H : interval X ⟶ gamma.obj C)
    (e : i ≫ g = time X 0 ≫ H) :
    ∃ G : interval Y ⟶ gamma.obj C, time Y 0 ≫ G = g ∧ cylinderMap i ≫ G = H := by
  let sq := IsPushout.of_hasPushout i (time X 0)
  let j := sq.desc (time Y 0) (cylinderMap i) (time_natural i 0).symm
  have hj (k) : anodyneExtensions (j.app k) :=
    endPushout (i.app k) _ _ (sq.app k) _
      (NatTrans.congr_app (sq.inl_desc _ _ _) k) (NatTrans.congr_app (sq.inr_desc _ _ _) k)
  obtain ⟨G,w⟩ := extendMap matching C j hj (sq.desc _ _ e)
  refine ⟨G,?_,?_⟩
  · rw [← sq.inl_desc (time Y 0) (cylinderMap i) (time_natural i 0).symm,Category.assoc,
      show sq.desc _ _ _ ≫ G = _ from w,sq.inl_desc]
  · rw [← sq.inr_desc (time Y 0) (cylinderMap i) (time_natural i 0).symm,Category.assoc,
      show sq.desc _ _ _ ≫ G = _ from w,sq.inr_desc]


lemma freeMono {A B W : SSet.{u}} (p : A ⟶ B) (b : B ⟶ W)
    (c : A ⊗ Δ[1] ⟶ W) (po : IsPushout p ι₀ b c) : Mono (ι₁ ≫ c) := by
  classical
  rw [NatTrans.mono_iff_mono_app]
  intro m
  rw [CategoryTheory.mono_iff_injective]
  let l : B.obj m ⟶ Option (A.obj m) := ↾fun _ => none
  let r : (A ⊗ Δ[1]).obj m ⟶ Option (A.obj m) := ↾fun x =>
    if x.2 = stdSimplex.const 1 1 m then some x.1 else none
  have w : p.app m ≫ l = (ι₀ (X := A)).app m ≫ r := by
    ext x : 3
    change none = if stdSimplex.const 1 0 m = stdSimplex.const 1 1 m then some x else none
    rw [ite_eq_right]
    intro e
    exact zero_ne_one (congrArg (fun v => stdSimplex.asOrderHom v 0) e)
  let read := (po.app m).desc l r w
  have e (x : A.obj m) : read ((ι₁ ≫ c).app m x) = some x := by
    change (c.app m ≫ read) (ι₁.app m x) = _
    unfold read
    rw [(po.app m).inr_desc]
    exact ite_eq_left rfl
  intro x y h
  exact Option.some.inj ((e x).symm.trans ((congrArg (fun z => read z) h).trans (e y)))

/-- The comparison may be a zigzag of anodyne inclusions in each column.
No natural choice of the intermediate simplicial set or its maps is required. -/
def Span (p : A ⟶ B) : Prop :=
  ∃ (R : SSet.{u}) (v : R ⟶ A), anodyneExtensions v ∧ anodyneExtensions (v ≫ p)

lemma freeAnodyne {A B W : SSet.{u}} (p : A ⟶ B) (b : B ⟶ W)
    (c : A ⊗ Δ[1] ⟶ W) (po : IsPushout p ι₀ b c) (h : Span p) :
    anodyneExtensions (ι₁ ≫ c) := by
  obtain ⟨R,v,hv,hd⟩ := h
  have := freeMono p b c po
  let r : W ⟶ B ⊗ Δ[1] := po.desc ι₀ (p ▷ Δ[1]) (by rw [ι₀_comp])
  let line := (v ▷ Δ[1]) ≫ c
  have eq : line ≫ r = ((v ≫ p) ▷ Δ[1]) := by
    unfold line r
    rw [Category.assoc,po.inr_desc,comp_whiskerRight]
  have : Mono (v ≫ p) := monoOfAnodyne _ hd
  have : Mono ((v ≫ p) ▷ Δ[1]) := by
    rw [NatTrans.mono_iff_mono_app]
    intro m
    rw [CategoryTheory.mono_iff_injective]
    intro x y e
    exact Prod.ext ((CategoryTheory.mono_iff_injective ((v ≫ p).app m)).mp inferInstance
      (congrArg Prod.fst e)) (congrArg (fun z : (B ⊗ Δ[1]).obj m => z.2) e)
  have : Mono line := mono_of_mono_fac eq
  have hl : anodyneExtensions line := by
    apply cancel_anodyne ι₀ _ (endpoint_anodyne R 0)
    unfold line
    rw [ι₀_comp_assoc,← po.w,← Category.assoc]
    exact anodyneExtensions.comp_mem _ _ hd
      (anodyneExtensions.of_isPushout po (endpoint_anodyne A 0))
  apply cancel_anodyne v _ hv
  rw [← ι₁_comp_assoc]
  exact anodyneExtensions.comp_mem _ _ (endpoint_anodyne R 1) hl


lemma Span.good {p : A ⟶ B} (h : Span p) : CylinderGood p :=
  fun b c po => freeAnodyne p b c po h

/-- Transfer the strict extension property to a resolved source. -/
theorem resolved (matching : SegalDiagrams.Expected.matching.{u})
    (C : SSet.{u}) [C.Quasicategory] {X' Y' : Diagrams.{u}}
    (i : X ⟶ Y) (j : X' ⟶ Y') (p : X ⟶ X') (q : Y ⟶ Y')
    (sq : p ≫ j = i ≫ q) (hi : ∀ k, Mono (i.app k)) (hp : ∀ k, CylinderGood (p.app k))
    (hj : ∀ a : X' ⟶ gamma.obj C, ∃ b, j ≫ b = a) (f : X ⟶ gamma.obj C) :
    ∃ g, i ≫ g = f := by
  let po := IsPushout.of_hasPushout p (time X 0)
  let b := pushout.inl p (time X 0)
  let c := pushout.inr p (time X 0)
  have h (k) : anodyneExtensions ((time X 1 ≫ c).app k) :=
    hp k _ _ (po.app k)
  obtain ⟨u,e⟩ := extendMap matching C _ h f
  obtain ⟨v,hv⟩ := hj (b ≫ u)
  have w : i ≫ q ≫ v = time X 0 ≫ c ≫ u := by
    rw [← Category.assoc,← sq,Category.assoc,hv,← Category.assoc]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ u) po.w).trans (Category.assoc _ _ _))
  obtain ⟨G,_,hw⟩ := homotopyExtension matching C i hi (q ≫ v) (c ≫ u) w
  exact ⟨time Y 1 ≫ G,by
    rw [← Category.assoc,← time_natural,Category.assoc,hw,← Category.assoc,e]⟩


def insert (T : SSet.{u}) (x : A.obj (op k)) : T ⟶ (external A T).obj (op k) where
  app _ := ↾fun t => (x,t)
  naturality := by intros; rfl

def externalEquiv (A C T : SSet.{u}) :
    (external A T ⟶ gamma.obj C) ≃ (A ⟶ families C T) where
  toFun f :=
    { app k := ↾fun x => insert T x ≫ f.app k
      naturality := by
        intro k l a
        ext x : 3
        change insert T (A.map a x) ≫ f.app l = (insert T x ≫ f.app k) ≫ (gamma.obj C).map a
        rw [Category.assoc,← f.naturality,← Category.assoc]
        rfl }
  invFun g :=
    { app k :=
        { app m := ↾fun x => (g.app k x.1).app m x.2
          naturality := by
            intro m l a
            ext x
            exact NatTrans.naturality_apply (g.app k x.1) a x.2 }
      naturality := by
        intro k l a
        ext m x
        have e : (g.app l (A.map a x.1) : T ⟶ (gamma.obj C).obj l) =
            g.app k x.1 ≫ (gamma.obj C).map a := NatTrans.naturality_apply g a x.1
        exact ConcreteCategory.congr_hom (NatTrans.congr_app e m) x.2 }
  left_inv _ := rfl
  right_inv _ := rfl

def parameter (A C T : SSet.{u}) :
    (external A T ⟶ gamma.obj C) ≃ (T ⟶ sections A C) :=
  (externalEquiv A C T).trans transpose

lemma parameter_horiz (i : A ⟶ B) (f : external B T ⟶ gamma.obj C) :
    parameter _ _ _ (horiz i T ≫ f) = parameter _ _ _ f ≫ restrictionMap C i :=
  horizontal (externalEquiv B C T f) i

lemma parameter_vert (j : T ⟶ U) (f : external A U ⟶ gamma.obj C) :
    parameter _ _ _ (vert A j ≫ f) = j ≫ parameter _ _ _ f :=
  vertical (externalEquiv A C U f) j

lemma strictExtension (i : A ⟶ B) (j : T ⟶ U) [Mono j]
    (h : Mot.Kan.Trivial (restrictionMap C i)) (f : prescribedBox i j ⟶ gamma.obj C) :
    ∃ g, boxMap i j ≫ g = f := by
  have : HasLiftingProperty j (restrictionMap C i) := h j (show Mono j from inferInstance)
  let a := pushout.inl (horiz i T) (vert A j)
  let b := pushout.inr (horiz i T) (vert A j)
  have s : CommSq (parameter B C T (a ≫ f)) j (restrictionMap C i)
      (parameter A C U (b ≫ f)) := by
    constructor
    rw [← parameter_horiz,← parameter_vert,← Category.assoc,← Category.assoc]
    exact congrArg (fun r => parameter A C T (r ≫ f)) pushout.condition
  refine ⟨(parameter B C U).symm s.lift,?_⟩
  apply pushout.hom_ext
  · rw [← Category.assoc,boxMap,pushout.inl_desc]
    apply (parameter B C T).injective
    rw [parameter_vert,Equiv.apply_symm_apply,s.fac_left]
  · rw [← Category.assoc,boxMap,pushout.inr_desc]
    apply (parameter A C U).injective
    rw [parameter_horiz,Equiv.apply_symm_apply,s.fac_right]

theorem resolvedTest (matching : SegalDiagrams.Expected.matching.{u})
    (C : SSet.{u}) [C.Quasicategory] (i : A ⟶ B) (n : ℕ)
    (h : Mot.Kan.Trivial (restrictionMap C i))
    (j : X ⟶ Y) (p : X ⟶ prescribedBox i ∂Δ[n].ι) (q : Y ⟶ external B Δ[n])
    (sq : p ≫ boxMap i ∂Δ[n].ι = j ≫ q)
    (hj : ∀ k, Mono (j.app k)) (hp : ∀ k, CylinderGood (p.app k))
    (f : X ⟶ gamma.obj C) : ∃ g, j ≫ g = f :=
  resolved matching C j _ p q sq hj hp (strictExtension i _ h) f

end Extension

namespace Crossing
open MotMappingEnriched
variable {i : A ⟶ B} {n m l d : SimplexCategory} {k k' : SimplexCategoryᵒᵖ}

variable {F : Index l ⥤ SimplexCategoryᵒᵖ} {t : l ⟶ ⦋2⦌} {a b c : Index l}
    {s u r : Flag l m}


theorem flagTime_eq (p : l ⟶ ⦋1⦌) (h : Admissible a b s) (e : p.toOrderHom a = 0) :
    flagTime p h e = lastLower p h e := by
  ext j : 3
  exact (time_spec p h e j).unique (last_spec p h e j)

open MotMappingCore.LongHom

lemma recordEq {a' b' : Index l} {s' : Flag l m} (p : l ⟶ n)
    (h : Admissible a b s) (lo : (t ≫ cut).toOrderHom a = 0)
    (hi : (t ≫ cut).toOrderHom b = 1) (x : Input i F t a) (out : F.obj b ⟶ k)
    (ha : a' = a) (hb : b' = b) (hs : s' = s)
    (h' : Admissible a' b' s') (lo' : (t ≫ cut).toOrderHom a' = 0)
    (hi' : (t ≫ cut).toOrderHom b' = 1) :
    ∃ (x' : Input i F t a') (out' : F.obj b' ⟶ k),
      (Record.mk l F t p a' b' s' h' lo' hi' x' out').cls =
      (Record.mk l F t p a b s h lo hi x out).cls := by
  subst a' b' s'
  exact ⟨x,out,rfl⟩

lemma compress (z : Record i n k m) :
    ∃ y : Record i n k m, y.cls = z.cls ∧
      ∀ j, ∃ d, d ∈ z.s (Fin.last m.len) ∧
        (y.t.toOrderHom j,y.time.toOrderHom j) = (z.t.toOrderHom d,z.time.toOrderHom d) := by
  obtain ⟨f,e,w⟩ := retractFlag z.h
  have ha := e 0 _ (z.h.2 0).1
  have hb := e 0 _ (z.h.2 0).2.1
  have lo : (z.t ≫ cut).toOrderHom (f.toOrderHom z.a) = 0 := by rw [ha,z.lo]
  have hi : (z.t ≫ cut).toOrderHom (f.toOrderHom z.b) = 1 := by rw [hb,z.hi]
  obtain ⟨x,v,eq⟩ := recordEq z.time z.h z.lo z.hi z.x z.out ha hb (fix_image e)
    (admissible_image f z.h) lo hi
  refine ⟨_,(Quot.sound (Ident.reindex z.F z.t z.time f z.h lo hi x v)).trans eq,?_⟩
  intro j
  obtain ⟨d,hd⟩ := w j
  exact ⟨_,z.h.1 (Fin.le_last d) hd,rfl⟩

lemma trim (z : Record i n k m) :
    ∃ y : Record i n k m, y.cls = z.cls ∧
      ∀ j ∈ y.s (Fin.last m.len), (y.t.toOrderHom j,y.time.toOrderHom j) ∈ z.support := by
  classical
  let u := (lastLower _ z.h z.lo).toOrderHom 0
  have hu := last_spec _ z.h z.lo 0
  let S := {j ∈ z.s 0 | (z.t ≫ cut).toOrderHom j = 1}
  have ne : S.toFinset.Nonempty :=
    ⟨z.b,Set.mem_toFinset.mpr ⟨(z.h.2 0).2.1,z.hi⟩⟩
  let v := S.toFinset.min' ne
  have hv : v ∈ S := Set.mem_toFinset.mp (Finset.min'_mem _ ne)
  have uv : u ≤ v := cross_le hu.1.2 hv.2
  have au : z.a ≤ u := ((z.h.2 0).2.2 hu.1.1).1
  have vb : v ≤ z.b := ((z.h.2 0).2.2 hv.1).2
  have um (j) : u ∈ z.s j := z.h.1 (Fin.zero_le _) hu.1.1
  have vm (j) : v ∈ z.s j := z.h.1 (Fin.zero_le _) hv.1
  have left := part_ok z.h.1 (fun j => (z.h.2 j).1) um au
  have rest := part_ok z.h.1 um (fun j => (z.h.2 j).2.1) (uv.trans vb)
  have mid := part_ok z.h.1 um vm uv
  have right := part_ok z.h.1 vm (fun j => (z.h.2 j).2.1) vb
  have w (j) : z.s j = part z.s z.a u j ∪ part z.s u z.b j := by
    rw [← part_join z.s au (uv.trans vb)]
    exact (Set.inter_eq_self_of_subset_left (z.h.2 j).2.2).symm
  have r₁ := Ident.before z.F z.t z.time left rest z.h w z.lo hu.1.2 z.hi z.x z.out
  have r₂ := Ident.after z.F z.t z.time mid right rest (part_join z.s uv vb)
    hu.1.2 hv.2 z.hi (carry au z.x) z.out
  refine ⟨_,((Quot.sound r₁).trans (Quot.sound r₂)).symm,?_⟩
  intro j hj
  have e : j ∈ part z.s u v (Fin.last m.len) := hj
  refine ⟨j,⟨⟨_,e.1⟩,fun x hx he => (hu.2 ⟨hx,he⟩).trans e.2.1,?_⟩,rfl⟩
  intro x hx he
  exact e.2.2.trans (Finset.min'_le S.toFinset x (Set.mem_toFinset.mpr ⟨hx,he⟩))

theorem normalize (z : Record i n k m) :
    ∃ y : Record i n k m, y.cls = z.cls ∧
      ∀ j, (y.t.toOrderHom j,y.time.toOrderHom j) ∈ z.support := by
  obtain ⟨x,e,h⟩ := trim z
  obtain ⟨y,v,w⟩ := compress x
  refine ⟨y,v.trans e,fun j => ?_⟩
  obtain ⟨d,hd,r⟩ := w j
  rw [r]
  exact h _ hd

end Crossing

namespace Realize
open Crossing MotMappingEnriched MonoidalCategory CartesianMonoidalCategory Strict
variable {i : A ⟶ B} {n m l d : SimplexCategory} {k k' : SimplexCategoryᵒᵖ}
    {F : Index l ⥤ SimplexCategoryᵒᵖ} {t : l ⟶ ⦋2⦌} {a b c : Index l}
    {s u r : Flag l m}

lemma value_nat (i : A ⟶ B) {e f : Fin 2} (h : e ⟶ f) (v : k ⟶ k') :
    ((weights i).map h).app k ≫ ((weights i).obj f).map v ≫ value i f k' =
      value i e k ≫ (weight B).map v := by
  fin_cases e <;> fin_cases f <;> first | rfl | exact (weightMap i).naturality v | exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom h))

lemma input_carry (f : a ⟶ b) (x : ((base i F t).obj a).obj (op m)) :
    input (i := i) (F := F) (t := t) (a := b) (((base i F t).map f).app _ x) =
      carry (leOfHom f) (input (i := i) (F := F) (t := t) (a := a) x) := by
  apply Subtype.ext
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (value_nat i ((t ≫ cap).toOrderHom.toFunctor.map f) (F.map f)) _) x

variable {G : Diagrams.{u}} (q : resolution i n ⟶ G) (p : l ⟶ n)

lemma run_action (h : Admissible a b s) (lo : (t ≫ cut).toOrderHom a = 0)
    (hi : (t ≫ cut).toOrderHom b = 1) (x : ((base i F t).obj a).obj (op m)) :
    run (action (F := F) q p h lo hi) x = (q.app (F.obj b)).app _
      (Record.mk l F t p a b s h lo hi (input (i := i) (F := F) (t := t) (a := a) x) (𝟙 _)).cls :=
  rfl

lemma action_before (h : Admissible a b s) (g : Admissible b c u) (d : Admissible a c r)
    (e : ∀ j, r j = s j ∪ u j) (lo : (t ≫ cut).toOrderHom a = 0)
    (mi : (t ≫ cut).toOrderHom b = 0) (hi : (t ≫ cut).toOrderHom c = 1)
    (x : ((base i F t).obj a).obj (op m)) :
    run (action (F := F) q p d lo hi) x =
      run (action (F := F) q p g mi hi) (((base i F t).map (homOfLE (leEnds h))).app _ x) := by
  rw [run_action,run_action,input_carry]
  exact congrArg ((q.app (F.obj c)).app (op m)) (Quot.sound
    (Ident.before F t p h g d e lo mi hi _ (𝟙 _)))

lemma action_after (h : Admissible a b s) (g : Admissible b c u) (d : Admissible a c r)
    (e : ∀ j, r j = s j ∪ u j) (lo : (t ≫ cut).toOrderHom a = 0)
    (mi : (t ≫ cut).toOrderHom b = 1) (hi : (t ≫ cut).toOrderHom c = 1)
    (x : ((base i F t).obj a).obj (op m)) :
    run (action (F := F) q p d lo hi) x =
      (G.map (F.map (homOfLE (leEnds g)))).app _ (run (action (F := F) q p h lo mi) x) := by
  let v := F.map (homOfLE (leEnds g))
  let y := input (i := i) (F := F) (t := t) (a := a) x
  let z := Record.mk l F t p a b s h lo mi y (𝟙 _)
  have w := ConcreteCategory.congr_hom (NatTrans.congr_app (q.naturality v) (op m)) z.cls
  refine Eq.trans ?_ w
  apply congrArg ((q.app (F.obj c)).app (op m))
  change _ = (z.post v).cls
  have e' := Quot.sound (Ident.after F t p h g d e lo mi hi y (𝟙 _))
  simp only [Category.comp_id] at e'
  unfold z Record.post
  simp only [Category.id_comp]
  exact e'

lemma action_reindex (α : d ⟶ l) {a b : Index d} {s : Flag d m} (h : Admissible a b s)
    (lo : (t ≫ cut).toOrderHom (α.toOrderHom a) = 0)
    (hi : (t ≫ cut).toOrderHom (α.toOrderHom b) = 1) :
    action (F := F) q p (admissible_image α h) lo hi =
      action (F := α.toOrderHom.toFunctor ⋙ F) (t := α ≫ t) q (α ≫ p) h lo hi := by
  ext j x
  apply congrArg ((q.app (F.obj (α.toOrderHom b))).app j)
  exact Quot.sound ((Ident.reindex F t p α h lo hi
    (input (i := i) (F := F) (t := t) (a := α.toOrderHom a) x.2)
    (𝟙 _)).restrict (stdSimplex.objEquiv x.1)) |>.symm

section
variable (L R : Index l ⥤ SSet.{u}) (hl : ∀ j, (L.obj j).KanComplex)
    (hr : ∀ j, (R.obj j).KanComplex)

lemma choose_nat (v : a ⟶ b) (e f : Fin 2) (h : e ≤ f) (w : FamilyAt L R a b e f m)
    (α : d ⟶ m) (z : FamilyAt L R a b e f d)
    (u : ∀ x y, z x y = (stdSimplex.map α ▷ _) ≫ w x y) :
    choose L R hl hr v e f h z = (stdSimplex.map α ▷ _) ≫ choose L R hl hr v e f h w := by
  fin_cases e <;> fin_cases f <;> first | rfl | contradiction | exact u rfl rfl

lemma choose_id (e : Fin 2) (h : e ≤ e) (w : FamilyAt L R a a e e m) :
    ∀ x, run (choose L R hl hr (𝟙 a) e e h w) x = x := by
  fin_cases e <;> intro x
  · change (L.map (𝟙 a)).app _ x = x
    rw [L.map_id]; rfl
  · change (R.map (𝟙 a)).app _ x = x
    rw [R.map_id]; rfl

lemma choose_comp (v : a ⟶ b) (w : b ⟶ c) (e f g : Fin 2) (h : e ≤ f) (d : f ≤ g)
    (l : e ≤ g) (x : FamilyAt L R a b e f m) (y : FamilyAt L R b c f g m)
    (z : FamilyAt L R a c e g m)
    (one : ∀ r s t u, run (z r t) u = run (y s t) ((L.map v).app _ u))
    (two : ∀ r s t u, run (z r t) u = (R.map w).app _ (run (x r s) u)) :
    ∀ u, run (choose L R hl hr (v ≫ w) e g l z) u =
      run (choose L R hl hr w f g d y) (run (choose L R hl hr v e f h x) u) := by
  fin_cases e <;> fin_cases f <;> fin_cases g <;> intro u <;> try contradiction
  · change (L.map (v ≫ w)).app _ u = _
    rw [L.map_comp]; rfl
  · exact one rfl rfl rfl _
  · exact two rfl rfl rfl _
  · change (R.map (v ≫ w)).app _ u = _
    rw [R.map_comp]; rfl

end

variable (hi : WeightKan i) (hg : ObjectKan G)
def simplex (F : Index l ⥤ SimplexCategoryᵒᵖ) (t : l ⟶ ⦋2⦌) :
    CoherentSimplex KanComplex.{u} false l where
  ob j := place (base i F t) (F ⋙ G) (fun _ => hi _ _) (fun _ => hg _) j ((t ≫ cut).toOrderHom j)
  act a b m s h := choose (base i F t) (F ⋙ G) (fun _ => hi _ _) (fun _ => hg _)
    (homOfLE (leEnds h)) _ _ (ordered (t ≫ cut) h)
    (fun r w => action (F := F) q p h r w)
  inv _ _ _ _ _ e := by contradiction
  natural a b m s h d α k := by
    apply choose_nat
    intro v w
    ext j x
    change (q.app _).app j _ = (q.app _).app j _
    rfl
  unit a m s h _ := choose_id _ _ _ _ _ _ _
  comp a b c m s u r h g d e := by
    apply choose_comp _ _ _ _ (homOfLE (leEnds h)) (homOfLE (leEnds g))
    · exact fun _ _ _ => action_before q p h g d e _ _ _
    · exact fun _ _ _ => action_after q p h g d e _ _ _


lemma simplex_restrict (F : Index l ⥤ SimplexCategoryᵒᵖ) (t : l ⟶ ⦋2⦌) (f : d ⟶ l) :
    CoherentSimplex.restrict f (simplex q p hi hg F t) =
      simplex q (f ≫ p) hi hg (f.toOrderHom.toFunctor ⋙ F) (f ≫ t) := by
  apply CoherentSimplex.ext_act
  · rfl
  apply heq_of_eq
  funext a b m s h
  let h' := admissible_image f h
  have e : (fun x y => action (F := F) (t := t) q p h' x y) =
      (fun x y => action (F := f.toOrderHom.toFunctor ⋙ F) (t := f ≫ t) q (f ≫ p) h x y) :=
    funext fun _ => funext fun _ => action_reindex q p f h _ _
  dsimp only [CoherentSimplex.restrict,simplex]
  rw [show (fun x y => action (F := F) (t := t) q p (admissible_image f h) x y) = _ from e]
  have aux (e g : Fin 2) (d : e ≤ g)
      (w : FamilyAt (base i F t) (F ⋙ G) (f.toOrderHom a) (f.toOrderHom b) e g m) :
      choose (base i F t) (F ⋙ G) (fun _ => hi _ _) (fun _ => hg _)
          (homOfLE (leEnds h')) e g d w =
        choose (base i (f.toOrderHom.toFunctor ⋙ F) (f ≫ t))
          ((f.toOrderHom.toFunctor ⋙ F) ⋙ G) (fun _ => hi _ _) (fun _ => hg _)
          (homOfLE (leEnds h)) e g d w := by
    fin_cases e <;> fin_cases g <;> rfl
  exact aux _ _ _ _

attribute [local instance] uliftCategory
def panel : simplexIndex.{u}.op ⊗ (Δ[2] ⊗ stdSimplex.obj n) ⟶ Spaces.{u} where
  app m := ↾fun x => simplex q (stdSimplex.objEquiv x.2.2) hi hg
    (indices x.1) (stdSimplex.objEquiv x.2.1)
  naturality := by
    intro m l a
    ext x
    change simplex q (a.unop ≫ stdSimplex.objEquiv x.2.2) hi hg
      (indices (simplexIndex.op.map a.unop.op x.1)) (a.unop ≫ stdSimplex.objEquiv x.2.1) =
      CoherentSimplex.restrict a.unop (simplex q (stdSimplex.objEquiv x.2.2) hi hg
        (indices x.1) (stdSimplex.objEquiv x.2.1))
    rw [simplex_restrict,indices_nat]

def triangle : stdSimplex.obj n ⟶ Mapping Δ[2] simplicialSpaces.{u} :=
  MonoidalClosed.curry (MonoidalClosed.curry (panel q hi hg))

lemma flat (Z : CoherentSimplex KanComplex.{u} false l) (L R : Index l ⥤ SSet.{u})
    (hl : ∀ j, (L.obj j).KanComplex) (hr : ∀ j, (R.obj j).KanComplex)
    (tag : l ⟶ ⦋1⦌)
    (w : ∀ (a b : Index l) (m : SimplexCategory) (s : Flag l m), Admissible a b s →
      FamilyAt L R a b (tag.toOrderHom a) (tag.toOrderHom b) m)
    (o : Z.ob = fun j => place L R hl hr j (tag.toOrderHom j))
    (e : HEq Z.act (fun a b m s (h : Admissible (m := m) a b s) =>
      choose L R hl hr (homOfLE (leEnds h)) _ _ (ordered tag h) (w a b m s h)))
    (u : tag = l.const ⦋1⦌ 0) : Z = fromDiagram L hl := by
  subst tag
  exact CoherentSimplex.ext_act o e

lemma side01 (F : Index l ⥤ SimplexCategoryᵒᵖ) (t : l ⟶ ⦋1⦌) :
    simplex q p hi hg F (t ≫ SimplexCategory.δ 2) =
      fromDiagram (t.toOrderHom.toFunctor.prod' F ⋙ Functor.uncurry.obj (weights i))
        (fun _ => hi _ _) := by
  have e : t ≫ SimplexCategory.δ 2 ≫ cut = l.const ⦋1⦌ 0 := by
    ext j : 3
    exact (show ∀ v : Fin 2, cut.toOrderHom ((SimplexCategory.δ (2 : Fin 3)).toOrderHom v) = 0
      by decide) _
  have d : t ≫ SimplexCategory.δ 2 ≫ cap = t := by
    rw [cap,SimplexCategory.δ_comp_σ_succ' (i := (1 : Fin 2)) (by decide),Category.comp_id]
  let u := t ≫ SimplexCategory.δ 2
  have b : base i F u = t.toOrderHom.toFunctor.prod' F ⋙ Functor.uncurry.obj (weights i) := by
    unfold base u
    rw [Category.assoc,d]
  have w := flat (simplex q p hi hg F u) (base i F u) (F ⋙ G) (fun _ => hi _ _)
    (fun _ => hg _) (u ≫ cut)
    (fun _ _ _ _ h x y => action (F := F) (t := u) q p h x y) rfl HEq.rfl
      ((Category.assoc _ _ _).trans e)
  refine w.trans ?_
  congr 1


open MonoidalClosed

lemma face2 :
    triangle q hi hg ≫ edgeRestriction simplicialSpaces 2 =
      SSet.const (Named (curry (cylinder (weights i) hi))) := by
  apply uncurry_injective
  rw [triangle,edgeRestriction,uncurry_pre_app,uncurry_curry,MotMappingCore.constName,
    uncurry_natural_left,name,uncurry_curry]
  apply uncurry_injective
  rw [uncurry_natural_left,uncurry_curry,uncurry_natural_left,uncurry_natural_left,uncurry_curry]
  ext j x
  exact side01 q (stdSimplex.objEquiv x.2.2) hi hg (indices x.1) (stdSimplex.objEquiv x.2.1)

lemma congr_simplex {q' : resolution i n ⟶ G} (F : Index l ⥤ SimplexCategoryᵒᵖ)
    (t : l ⟶ ⦋2⦌)
    (w : ∀ (a b : Index l) (m : SimplexCategory) (s : Flag l m) (h : Admissible a b s)
      (lo : (t ≫ cut).toOrderHom a = 0) (up : (t ≫ cut).toOrderHom b = 1),
      action (F := F) q p h lo up = action (F := F) q' p h lo up) :
    simplex q p hi hg F t = simplex q' p hi hg F t := by
  apply CoherentSimplex.ext_act
  · rfl
  apply heq_of_eq
  funext a b m s h
  dsimp only [simplex]
  rw [show (fun x y => action (F := F) (t := t) q p h x y) =
    (fun x y => action (F := F) (t := t) q' p h x y) from funext fun _ => funext fun _ =>
      w _ _ _ _ _ _ _]

end Realize

namespace Assembly
open Crossing Realize Extension MotMappingEnriched MonoidalCategory Strict
open MotMappingCore Mot.MappingUniversal MotMappingCore.Pointwise MonoidalClosed
open MotMappingCore.Pointwise.Comparison
variable {i : A ⟶ B} {n m l : SimplexCategory} {F : Index l ⥤ SimplexCategoryᵒᵖ}
  {t : l ⟶ ⦋2⦌} {a b : Index l} {s : Flag l m} {G : Diagrams.{u}} {p : l ⟶ n}

variable (f : partialResolution i n ⟶ G) (hi : WeightKan i) (hg : ObjectKan G)

theorem agree (q : resolution i n ⟶ G) (e : inclusion i n ≫ q = f)
    (F : Index l ⥤ SimplexCategoryᵒᵖ) (w : Supported p t)
    (Z : CoherentSimplex KanComplex.{u} false l) (h : Describes f hi hg F w Z) :
    simplex q p hi hg F t = Z := by
  subst f
  exact (CoherentSimplex.ext_act h.1 h.2 : Z = simplex q p hi hg F t).symm

attribute [local instance] uliftCategory
variable {N : ℕ}

theorem realizeBoundary (f : partialResolution i ⦋N⦌ ⟶ G)
    (r : Δ[N] ⟶ Mapping Δ[1] simplicialSpaces.{u})
    (v : (∂Δ[N] : SSet) ⟶ Mapping Δ[2] simplicialSpaces.{u})
    (e : Encodes i G hi hg f r v)
    (q : resolution i ⦋N⦌ ⟶ G) (h : inclusion i ⦋N⦌ ≫ q = f) :
    ∂Δ[N].ι ≫ triangle q hi hg = v ∧ triangle q hi hg ≫ edgeRestriction simplicialSpaces 1 = r := by
  constructor
  · apply uncurry_injective
    rw [Realize.triangle,uncurry_natural_left,uncurry_curry]
    apply uncurry_injective
    rw [uncurry_natural_left,uncurry_curry]
    ext j x
    exact agree f hi hg q h _ _ _ (e.2 j x)
  · apply uncurry_injective
    rw [Realize.triangle,edgeRestriction,uncurry_pre_app,uncurry_curry]
    apply uncurry_injective
    rw [uncurry_natural_left,uncurry_curry]
    ext j x
    exact agree f hi hg q h _ _ _ (e.1 j x)

lemma fills (matching : SegalDiagrams.Expected.matching.{u}) (i : A ⟶ B) [Mono i]
    (good : Cylinders i) (C : SSet.{u}) [C.Quasicategory]
    (enc : Encoding i (gamma.obj C)) (res : Mot.Kan.Trivial (restrictionMap C i))
    (a : Relations.Arrow simplicialSpaces.{u}) (ha : IsShape i a)
    (y : Vertex simplicialSpaces.{u}) (hy : IsGamma C y) : Triangle.Fills a y := by
  obtain ⟨hi,rfl⟩ := ha
  obtain ⟨hg,rfl⟩ := hy
  intro N r v h₂ h₁
  obtain ⟨f,e⟩ := enc hi hg N r v h₂ h₁
  obtain ⟨q,w⟩ := resolvedTest matching C i N res _ _ _ (projection_square i N)
    (fun k => show Mono (((Crossing.prescribed i ⦋N⦌).part k.unop).ι) from inferInstance)
    (good N) f
  have hw := realizeBoundary hi hg f _ _ e q w
  refine ⟨Realize.triangle q hi hg,hw.1,?_,hw.2⟩
  rw [Triangle.edge,Equiv.symm_apply_apply]
  exact face2 q hi hg

local instance endpointMono : Mono endpointInclusion.{u} := by
  constructor
  intros
  apply Subsingleton.elim

theorem localityOfComparison (matching : SegalDiagrams.Expected.matching.{u})
    (restrictions : SegalDiagrams.Expected.restrictions.{u})
    (enc : ∀ {A B : SSet.{u}} (i : A ⟶ B) [Mono i] (C : SSet.{u}) [C.Quasicategory],
      Encoding i (gamma.obj C))
    (good : ∀ {A B : SSet.{u}} (i : A ⟶ B) [Mono i], Cylinders i) :
    Expected.locality.{u} := by
  apply localityOfFillers
  · intro a ha C hC y hy
    exact fills matching _ (good _) C (enc _ C) (restrictions C).1 a ha y hy
  · intro n _ a ha C hC y hy
    exact fills matching _ (good _) C (enc _ C) ((restrictions C).2 n) a ha y hy

end Assembly

namespace Descent
open Crossing Realize MotMappingEnriched
variable {i : A ⟶ B} {G : Diagrams.{u}} {n m d : SimplexCategory}
  {k k' : SimplexCategoryᵒᵖ}

structure Evaluation (i : A ⟶ B) (n : SimplexCategory) (G : Diagrams.{u}) where
  val : ∀ {k m} (z : Record i n k m), Known z.support → (G.obj k).obj (op m)
  respect : ∀ {k m} {z w : Record i n k m}, Ident i n k m z w →
    ∀ hz hw, val z hz = val w hw
  restrict : ∀ {k m d} (z : Record i n k m) (α : d ⟶ m) (hz hw),
    val (z.restrict α) hw = (G.obj k).map α.op (val z hz)
  post : ∀ {k k' m} (z : Record i n k m) (v : k ⟶ k') (hz hw),
    val (z.post v) hw = (G.map v).app _ (val z hz)

namespace Evaluation
variable (e : Evaluation i n G)
open Classical in
def lift : ((resolution i n).obj k).obj (op m) → Option ((G.obj k).obj (op m)) :=
  Quot.lift (fun z : Record i n k m => if h : Known z.support then some (e.val z h) else none)
    (by
      intro z w h
      by_cases hz : Known z.support
      · have hw : Known w.support := h.support ▸ hz
        rw [dite_eq_left hz,dite_eq_left hw,e.respect h hz hw]
      · have hw : ¬ Known w.support := h.support ▸ hz
        rw [dite_eq_right hz,dite_eq_right hw])

lemma exists_lift (x : ((resolution i n).obj k).obj (op m)) (hx : Known (support x)) :
    ∃ y, e.lift x = some y := by
  induction x using Quot.ind with
  | _ z =>
    refine ⟨e.val z hx,?_⟩
    exact dite_eq_left (show Known z.support from hx)

def apply (x : ((partialResolution i n).obj k).obj (op m)) : (G.obj k).obj (op m) :=
  (e.exists_lift x.val x.property).choose

lemma apply_mk (z : Record i n k m) (hz : Known z.support) :
    e.apply (k := k) (m := m) ⟨z.cls,hz⟩ = e.val z hz := by
  apply Option.some.inj
  exact (e.exists_lift (k := k) (m := m) z.cls hz).choose_spec.symm.trans (dite_eq_left hz)

def descend : partialResolution i n ⟶ G where
  app k :=
    { app j := ↾fun x => e.apply (k := k) (m := j.unop) x
      naturality := by
        intro j l α
        ext x
        obtain ⟨x,hx⟩ := x
        induction x using Quot.ind with
        | _ z =>
          have hw : Known (z.restrict α.unop).support :=
            Known.mono hx (support_restrict (i := i) (k := k) (n := n) (m := j.unop) z.cls α.unop)
          exact (e.apply_mk _ hw).trans ((e.restrict z α.unop hx hw).trans
            (congrArg ((G.obj k).map α) (e.apply_mk z hx).symm)) }
  naturality := by
    intro k k' v
    ext j x
    obtain ⟨x,hx⟩ := x
    induction x using Quot.ind with
    | _ z =>
      exact (e.apply_mk (z.post v) hx).trans ((e.post z v hx hx).trans
        (congrArg ((G.map v).app j) (e.apply_mk z hx).symm))

lemma descend_mk (z : Record i n k m) (hz : Known z.support) :
    (e.descend.app k).app (op m) ⟨z.cls,hz⟩ = e.val z hz := e.apply_mk z hz

end Evaluation

lemma supported_rep (z : Record i n k m) (hz : Known z.support) :
    ∃ y : Record i n k m, y.cls = z.cls ∧ Supported y.time y.t := by
  obtain ⟨y,h,w⟩ := normalize z
  refine ⟨y,h,?_⟩
  rcases hz with v|⟨j,v⟩
  · exact Or.inl (fun d => v _ (w d))
  · right
    intro h
    obtain ⟨d,e⟩ := h j
    exact v _ (w d) e

theorem hom_ext {f g : partialResolution i n ⟶ G}
    (h : ∀ {k m} (z : Record i n k m) (w : Supported z.time z.t),
      (f.app k).app (op m) ⟨z.cls,supported_record z w⟩ =
      (g.app k).app (op m) ⟨z.cls,supported_record z w⟩) : f = g := by
  ext k m x
  obtain ⟨x,hx⟩ := x
  induction x using Quot.ind with
  | _ z =>
    obtain ⟨y,e,w⟩ := supported_rep z hx
    exact (congrArg ((f.app k).app m) (Subtype.ext e.symm)).trans
      ((h y w).trans (congrArg ((g.app k).app m) (Subtype.ext e)))

end Descent

/-- Both comparison hypotheses imply locality for every presentation of the tests
and every presentation of the simplicial space associated to C. -/
theorem comparison : Expected.comparison.{u} := by
  intro enc good
  exact Assembly.localityOfComparison MotSegalDiagrams.matching MotSegalDiagrams.restrictions
    (fun {A B} i _ C _ => enc A B i C) (fun {A B} i _ => good A B i)

end GeoVolumeTwo.MotSegalLocality
