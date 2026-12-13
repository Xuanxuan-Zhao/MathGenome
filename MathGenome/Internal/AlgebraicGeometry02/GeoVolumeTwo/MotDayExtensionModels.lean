import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayExtensionModels
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayStrongTransitions
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayMixedTransport

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u v

namespace GeoVolumeTwo.MotDay.Restriction.Unary
open Mot Mot.Day MotYonedaFree MotYonedaFree.Transport SSet Opposite
variable {F G E : SymmetricMonoidal.{v}}

lemma atPoint {A B : SSet.{v}} {f g : A ⟶ B}
    (h : NaturallyEquivalent f g) (x : Vertex A) :
    Nonempty (HomotopyCategory.mk (f.app _ x) ≅ HomotopyCategory.mk (g.app _ x)) := by
  have w := transportIso (Diagram.evaluate B x) h
  rw [Contraction.evalNamed,Contraction.evalNamed] at w
  exact w

lemma extend {A P D : SSet.{v}} [D.Quasicategory] (y : A ⟶ P) (hf : Yoneda.free.{u,v} y)
    (hd : HasSmallColimits.{v,u} D) (b : A ⟶ D) :
    ∃ g : P ⟶ D, Relations.Preserves.{v,u} g ∧ NaturallyEquivalent (y ≫ g) b := by
  obtain ⟨r,_,h⟩ := hf D hd
  let q := r.app _ (Named b)
  have hq := q.property (𝟙 _)
  rw [(Mapping P D).map_id] at hq
  refine ⟨unname q.val,hq,?_⟩
  have w := atPoint h (Named b)
  change Nonempty (HomotopyCategory.mk (((MonoidalClosed.pre y).app D).app _ q.val) ≅
    HomotopyCategory.mk (Named b)) at w
  unfold NaturallyEquivalent
  rw [← namedPre,namedUnname]
  exact w

lemma endAt {C : SSet.{v}} {x y : Vertex C} (b : Vertex (mappingSpace x y)) (i : Fin 2) :
    (unname ((forgetEndpoints _ _).app _ b)).app _ (stdSimplex.const 1 i (op ⦋0⦌)) =
      if i = 0 then x else y := by
  let p := SSet.const (X := 𝟙_ SSet) b
  have w := MotMappingCore.condition p
  unfold p at w
  simp only [comp_const] at w
  erw [const_comp] at w
  fin_cases i
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app w.1 (op ⦋0⦌)) PUnit.unit).trans
      (MappingUniversal.constVertex _ _)
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app w.2 (op ⦋0⦌)) PUnit.unit).trans
      (MappingUniversal.constVertex _ _)

def arrowAtOne (b : Vertex (strong F E)) :=
  SSet.yonedaEquiv (unname ((forgetEndpoints _ _).app _ b) ≫ Monoidal.ev)

lemma vertexEval (p : Δ[1] ⟶ Categories.{v}) (i : Fin 2) :
    ((SSet.yonedaEquiv p).ob i).val =
      underlying (p.app _ (stdSimplex.const 1 i (op ⦋0⦌))) := by
  have h := (NatTrans.naturality_apply p (⦋0⦌.const ⦋1⦌ i).op
    (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).symm
  exact congrArg underlying h

lemma endpoint (b : Vertex (strong F E)) (i : Fin 2) :
    ((arrowAtOne b).ob i).val =
      underlying (Monoidal.ev.app _ (if i = 0 then Named F.val else Named E.val)) := by
  unfold arrowAtOne
  rw [vertexEval,NatTrans.comp_app,ConcreteCategory.comp_apply,endAt]

lemma one_eval (M : SymmetricMonoidal.{v}) :
    underlying (Monoidal.ev.app _ (Named M.val)) = value M.val 1 := by
  let j : Vertex (nerve PointedArity.{v+1}) := nerveEquiv.symm ⟨1⟩
  have h := Contraction.evalNamed (J := nerve PointedArity.{v+1}) (C := Categories.{v}) j M.val
  exact congrArg underlying h

lemma component_exists (b : Vertex (strong F E)) :
    ∃ h, component (F := F) (G := E) b h := by
  have s : ((arrowAtOne b).ob 0).val = value F.val 1 := by
    rw [endpoint]
    exact one_eval F
  have t : ((arrowAtOne b).ob 1).val = value E.val 1 := by
    rw [endpoint]
    exact one_eval E
  exact ⟨eqToHom s.symm ≫ edgeFunctor (arrowAtOne b) ≫ eqToHom t,s,t,rfl⟩

theorem initialChoice (f : value F.val 1 ⟶ value G.val 1) (hf : Yoneda.free.{u,v} f)
    (he : Presentable.{v,u} (value E.val 1)) (b : Vertex (strong F E)) :
    ∃ (g : value G.val 1 ⟶ value E.val 1) (h : value F.val 1 ⟶ value E.val 1),
      Relations.Preserves.{v,u} g ∧ component (F := F) (G := E) b h ∧ NaturallyEquivalent (f ≫ g) h := by
  obtain ⟨κ,hκ⟩ := he.1
  have : (value E.val 1).Quasicategory := hκ.1
  obtain ⟨h,hh⟩ := component_exists b
  obtain ⟨g,hg,w⟩ := extend f hf he.2 h
  exact ⟨g,h,hg,hh,w⟩

end GeoVolumeTwo.MotDay.Restriction.Unary

namespace GeoVolumeTwo.MotDay.Restriction.Unary
open Mot Mot.Day MotYonedaFree Operations Transitions SSet
variable {A B T U : SSet.{v}} {n k : ℕ}

def tupleFamily (p : T ⟶ Mapping A B) (n : ℕ) : power A n ⊗ T ⟶ power B n :=
  collect fun i => (entry A n i ▷ T) ≫ uncurry p

lemma tuple_pre (p : T ⟶ Mapping A B) (a : U ⟶ T) (n : ℕ) :
    (power A n ◁ a) ≫ tupleFamily p n = tupleFamily (a ≫ p) n := by
  unfold tupleFamily
  rw [uncurry_natural_left]
  rfl

lemma tuple_name (f : A ⟶ B) (n : ℕ) :
    tupleFamily (name f) n = (ρ_ _).hom ≫ tuple f n := by
  rw [tupleFamily,name,uncurry_curry]
  rfl

variable (E : SymmetricMonoidal.{v}) (φ : Fin n → Option (Fin k))

def push (A : SSet.{v}) (E : SymmetricMonoidal.{v}) (φ : Fin n → Option (Fin k))
    (p : T ⟶ Mapping A (value E.val 1)) :
    power A n ⊗ T ⟶ value E.val k :=
  collect (fun j => (Core.select A φ j ▷ T) ≫
    tupleFamily p (Core.arity φ j) ≫ operation E _) ≫ chart E k

lemma push_pre (p : T ⟶ Mapping A (value E.val 1)) (a : U ⟶ T) :
    (power A n ◁ a) ≫ push A E φ p = push A E φ (a ≫ p) := by
  unfold push
  simp only [← tuple_pre]
  rfl

def assembled (A : SSet.{v}) (E : SymmetricMonoidal.{v}) (φ : Fin n → Option (Fin k)) :=
  curry (push A E φ (𝟙 _))

lemma named_model (g : A ⟶ value E.val 1) :
    (assembled A E φ).app _ (Named g) = Named (model E φ g) := by
  have h : name g ≫ assembled A E φ = name (model E φ g) := by
    apply uncurry_injective
    rw [assembled,uncurry_natural_left,uncurry_curry,push_pre,Category.comp_id]
    conv_rhs => rw [name,uncurry_curry]
    unfold push
    simp only [tuple_name]
    rfl
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (Opposite.op ⦋0⦌)) PUnit.unit

lemma model_pre (f : A ⟶ B) (g : B ⟶ value E.val 1) :
    tuple f n ≫ model E φ g = model E φ (f ≫ g) := rfl

lemma model_comparison {g h : A ⟶ value E.val 1} (w : NaturallyEquivalent g h) :
    NaturallyEquivalent (model E φ g) (model E φ h) := by
  unfold NaturallyEquivalent
  rw [← named_model,← named_model E φ h]
  exact transportIso (assembled A E φ) w

variable {E} {F G : SymmetricMonoidal.{v}}

theorem allTransitions
    (f : value F.val 1 ⟶ value G.val 1) (hf : Yoneda.free.{u,v} f)
    (he : Presentable.{v,u} (value E.val 1)) (hc : Compatible.{u,v} E)
    (b : Vertex (strong F E)) :
    ∃ g : value G.val 1 ⟶ value E.val 1,
      Relations.Preserves.{v,u} g ∧ (∃ h, component (F := F) (G := E) b h ∧ NaturallyEquivalent (f ≫ g) h) ∧ (∀ r, Linear.{u,v} (mixed E g r)) ∧
      ∀ {m l : ℕ} (ψ : Fin m → Option (Fin l)),
        ∃ d : value F.val m ⟶ value E.val l,
          Monoidal.Realizes (diagonal (F := F) (G := E) b ψ) d ∧
          NaturallyEquivalent d (segalMap F.val m ≫ tuple f m ≫ model E ψ g) := by
  obtain ⟨g,h,hg,hb,w⟩ := initialChoice f hf he b
  obtain ⟨_,_,_,diag⟩ := strongComparison b h hb
  refine ⟨g,hg,⟨h,hb,w⟩,mixedLinear E g hc hg,?_⟩
  intro m l ψ
  obtain ⟨d,hd,_,_,h'⟩ := diag ψ
  refine ⟨d,hd,?_⟩
  have r := model_comparison E ψ w
  have q := MotYonedaFree.whisker r (segalMap F.val m) (𝟙 _)
  rw [Category.comp_id,Category.comp_id] at q
  exact ⟨h'.some ≪≫ q.some.symm⟩

end GeoVolumeTwo.MotDay.Restriction.Unary

namespace GeoVolumeTwo.MotDay.Restriction.Unary
open Mot Mot.Day Operations Transitions
variable {F G E : SymmetricMonoidal.{v}} {n k l : ℕ}

lemma uniqueRealization {A B : SSet.{v}} {x : Relations.Arrow Categories.{v}}
    {p q : A ⟶ B} (hp : Monoidal.Realizes x p) (hq : Monoidal.Realizes x q) :
    p = q := by
  obtain ⟨a,b,rfl⟩ := hp
  obtain ⟨_,_,rfl⟩ := hq
  rfl

lemma splitComparison (j : Vertex (strong F G)) (b : Vertex (strong F E))
    (φ : Fin n → Option (Fin k)) (ψ : Fin k → Option (Fin l))
    {p : value G.val k ⟶ value E.val l} (hp : Matches j b ψ p)
    {r : value F.val n ⟶ value G.val k} {s : value F.val n ⟶ value E.val l}
    (hr : Monoidal.Realizes (diagonal (F := F) (G := G) j φ) r)
    (hs : Monoidal.Realizes (diagonal (F := F) (G := E) b (fun i => (φ i).bind ψ)) s) :
    NaturallyEquivalent s (r ≫ p) := by
  obtain ⟨f,hf⟩ := component_exists j
  obtain ⟨h,hh⟩ := component_exists b
  obtain ⟨a,ha,_,uj⟩ := strongComparison j f hf
  obtain ⟨c,hc,_,ub⟩ := strongComparison b h hh
  obtain ⟨r',er,lr,_⟩ := uj φ
  obtain ⟨s',es,ls,_⟩ := ub (fun i => (φ i).bind ψ)
  obtain ⟨d,hd,ld,_⟩ := ub ψ
  rw [uniqueRealization hr er,uniqueRealization hs es]
  have w := postNat (moveComp F.val φ ψ) (c l)
  have t := postNat lr p
  rw [Category.assoc] at w t
  exact chain ls (chain w (chain (preNat (chain (rev ld) (hp _ _ (ha k) hd)) _) (rev t)))

/-- A single choice works simultaneously on all diagonals, including the actual
unary functor (without changing coordinates) on the identity of arity one. -/
theorem matchingModels (j : Vertex (strong F G)) (f : value F.val 1 ⟶ value G.val 1)
    (hj : component (F := F) (G := G) j f) (hf : Yoneda.free.{u,v} f)
    (he : Presentable.{v,u} (value E.val 1)) (hc : Compatible.{u,v} E)
    (b : Vertex (strong F E)) :
    ∃ g : value G.val 1 ⟶ value E.val 1, Relations.Preserves.{v,u} g ∧
      (∀ r, Linear.{u,v} (mixed E g r)) ∧
      Matches j b (some : Fin 1 → Option (Fin 1)) g ∧
      ∀ {m r : ℕ} (ψ : Fin m → Option (Fin r)), Matches j b ψ (extensionModel (G := G) E g ψ) := by
  obtain ⟨g,hg,⟨h,hh,w⟩,lin,diag⟩ := allTransitions f hf he hc b
  obtain ⟨a,ha,coord,_⟩ := strongComparison j f hj
  refine ⟨g,hg,lin,?_,?_⟩
  · intro u d hu hd
    rw [uniqueRealization hu (unary j hj),uniqueRealization hd (unary b hh)]
    exact rev w
  intro m r ψ u d hu hd
  obtain ⟨d',hd',eq⟩ := diag ψ
  rw [uniqueRealization hd hd',uniqueRealization hu (ha m)]
  have z := postNat (coord m) (model E ψ g)
  simp only [Category.assoc] at z
  exact chain eq (rev z)

lemma afterMove (E : SymmetricMonoidal.{v}) (g : value G.val 1 ⟶ value E.val 1)
    (ψ : Fin k → Option (Fin l)) :
    NaturallyEquivalent (extensionModel (G := G) E g ψ)
      (segalMap G.val k ≫ tuple g k ≫ chart E k ≫ move E.val ψ) := by
  have h := preNat (transitionComparison E ψ) (tuple g k ≫ chart E k)
  let U := assemble ψ (fun j => operation E (Core.arity ψ j)) ≫ chart E l
  have w := preNat (postNat (chartRight E k) U) (tuple g k)
  simp only [Category.assoc,Category.id_comp] at w h
  exact preNat (rev (chain h w)) _

lemma modelComp (E : SymmetricMonoidal.{v}) (g : value G.val 1 ⟶ value E.val 1)
    (φ : Fin n → Option (Fin k)) (ψ : Fin k → Option (Fin l)) :
    NaturallyEquivalent (extensionModel (G := G) E g (fun i => (φ i).bind ψ))
      (extensionModel (G := G) E g φ ≫ move E.val ψ) := by
  have w := postNat (afterMove (G := G) E g φ) (move E.val ψ)
  simp only [Category.assoc] at w
  exact chain (afterMove E g _) (chain
    (preNat (preNat (preNat (moveComp E.val φ ψ) _) _) _) (rev w))

lemma projOne (G : SymmetricMonoidal.{v}) : projection G.val 1 0 = 𝟙 _ := by
  change move G.val (inert 1 0) = _
  have e : (inert 1 0 : Fin 1 → Option (Fin 1)) = some := by
    funext i
    fin_cases i
    rfl
  rw [e,moveId]

lemma unaryModel (E : SymmetricMonoidal.{v}) (g : value G.val 1 ⟶ value E.val 1) :
    NaturallyEquivalent (extensionModel (G := G) E g (some : Fin 1 → Option (Fin 1))) g := by
  have h := afterMove (G := G) E g (some : Fin 1 → Option (Fin 1))
  rw [moveId,Category.comp_id] at h
  have w := chartProjection E 1 0
  rw [projOne,Category.comp_id] at w
  refine chain h (chain (preNat (preNat w _) _) ?_)
  change NaturallyEquivalent (projection G.val 1 0 ≫ g) g
  rw [projOne,Category.id_comp]
  exact ⟨Iso.refl _⟩

lemma viaOperation (G : SymmetricMonoidal.{v}) (n : ℕ) :
    NaturallyEquivalent (move G.val (collapse n)) (segalMap G.val n ≫ operation G n) := by
  have w := postNat (chartLeft G n) (move G.val (collapse n))
  rw [Category.assoc,Category.id_comp] at w
  exact rev w

lemma onGenerators (j : Vertex (strong F G)) (f : value F.val 1 ⟶ value G.val 1)
    (hj : component (F := F) (G := G) j f) (b : Vertex (strong F E))
    (g : value G.val 1 ⟶ value E.val 1)
    (un : Matches j b (some : Fin 1 → Option (Fin 1)) g)
    (m : Matches j b (collapse n) (extensionModel (G := G) E g (collapse n))) :
    NaturallyEquivalent (tuple f n ≫ operation G n ≫ g) (tuple f n ≫ mixed E g n) := by
  obtain ⟨a,ha,coord,diag⟩ := strongComparison j f hj
  obtain ⟨r,hr,_,right,_⟩ := diag (collapse n)
  obtain ⟨s,hs⟩ := diagonalExists (F := F) (G := E) b (collapse n)
  have t := splitComparison j b (collapse n) (some : Fin 1 → Option (Fin 1)) un hr hs
  have p := postNat (chain right (preNat (viaOperation G n) (a n))) g
  have q := preNat (afterMove (G := G) E g (collapse n)) (a n)
  simp only [Category.assoc] at p
  have z := chain (rev p) (chain (rev t) (chain (m _ _ (ha n) hs) q))
  have cancel (u : power (value G.val 1) n ⟶ value E.val 1) :
      NaturallyEquivalent (chart F n ≫ a n ≫ segalMap G.val n ≫ u) (tuple f n ≫ u) := by
    have w := preNat (postNat (coord n) u) (chart F n)
    have v := postNat (chartRight F n) (tuple f n ≫ u)
    simp only [Category.assoc, Category.id_comp] at w v
    exact chain w v
  exact chain (rev (cancel _)) (chain (preNat z (chart F n)) (cancel _))

open MotYonedaFree MotYonedaFree.Transport SSet Opposite
lemma reflectIso {A B : SSet.{v}} {i : A ⟶ B} (hi : CategoricalEquivalence i)
    (x y : Vertex A)
    (w : Nonempty (HomotopyCategory.mk (i.app _ x) ≅ HomotopyCategory.mk (i.app _ y))) :
    Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) := by
  obtain ⟨r,h,_⟩ := hi
  exact ⟨(atPoint h x).some.symm ≪≫ (transportIso r w).some ≪≫ (atPoint h y).some⟩

lemma reflectOperation {A P D : SSet.{v}} (f : A ⟶ P)
    (hy : CategoricalEquivalence (restriction.{u,v} f D n))
    {p q : power P n ⟶ D} (hp : admissible.{u,v} P D n (Named p))
    (hq : admissible.{u,v} P D n (Named q))
    (w : NaturallyEquivalent (tuple f n ≫ p) (tuple f n ≫ q)) :
    NaturallyEquivalent p q := by
  have lift (a : power P n ⟶ D) (ha : admissible.{u,v} P D n (Named a)) :
      Named a ∈ (operations.{u,v} P D n).obj _ := by
    intro b
    have e : b = 𝟙 _ := Subsingleton.elim _ _
    rw [e,(Mapping (power P n) D).map_id]
    exact ha
  unfold NaturallyEquivalent at w
  rw [← namedPre,← namedPre (tuple f n) q] at w
  exact transportIso (operations.{u,v} P D n).ι
    (reflectIso hy ⟨_,lift p hp⟩ ⟨_,lift q hq⟩ w)

lemma modelSquare (E : SymmetricMonoidal.{v}) (g : value G.val 1 ⟶ value E.val 1)
    (lin : ∀ r, NaturallyEquivalent (operation G r ≫ g) (mixed E g r))
    (φ : Fin n → Option (Fin k)) :
    NaturallyEquivalent (move G.val φ ≫ verticalModel (G := G) E g k)
      (extensionModel (G := G) E g φ) := by
  apply byProjection E
  intro o
  have h := preNat (chartProjection E k o) (move G.val φ ≫ segalMap G.val k ≫ tuple g k)
  have t := preNat (chartProjection E k o)
    (segalMap G.val n ≫ assemble φ (fun j => mixed E g (Core.arity φ j)))
  have z := postNat (transitionComparison G φ) (projection G.val k o)
  have v := preNat (chartProjection G k o)
    (segalMap G.val n ≫ assemble φ (fun j => operation G (Core.arity φ j)))
  simp only [Category.assoc,extensionModel,model,verticalModel] at h t z v ⊢
  have a := postNat (chain z v) g
  rw [Category.assoc,Category.assoc] at a
  refine chain h (chain a (chain ?_ (rev t)))
  exact preNat (preNat (lin (Core.arity φ o)) (Core.select _ φ o)) _

lemma beforeMove (E : SymmetricMonoidal.{v}) (g : value G.val 1 ⟶ value E.val 1)
    (lin : ∀ r, NaturallyEquivalent (operation G r ≫ g) (mixed E g r))
    (φ : Fin n → Option (Fin k)) (ψ : Fin k → Option (Fin l)) :
    NaturallyEquivalent (extensionModel (G := G) E g (fun i => (φ i).bind ψ))
      (move G.val φ ≫ extensionModel (G := G) E g ψ) := by
  have w := postNat (moveComp G.val φ ψ) (verticalModel (G := G) E g l)
  rw [Category.assoc] at w
  exact chain (rev (modelSquare E g lin _)) (chain w (preNat (modelSquare E g lin ψ) _))

lemma uniqueExtension (f : value F.val 1 ⟶ value G.val 1)
    (hf : Yoneda.free.{u,v} f) (he : Presentable.{v,u} (value E.val 1))
    {g p : value G.val 1 ⟶ value E.val 1}
    (hg : Relations.Preserves.{v,u} g) (hp : Relations.Preserves.{v,u} p)
    (w : NaturallyEquivalent (f ≫ g) (f ≫ p)) : NaturallyEquivalent g p := by
  let P := value G.val 1
  let D := value E.val 1
  have : D.Quasicategory := valueQuasi E 1
  have lift (a : P ⟶ D) (ha : Relations.Preserves.{v,u} a) :
      Named a ∈ (Yoneda.colimitFunctors.{u,v} P D).obj _ := by
    intro b
    have e : b = 𝟙 _ := Subsingleton.elim _ _
    rw [e,(Mapping P D).map_id]
    change Relations.Preserves.{v,u} (unname (Named a))
    rw [unnameNamed]
    exact ha
  unfold NaturallyEquivalent at w
  rw [← namedPre,← namedPre f p] at w
  exact transportIso (Yoneda.colimitFunctors.{u,v} P D).ι
    (reflectIso (hf D he.2) ⟨_,lift g hg⟩ ⟨_,lift p hp⟩ w)

lemma compareExisting (b : Vertex (strong G E)) {p g : value G.val 1 ⟶ value E.val 1}
    (hp : component (F := G) (G := E) b p) (w : NaturallyEquivalent p g)
    (φ : Fin n → Option (Fin k)) :
    ∃ d, Monoidal.Realizes (diagonal (F := G) (G := E) b φ) d ∧
      NaturallyEquivalent d (extensionModel (G := G) E g φ) := by
  obtain ⟨_,_,_,diag⟩ := strongComparison b p hp
  obtain ⟨d,hd,_,_,s⟩ := diag φ
  exact ⟨d,hd,chain s (preNat (model_comparison E φ w) _)⟩

/-- Reflect the comparison on free generators through the full subcategory
of separately colimit-preserving operations. -/
lemma operationComparison (j : Vertex (strong F G)) (f : value F.val 1 ⟶ value G.val 1)
    (hj : component (F := F) (G := G) j f) (hc : Compatible.{u,v} G)
    (b : Vertex (strong F E)) (g : value G.val 1 ⟶ value E.val 1)
    (hg : Relations.Preserves.{v,u} g) (lin : Linear.{u,v} (mixed E g n))
    (un : Matches j b (some : Fin 1 → Option (Fin 1)) g)
    (m : Matches j b (collapse n) (extensionModel (G := G) E g (collapse n)))
    (hy : CategoricalEquivalence (restriction.{u,v} f (value E.val 1) n)) :
    NaturallyEquivalent (operation G n ≫ g) (mixed E g n) := by
  refine reflectOperation f hy ?_ ?_ (onGenerators j f hj b g un m)
  · rw [Substitution.admissibleLinear, unnameNamed]
    intro i a hi ha
    rw [← Category.assoc]
    exact preservesComp (operationLinear G hc n i a hi ha) hg
  · rw [Substitution.admissibleLinear, unnameNamed]
    exact lin

/-- Choose the extension once, then compare every pointed composite and every
other preserving extension with that choice. -/
theorem extensionModels : Expected.extensionModels.{u,v} := by
  intro F G E j f hj hf hc he ce hy b
  obtain ⟨g,hg,lin,un,m⟩ := matchingModels j f hj hf he ce b
  haveI : (value E.val 1).Quasicategory := valueQuasi E 1
  have cmp (r : ℕ) : NaturallyEquivalent (operation G r ≫ g) (mixed E g r) :=
    operationComparison j f hj hc b g hg (lin r) un (m _) (hy _ he.2 r)
  have agrees (h : value F.val 1 ⟶ value E.val 1) (hh : component (F := F) (G := E) b h) :
      NaturallyEquivalent h (f ≫ g) :=
    un _ _ (unary j hj) (unary b hh)
  obtain ⟨h,hh⟩ := component_exists b
  refine ⟨g,hg,⟨h,hh,rev (agrees h hh)⟩,lin,cmp,unaryModel E g,?_,?_⟩
  · intro n k l φ ψ
    refine ⟨beforeMove E g cmp φ ψ, modelComp E g φ ψ, ?_⟩
    intro r s hr hs
    exact splitComparison j b φ ψ (m ψ) hr hs
  · intro p hp a ha w
    have eq : NaturallyEquivalent p g :=
      uniqueExtension (F := F) (G := G) (E := E) f hf he hp hg (chain w (agrees a ha))
    refine ⟨eq,?_⟩
    intro c hcp n k ψ
    exact compareExisting c hcp eq ψ

end GeoVolumeTwo.MotDay.Restriction.Unary
