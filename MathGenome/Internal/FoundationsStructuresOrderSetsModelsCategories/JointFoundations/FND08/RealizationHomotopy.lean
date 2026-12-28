import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.RealizationHomotopy
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Simplicial
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.HigherHomotopy

noncomputable section
open CategoryTheory MonoidalCategory CartesianMonoidalCategory Convexity Limits
open scoped Simplicial
namespace JointFoundations.FND08
universe u
open Specs.JointFoundations.FND08 (chart prismMap)
open P202Specs.Topology P202.Topology Function

theorem affineWeights : Specs.JointFoundations.FND08.affineWeights := by
  intro m n f t j
  simp [StdSimplex.map, Finsupp.mapDomain_apply, Finsupp.sum_fintype, Finsupp.single_apply]

theorem realizationAdjunction : Specs.JointFoundations.FND08.realizationAdjunction.{u} :=
  ⟨⟨sSetTopAdj⟩, ⟨SSet.toTopSimplex⟩, sSetTopAdj_unit_app_app_down, inferInstance⟩

theorem singularHomotopy : Specs.JointFoundations.FND08.singularHomotopy.{u} :=
  fun h => ⟨TopCat.Homotopy.toSSet h⟩

theorem basepointTransport : Specs.JointFoundations.FND08.basepointTransport.{u} :=
  ⟨movingCubeLift, higherBasepointTransport, higherUnbasedHomotopy⟩

set_option backward.isDefEq.respectTransparency false in
theorem realizationQuotient : Specs.JointFoundations.FND08.realizationQuotient.{u} := by
  intro X
  have formula (T : TopCat.{u}) (g : |X| ⟶ T) (n) (a : X.obj n) :
      (((sSetTopAdj.homEquiv X T) g).app n a).down = chart X a ≫ g := by
    unfold chart
    rw [← sSetTopAdj_unit_app_app_down]
    rfl
  constructor
  · intro m n f a
    unfold chart
    rw [← sSetTopAdj_unit_app_app_down, ← sSetTopAdj_unit_app_app_down]
    have h := NatTrans.naturality_apply (sSetTopAdj.unit.app X) f.op a
    exact congrArg (fun b : (TopCat.toSSet.obj |X|).obj (.op m) => b.down) h
  intro T c hc
  let b : X ⟶ TopCat.toSSet.obj T :=
    { app := fun n => ↾fun a => ULift.up (c n a)
      naturality := by
        intro m n f
        apply ConcreteCategory.hom_ext; intro a
        exact congrArg ULift.up (hc f.unop a) }
  let e := sSetTopAdj.homEquiv X T
  have iff (g : |X| ⟶ T) : (∀ n (a : X.obj n), chart X a ≫ g = c n a) ↔ e g = b := by
    constructor
    · intro h
      ext n : 1; apply ConcreteCategory.hom_ext; intro a
      apply ULift.down_injective
      exact (formula T g n a).trans (h n a)
    · intro h n a
      rw [← formula]
      change ((e g).app n a).down = _
      rw [h]
      rfl
  exact ⟨e.symm b, (iff _).2 (e.apply_symm_apply _), fun g h =>
    e.injective (((iff g).1 h).trans (e.apply_symm_apply b).symm)⟩

variable {X Y Z : TopCat.{u}}

/-- MathGenome uses the opposite multiplication. The next lemma transports bijectivity back to the upstream cube convention via op and unop. -/
abbrev inducedPi (f : X ⟶ Y) (n : ℕ) (x : X) :=
  higherInduced n (⟨f.hom, rfl⟩ : PointedMap X Y x (f x))

lemma weak_iff (f : X ⟶ Y) : TopologicalWeakEquivalence f ↔
    Bijective (componentMap f.hom) ∧ ∀ n x, Bijective (inducedPi f n x) := by
  constructor
  · rintro ⟨⟨e,h⟩, H⟩
    constructor
    · have he : componentMap f.hom = e := funext fun a =>
        Quotient.inductionOn a fun x => (h x).symm
      rw [he]
      exact e.bijective
    intro n x
    obtain ⟨E,hE⟩ := H n x
    have eq : ⇑(inducedPi f n x) = MulOpposite.op ∘ E ∘ MulOpposite.unop := by
      funext a
      obtain ⟨p,rfl⟩ := cubeClass_surjective a
      exact congrArg MulOpposite.op (hE p).symm
    rw [eq]
    exact MulOpposite.opEquiv.bijective.comp (E.bijective.comp MulOpposite.opEquiv.symm.bijective)
  · rintro ⟨h,H⟩
    refine ⟨⟨Equiv.ofBijective _ h, fun _ => rfl⟩, fun n x => ?_⟩
    let F := rawHigherMap n (⟨f.hom,rfl⟩ : PointedMap X Y x (f x))
    have hb : Bijective F := MulOpposite.opEquiv.symm.bijective.comp
      ((H n x).comp MulOpposite.opEquiv.bijective)
    exact ⟨MulEquiv.ofBijective F hb, fun _ => rfl⟩

/-- Postcomposition carries a moving cube along the image path. The resulting commutative square transports bijectivity to the new basepoint. -/
lemma pi_change (f : X ⟶ Y) (n : ℕ) {x y : X} (d : Path x y) :
    Bijective (inducedPi f n x) → Bijective (inducedPi f n y) := by
  intro h
  let e := CubeCollar.equiv (n := n) d
  let E := CubeCollar.equiv (n := n) (d.map f.hom.continuous)
  have eq : inducedPi f n y ∘ e = E ∘ inducedPi f n x := by
    funext a
    obtain ⟨p,rfl⟩ := cubeClass_surjective a
    let H := CubeCollar.lift d p
    apply Eq.symm
    apply CubeCollar.class_eq_of_moving (d := d.map f.hom.continuous)
      (a := MapBasedCube f _ x p) (b := MapBasedCube f _ y (CubeCollar.cube d p))
    exact { toHomotopy := (ContinuousMap.Homotopy.refl f.hom).comp H.toHomotopy
            boundary := fun t z hz => congrArg f (H.boundary t z hz) }
  apply (Bijective.of_comp_iff _ e.bijective).mp
  rw [eq]
  exact E.bijective.comp h

lemma pi_comp (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) (x : X) :
    ⇑(inducedPi (f ≫ g) n x) = inducedPi g n (f x) ∘ inducedPi f n x := by
  funext a
  obtain ⟨p,rfl⟩ := cubeClass_surjective a
  rfl

lemma topTwo (f : X ⟶ Y) (g : Y ⟶ Z) :
    let A := TopologicalWeakEquivalence f
    let B := TopologicalWeakEquivalence g
    let C := TopologicalWeakEquivalence (f ≫ g)
    (A → B → C) ∧ (A → C → B) ∧ (B → C → A) := by
  dsimp only
  rw [weak_iff, weak_iff, weak_iff]
  have comp : componentMap (f ≫ g).hom = componentMap g.hom ∘ componentMap f.hom :=
    funext fun z => Quotient.inductionOn z fun _ => rfl
  rw [comp]
  refine ⟨fun a b => ⟨b.1.comp a.1, fun n x => ?_⟩,
    fun a c => ⟨(Bijective.of_comp_iff _ a.1).mp c.1, fun n y => ?_⟩,
    fun b c => ⟨(Bijective.of_comp_iff' b.1 _).mp c.1, fun n x => ?_⟩⟩
  · rw [pi_comp]
    exact (b.2 n _).comp (a.2 n x)
  · obtain ⟨z,hz⟩ := a.1.2 (.mk y)
    obtain ⟨x,rfl⟩ := Quotient.mk_surjective z
    obtain ⟨d⟩ := (higherComponents.{u,u}.1 Y (f x) y).mp hz
    apply pi_change g n d
    apply (Bijective.of_comp_iff _ (a.2 n x)).mp
    rw [← pi_comp]
    exact c.2 n x
  · apply (Bijective.of_comp_iff' (b.2 n (f x)) _).mp
    rw [← pi_comp]
    exact c.2 n x

theorem weakTwoOfThree : Specs.JointFoundations.FND08.weakTwoOfThree.{u} := by
  intro X Y Z f g
  dsimp only [WeakHomotopyEquivalence, Specs.JointFoundations.FND08.WeakHomotopyEquivalence]
  rw [Functor.map_comp]
  exact topTwo _ _

lemma weak_of_homotopic_id (f : X ⟶ X) (H : TopCat.Homotopy f (𝟙 X)) :
    TopologicalWeakEquivalence f := by
  apply (weak_iff _).2
  constructor
  · rw [higherComponents.2 X X f.hom (ContinuousMap.id X) ⟨H⟩]
    have eq : componentMap (ContinuousMap.id X) = id := funext fun z =>
      Quotient.inductionOn z fun _ => rfl
    rw [eq]
    exact bijective_id
  intro n x
  obtain ⟨E,_,he⟩ := higherUnbasedHomotopy n X X f.hom (ContinuousMap.id X) H x
  apply (Bijective.of_comp_iff' E.bijective _).mp
  have eq : E ∘ inducedPi f n x = id := by
    funext a
    obtain ⟨p,rfl⟩ := cubeClass_surjective a
    exact DFunLike.congr_fun he (cubeClass p)
  rw [eq]
  exact bijective_id

private lemma cancel_bij {A B C D : Type*} {f : A → B} {g : B → C} {h : C → D}
    (a : Bijective (g ∘ f)) (b : Bijective (h ∘ g)) : Bijective f := by
  refine ⟨a.1.of_comp, fun y => ?_⟩
  obtain ⟨x,hx⟩ := a.2 (g y)
  exact ⟨x, b.1.of_comp hx⟩

lemma topWeakOfInverse (f : X ⟶ Y) (g : Y ⟶ X) (h : TopCat.Homotopy (f ≫ g) (𝟙 X))
    (k : TopCat.Homotopy (g ≫ f) (𝟙 Y)) : TopologicalWeakEquivalence f := by
  have a := (weak_iff _).1 (weak_of_homotopic_id _ h)
  have b := (weak_iff _).1 (weak_of_homotopic_id _ k)
  apply (weak_iff _).2
  constructor
  · have c (U V : TopCat.{u}) (p : U ⟶ V) (q : V ⟶ U) :
        componentMap (p ≫ q).hom = componentMap q.hom ∘ componentMap p.hom :=
      funext fun z => Quotient.inductionOn z fun _ => rfl
    exact cancel_bij ((c X Y f g) ▸ a.1 : Bijective (componentMap g.hom ∘ componentMap f.hom))
      ((c Y X g f) ▸ b.1 : Bijective (componentMap f.hom ∘ componentMap g.hom))
  intro n x
  have ha := a.2 n x
  have hb := b.2 n (f x)
  rw [pi_comp] at ha hb
  exact cancel_bij ha hb

lemma prism_natural {P Q : SSet.{u}} (f : P ⟶ Q) :
    Realization.map (f ▷ Δ[1]) ≫ prismMap Q = prismMap P ≫ Realization.map f ▷ TopCat.I := by
  unfold prismMap
  apply CartesianMonoidalCategory.hom_ext <;> simp [← Functor.map_comp]
  rw [← Category.assoc, ← Functor.map_comp]
  simp

lemma prism_end₀ (P : SSet.{u}) :
    Realization.map (SSet.ι₀ (X := P)) ≫ prismMap P = TopCat.ι₀ := by
  unfold prismMap
  apply CartesianMonoidalCategory.hom_ext
  · simp [← Functor.map_comp]
  rw [Category.assoc, lift_snd, ← Category.assoc, ← Functor.map_comp, SSet.ι₀_snd, TopCat.ι₀_snd]
  let p : P ⟶ Δ[0] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)
  have eq : (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : P ⟶ Δ[1]) =
      p ≫ SSet.stdSimplex.δ 1 := by
    ext n x
    rfl
  rw [eq, Functor.map_comp, Category.assoc]
  apply ConcreteCategory.hom_ext; intro x
  change TopCat.stdSimplexHomeomorphI
    (⦋1⦌.toTopHomeo (SSet.toTop.map (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2))) (Realization.map p x))) = 0
  rw [SimplexCategory.toTopHomeo_naturality_apply,
    Subsingleton.elim (⦋0⦌.toTopHomeo _) (StdSimplex.single 0), StdSimplex.map_single]
  exact TopCat.stdSimplexHomeomorphI_vertex_zero

lemma prism_end₁ (P : SSet.{u}) :
    Realization.map (SSet.ι₁ (X := P)) ≫ prismMap P = TopCat.ι₁ := by
  unfold prismMap
  apply CartesianMonoidalCategory.hom_ext
  · simp [← Functor.map_comp]
  rw [Category.assoc, lift_snd, ← Category.assoc, ← Functor.map_comp, SSet.ι₁_snd, TopCat.ι₁_snd]
  let p : P ⟶ Δ[0] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)
  have eq : (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) : P ⟶ Δ[1]) =
      p ≫ SSet.stdSimplex.δ 0 := by
    ext n x
    rfl
  rw [eq, Functor.map_comp, Category.assoc]
  apply ConcreteCategory.hom_ext; intro x
  change TopCat.stdSimplexHomeomorphI
    (⦋1⦌.toTopHomeo (SSet.toTop.map (SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2))) (Realization.map p x))) = 1
  rw [SimplexCategory.toTopHomeo_naturality_apply,
    Subsingleton.elim (⦋0⦌.toTopHomeo _) (StdSimplex.single 0), StdSimplex.map_single]
  exact TopCat.stdSimplexHomeomorphI_vertex_one

def realize_with_prism (P Q : SSet.{u}) [IsIso (prismMap P)] {f g : P ⟶ Q}
    (H : SSet.Homotopy f g) : TopCat.Homotopy (Realization.map f) (Realization.map g) := by
  let k := inv (prismMap P) ≫ Realization.map H.h
  have h₀ : TopCat.ι₀ ≫ k = Realization.map f := by
    unfold k
    rw [← prism_end₀, Category.assoc, IsIso.hom_inv_id_assoc, ← Functor.map_comp, H.h₀]
  have h₁ : TopCat.ι₁ ≫ k = Realization.map g := by
    unfold k
    rw [← prism_end₁, Category.assoc, IsIso.hom_inv_id_assoc, ← Functor.map_comp, H.h₁]
  exact { toFun := fun t => k (t.2, TopCat.I.homeomorph.symm t.1)
          continuous_toFun := k.hom.continuous.comp
            (continuous_snd.prodMk (TopCat.I.homeomorph.symm.continuous.comp continuous_fst))
          map_zero_left := fun x => ConcreteCategory.congr_hom h₀ x
          map_one_left := fun x => ConcreteCategory.congr_hom h₁ x }

lemma homotopy_of_prisms (hp : ∀ P : SSet.{u}, IsIso (prismMap P)) :
    Specs.JointFoundations.FND08.realizationHomotopy.{u} := by
  intro P Q f g h
  induction h with
  | rel a b H => exact H.map (realize_with_prism P Q)
  | refl a => exact ⟨TopCat.Homotopy.refl _⟩
  | symm _ _ _ ih => exact ih.map ContinuousMap.Homotopy.symm
  | trans _ _ _ _ _ ih ik => exact ⟨ih.some.trans ik.some⟩

lemma weak_of_realization_homotopy (hp : Specs.JointFoundations.FND08.realizationHomotopy.{u}) :
    Specs.JointFoundations.FND08.homotopyEquivalenceWeak.{u} := by
  rintro P Q f ⟨g,h,k⟩
  have a := hp h
  have b := hp k
  rw [Functor.map_comp, CategoryTheory.Functor.map_id] at a
  rw [Functor.map_comp, CategoryTheory.Functor.map_id] at b
  exact topWeakOfInverse _ _ a.some b.some

def intervalMaps : TopCat.{u} ⥤ TopCat.{u} where
  obj A := TopCat.of C(TopCat.I.{u}, A)
  map f := TopCat.ofHom ⟨fun g => f.hom.comp g, by fun_prop⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def intervalAdj : tensorRight TopCat.I.{u} ⊣ intervalMaps :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun A B =>
      { toFun := fun f => TopCat.ofHom (ContinuousMap.curry (X := A) (Y := TopCat.I) (Z := B) f.hom)
        invFun := fun g => TopCat.ofHom (ContinuousMap.uncurry (X := A) (Y := TopCat.I) (Z := B) g.hom)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    homEquiv_naturality_left_symm := fun _ _ => rfl
    homEquiv_naturality_right := fun _ _ => rfl }

lemma iso_on_colimit {J : Type u} [Category.{0} J] {K : J ⥤ SSet.{u}}
    {c : Cocone K} (hc : IsColimit c)
    {F G : SSet.{u} ⥤ TopCat.{u}} [PreservesColimit K F] [PreservesColimit K G]
    (t : F ⟶ G) (h : ∀ j, IsIso (t.app (K.obj j))) : IsIso (t.app c.pt) := by
  let e : K ⋙ F ≅ K ⋙ G := NatIso.ofComponents (fun j => asIso (t.app (K.obj j)))
    (fun f => t.naturality (K.map f))
  let a := isColimitOfPreserves F hc
  let b := (IsColimit.precomposeHomEquiv e _).symm (isColimitOfPreserves G hc)
  have eq : t.app c.pt = (a.coconePointUniqueUpToIso b).hom := by
    apply a.hom_ext
    intro j
    rw [IsColimit.comp_coconePointUniqueUpToIso_hom]
    exact t.naturality (c.ι.app j)
  rw [eq]
  infer_instance

/-- Both functors preserve the canonical colimit of representables. The interval adjunction supplies this property on the topological side. -/
lemma prism_of_standard
    (h : ∀ n : SimplexCategory, IsIso (prismMap (SSet.stdSimplex.{u}.obj n)))
    (P : SSet.{u}) : IsIso (prismMap P) := by
  let := intervalAdj.{u}.isLeftAdjoint
  let t : tensorRight (Δ[1] : SSet.{u}) ⋙ Realization ⟶ Realization ⋙ tensorRight TopCat.I :=
    { app := prismMap
      naturality := fun _ _ f => prism_natural f }
  let c := Presheaf.tautologicalCocone'.{u} P
  change IsIso (t.app c.pt)
  refine iso_on_colimit (c := c) (Presheaf.isColimitTautologicalCocone'.{u} P) t ?_
  intro j
  exact h j.left

namespace Stair
open SSet.prodStdSimplex₁
abbrev D (n : ℕ) := StdSimplex ℝ (Fin (n+1))
variable {n : ℕ}

lemma redirect {A : Type} (w : A →₀ ℝ) (f : A → A) (a : A)
    (h : ∀ b, b ≠ a → f b = b) :
    w.mapDomain f = w - Finsupp.single a (w a) + Finsupp.single (f a) (w a) := by
  have eq : (w.erase a).mapDomain f = w.erase a := by
    conv => rhs; rw [← Finsupp.mapDomain_id (v := w.erase a)]
    unfold Finsupp.mapDomain Finsupp.sum
    apply Finset.sum_congr rfl
    intro b hb
    dsimp only
    rw [h b (by rintro rfl; simp at hb)]
    rfl
  have e := Finsupp.erase_add_single a w
  conv => lhs; rw [← e, Finsupp.mapDomain_add, eq, Finsupp.mapDomain_single]
  rw [← eq_sub_iff_add_eq.mpr e]

abbrev timeFn (j : Fin (n+2)) (k : Fin (n+1)) : Fin 2 :=
  SSet.stdSimplex.objMk₁.{0} j k

/-- Time at the seam indexed by j is the total mass of vertices with index at least j. -/
def time (j : Fin (n+2)) (x : D n) : ℝ :=
  (x.weights.mapDomain (timeFn j)) 1

abbrev base (i : Fin (n+1)) (t : D (n+1)) : D n := t.map i.predAbove
abbrev level (i : Fin (n+1)) (t : D (n+1)) := time i.succ.castSucc t

/-- Merging the split pair and reinserting zero at the first position moves exactly one weight to its successor. -/
lemma recover (i : Fin (n+1)) (t : D (n+1)) :
    ((base i t).map i.castSucc.succAbove).weights =
    t.weights - Finsupp.single i.castSucc (t.weights i.castSucc) +
      Finsupp.single i.succ (t.weights i.castSucc) := by
  change Finsupp.mapDomain _ (Finsupp.mapDomain _ _) = _
  rw [← Finsupp.mapDomain_comp, redirect _ (i.castSucc.succAbove ∘ i.predAbove) i.castSucc (fun _ h => Fin.succAbove_predAbove h)]
  simp

lemma recover' (i : Fin (n+1)) (t : D (n+1)) :
    ((base i t).map i.succ.succAbove).weights =
    t.weights - Finsupp.single i.succ (t.weights i.succ) +
      Finsupp.single i.castSucc (t.weights i.succ) := by
  change Finsupp.mapDomain _ (Finsupp.mapDomain _ _) = _
  rw [← Finsupp.mapDomain_comp, redirect _ (i.succ.succAbove ∘ i.predAbove)
    i.succ (fun _ h => Fin.succ_succAbove_predAbove h)]
  simp

lemma at_zero (i : Fin (n+1)) : timeFn i.succ.castSucc i.castSucc = 0 :=
  SSet.stdSimplex.objMk₁_of_castSucc_lt _ _ (by simp)
lemma at_one (i : Fin (n+1)) : timeFn i.succ.castSucc i.succ = 1 :=
  SSet.stdSimplex.objMk₁_of_le_castSucc _ _ le_rfl

lemma upper_face (i : Fin (n+1)) (x : D n) :
    level i (x.map i.castSucc.succAbove) = time i.castSucc x := by
  have e : timeFn i.succ.castSucc ∘ i.castSucc.succAbove = timeFn i.castSucc := by
    have h := SSet.stdSimplex.δ_objMk₁_of_lt.{0} i.succ.castSucc i.castSucc (by simp)
    rw [show i.succ.castSucc.pred (by simp) = i.castSucc by rfl] at h
    exact congrArg (fun a : (Δ[1] : SSet.{0}) _⦋n⦌ => fun k => a k) h
  unfold level time
  simp only [StdSimplex.map, ← Finsupp.mapDomain_comp, e]

lemma lower_face (i : Fin (n+1)) (x : D n) :
    level i (x.map i.succ.succAbove) = time i.succ x := by
  have e : timeFn i.succ.castSucc ∘ i.succ.succAbove = timeFn i.succ := by
    have h := SSet.stdSimplex.δ_objMk₁_of_le.{0} i.succ.castSucc i.succ le_rfl
    rw [Fin.castPred_castSucc] at h
    exact congrArg (fun a : (Δ[1] : SSet.{0}) _⦋n⦌ => fun k => a k) h
  unfold level time
  simp only [StdSimplex.map, ← Finsupp.mapDomain_comp, e]

lemma upper (i : Fin (n+1)) (t : D (n+1)) :
    time i.castSucc (base i t) = level i t + t.weights i.castSucc := by
  rw [← upper_face]
  unfold level time
  rw [recover i t]
  simp only [ Finsupp.mapDomain_add, Finsupp.mapDomain_sub,
    Finsupp.mapDomain_single, at_zero, at_one]
  simp

lemma lower (i : Fin (n+1)) (t : D (n+1)) :
    time i.succ (base i t) = level i t - t.weights i.succ := by
  rw [← lower_face]
  unfold level time
  rw [recover' i t]
  simp only [ Finsupp.mapDomain_add, Finsupp.mapDomain_sub,
    Finsupp.mapDomain_single, at_zero, at_one]
  simp

lemma upper_base (i : Fin (n+1)) (x : D n) : base i (x.map i.castSucc.succAbove) = x := by
  unfold base
  rw [← StdSimplex.map_comp, show i.predAbove ∘ i.castSucc.succAbove = id from
    funext (Fin.predAbove_succAbove i)]
  simp

lemma width (i : Fin (n+1)) (x : D n) :
    time i.succ x = time i.castSucc x - x.weights i := by
  have h := lower i (x.map i.castSucc.succAbove)
  have w : (x.map i.castSucc.succAbove).weights i.succ = x.weights i := by
    simpa only [Fin.succAbove_castSucc_self] using!
      (Finsupp.mapDomain_apply_of_injective (f := i.castSucc.succAbove)
        Fin.succAbove_right_injective x.weights i)
  rw [upper_base, upper_face, w] at h
  exact h

/-- Start on the upper face and move the excess time from the second copy of vertex i to the first. The width formula ensures nonnegativity. -/
lemma slice (i : Fin (n+1)) (x : D n) (s : ℝ)
    (lo : time i.succ x ≤ s) (hi : s ≤ time i.castSucc x) :
    ∃ t, base i t = x ∧ level i t = s := by
  let a := time i.castSucc x - s
  have ha : 0 ≤ a := sub_nonneg.mpr hi
  rw [width] at lo
  have hb : a ≤ x.weights i := sub_le_comm.mp lo
  let y := x.map i.castSucc.succAbove
  have w : y.weights i.succ = x.weights i := by
    simpa only [Fin.succAbove_castSucc_self] using!
      (Finsupp.mapDomain_apply_of_injective (f := i.castSucc.succAbove)
        Fin.succAbove_right_injective x.weights i)
  let z := y.weights - Finsupp.single i.succ a + Finsupp.single i.castSucc a
  have proj : z.mapDomain i.predAbove = x.weights := by
    have h : y.weights.mapDomain i.predAbove = x.weights :=
      congrArg StdSimplex.weights (upper_base i x)
    unfold z
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_sub, Finsupp.mapDomain_single,
      Finsupp.mapDomain_single, h, Fin.predAbove_castSucc_self, Fin.predAbove_succ_self,
      sub_add_cancel]
  have hn : 0 ≤ z := by
    apply add_nonneg _ (Finsupp.single_nonneg.mpr ha)
    apply sub_nonneg.mpr
    intro j
    by_cases h : i.succ = j
    · subst j; simpa [w] using hb
    · simp [h]
  have ht : z.sum (fun _ r => r) = 1 := by
    have h := congrArg (fun v : Fin (n+1) →₀ ℝ => v.sum fun _ r => r) proj
    simpa [Finsupp.sum_mapDomain_index] using h
  refine ⟨⟨z,hn,ht⟩, ?_, ?_⟩
  · exact StdSimplex.ext (by exact proj)
  · change z.mapDomain (timeFn i.succ.castSucc) 1 = s
    unfold z
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_sub, Finsupp.mapDomain_single,
      Finsupp.mapDomain_single, at_zero, at_one, Finsupp.add_apply, Finsupp.sub_apply]
    change level i y - _ + _ = s
    unfold y
    rw [upper_face]
    simp [a]

lemma decreasing (x : D n) : Antitone (fun j => time j x) := by
  apply Fin.antitone_iff_succ_le.mpr
  intro i
  exact (width i x).le.trans (sub_le_self _ (x.nonneg i))

lemma choose_slice (x : D n) (s : unitInterval) :
    ∃ i : Fin (n+1), ∃ t, base i t = x ∧ level i t = s.val := by
  have h0 : time 0 x = 1 := by
    have h : timeFn (n := n) 0 = fun _ => 1 :=
      funext fun j => SSet.stdSimplex.objMk₁_of_le_castSucc _ j (Fin.zero_le _)
    change (x.map (timeFn 0)).weights 1 = 1
    rw [h, StdSimplex.map_const]
    simp
  have h1 : time (Fin.last _) x = 0 := by
    have h : timeFn (n := n) (Fin.last _) = fun _ => 0 :=
      funext fun j => SSet.stdSimplex.objMk₁_of_castSucc_lt _ j (Fin.castSucc_lt_last _)
    change (x.map (timeFn (Fin.last _))).weights 1 = 0
    rw [h, StdSimplex.map_const]
    simp
  by_contra! h
  have all (j : Fin (n+2)) : s.val ≤ time j x := by
    induction j using Fin.induction with
    | zero => rw [h0]; exact s.property.2
    | succ i ih =>
      by_contra! lt
      obtain ⟨t,ht,he⟩ := slice i x s.val lt.le ih
      exact h i t ht he
  obtain ⟨t,ht,he⟩ := slice (Fin.last n) x s.val (by rw [Fin.succ_last,h1]; exact s.property.1)
    (all _)
  exact h _ t ht he

lemma chart_cover (P : SSet.{u}) (x : |P|) :
    ∃ (m : SimplexCategoryᵒᵖ) (a : P.obj m) (t : SimplexCategory.toTop.obj m.unop),
      chart P a t = x := by
  let R : Set |P| := {z | ∃ (m : SimplexCategoryᵒᵖ) (a : P.obj m)
    (t : SimplexCategory.toTop.obj m.unop), chart P a t = z}
  let T := TopCat.of R
  let inc : T ⟶ |P| := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let c (m) (a : P.obj m) : SimplexCategory.toTop.obj m.unop ⟶ T :=
    TopCat.ofHom ⟨fun t => ⟨chart P a t,m,a,t,rfl⟩,
      (chart P a).hom.continuous.subtype_mk _⟩
  obtain ⟨h,q⟩ := realizationQuotient P
  obtain ⟨g,hg,_⟩ := q T c (by
    intro m n f a
    apply ConcreteCategory.hom_ext
    intro t
    exact Subtype.ext (ConcreteCategory.congr_hom (h f a) t))
  have e : g ≫ inc = 𝟙 _ :=
    (q |P| (fun _ a => chart P a) h).unique
      (fun m a => by rw [← Category.assoc,hg]; rfl) (fun _ _ => Category.comp_id _)
  exact ⟨_,_,_,(g x).property.choose_spec.choose_spec.choose_spec.trans
    (ConcreteCategory.congr_hom e x)⟩

abbrev prism (n : ℕ) : SSet.{u} := Δ[n] ⊗ Δ[1]
def stair (i : Fin (n+1)) (t : D (n+1)) : |prism.{u} n| :=
  chart (prism n) (nonDegenerateEquiv i).val (ULift.up t)
def seam (j : Fin (n+2)) (x : D n) : |prism.{u} n| :=
  chart (prism n) (codimOneSimplex j).val (ULift.up x)

lemma cover (z : |prism.{u} n|) : ∃ i t, stair i t = z := by
  obtain ⟨m,a,t,rfl⟩ := chart_cover _ z
  have h : a ∈ (filtration.{u} (Fin.last n)).obj m := by rw [filtration_last]; trivial
  simp only [filtration, CategoryTheory.Subfunctor.iSup_obj, Set.mem_iUnion] at h
  obtain ⟨i,hi⟩ := h
  obtain ⟨f,rfl⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).mp hi
  rw [(realizationQuotient _).1]
  exact ⟨i.val,(SimplexCategory.toTop.map f t).down,rfl⟩

lemma seam_upper (i : Fin (n+1)) (x : D n) :
    seam.{u} i.castSucc x = stair i (x.map i.castSucc.succAbove) := by
  unfold seam
  rw [← δ_castSucc_nonDegenerateEquiv]
  exact ConcreteCategory.congr_hom ((realizationQuotient (prism n)).1
    (SimplexCategory.δ i.castSucc) (nonDegenerateEquiv i).val) (ULift.up x)

lemma seam_lower (i : Fin (n+1)) (x : D n) :
    seam.{u} i.succ x = stair i (x.map i.succ.succAbove) := by
  unfold seam
  rw [← δ_succ_nonDegenerateEquiv]
  exact ConcreteCategory.congr_hom ((realizationQuotient (prism n)).1
    (SimplexCategory.δ i.succ) (nonDegenerateEquiv i).val) (ULift.up x)

lemma on_upper (i : Fin (n+1)) (t : D (n+1))
    (h : time i.castSucc (base i t) = level i t) :
    seam.{u} i.castSucc (base i t) = stair i t := by
  rw [seam_upper]
  have e : t.weights i.castSucc = 0 := by linarith [upper i t]
  congr 1
  apply StdSimplex.ext
  rw [recover, e]
  simp

lemma on_lower (i : Fin (n+1)) (t : D (n+1))
    (h : time i.succ (base i t) = level i t) :
    seam.{u} i.succ (base i t) = stair i t := by
  rw [seam_lower]
  have e : t.weights i.succ = 0 := by linarith [lower i t]
  congr 1
  apply StdSimplex.ext
  rw [recover', e]
  simp

/-- Adjacent seams coincide when the intervening vertex has zero weight. Iterate over all such vertices between a and b. -/
lemma seam_eq (x : D n) (a b : Fin (n+2)) (hab : a ≤ b) (h : time a x = time b x) :
    seam.{u} a x = seam b x := by
  induction b using Fin.induction with
  | zero => rw [show a = 0 from le_antisymm hab (Fin.zero_le _)]
  | succ i ih =>
    by_cases e : a = i.succ
    · rw [e]
    have le : a ≤ i.castSucc := Nat.le_of_lt_succ (show a < i.succ from lt_of_le_of_ne hab e)
    have ha : time a x = time i.castSucc x :=
      le_antisymm (h.le.trans (decreasing x Fin.castSucc_lt_succ.le)) (decreasing x le)
    rw [ih le ha, seam_upper]
    have he := on_lower.{u} i (x.map i.castSucc.succAbove)
    rw [upper_base,upper_face] at he
    exact (he (h.symm.trans ha)).symm

lemma stair_eq (i j : Fin (n+1)) (t v : D (n+1))
    (hb : base i t = base j v) (ht : level i t = level j v) :
    stair.{u} i t = stair j v := by
  by_cases e : i = j
  · subst j
    have hw : t.weights i.castSucc = v.weights i.castSucc := by
      have h := upper i t
      rw [hb,ht,upper] at h
      exact (add_left_cancel h).symm
    have h := recover i t
    rw [hb,recover,hw] at h
    have eq : v.weights = t.weights := sub_left_inj.mp (add_right_cancel h)
    rw [show v = t from StdSimplex.ext eq]
  wlog hij : i < j generalizing i j t v
  · exact (this j i v t hb.symm ht.symm (Ne.symm e) (by omega)).symm
  have le : i.succ ≤ j.castSucc := Fin.succ_le_castSucc_iff.mpr hij
  have hu := upper j v
  have hl := lower i t
  have hm : time j.castSucc (base j v) ≤ time i.succ (base i t) := by
    rw [hb]
    exact decreasing _ le
  have hn : 0 ≤ t.weights i.succ := t.nonneg _
  have hp : 0 ≤ v.weights j.castSucc := v.nonneg _
  have he : time i.succ (base i t) = level i t := by
    linarith [t.nonneg i.succ, v.nonneg j.castSucc]
  have hf : time j.castSucc (base j v) = level j v := by
    linarith [t.nonneg i.succ, v.nonneg j.castSucc]
  rw [← on_lower i t he, ← on_upper j v hf, ← hb]
  apply seam_eq _ _ _ le
  rw [he,hb,hf,ht]

lemma project {m : ℕ} (P : SSet.{u}) (a : P _⦋m⦌)
    (p : P ⟶ Δ[n]) (t : D m) :
    ⦋n⦌.toTopHomeo (Realization.map p (chart P a (ULift.up t))) =
      t.map (SSet.stdSimplex.objEquiv (p.app _ a)) := by
  let f := SSet.stdSimplex.objEquiv (p.app _ a)
  have h : SSet.yonedaEquiv.symm a ≫ p = SSet.stdSimplex.map f := by
    rw [SSet.yonedaEquiv_symm_comp]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply,SSet.yonedaEquiv_map]
    exact (Equiv.symm_apply_apply _ _).symm
  have e : chart P a ≫ Realization.map p =
      SSet.toTopSimplex.inv.app _ ≫ SSet.toTop.map (SSet.stdSimplex.map f) := by
    unfold chart Realization Specs.JointFoundations.FND08.Realization
    rw [Category.assoc,← CategoryTheory.Functor.map_comp,h]
  change ⦋n⦌.toTopHomeo ((chart P a ≫ Realization.map p) (ULift.up t)) = _
  rw [e]
  exact (SimplexCategory.toTopHomeo_naturality_apply f (⦋m⦌.toTopHomeo.symm t)).trans
    (congrArg (StdSimplex.map f) (⦋m⦌.toTopHomeo.apply_symm_apply t))

abbrev position (y : ↑(|(Δ[n] : SSet.{u})| ⊗ TopCat.I)) : D n := ⦋n⦌.toTopHomeo y.1
abbrev clockVal (y : ↑(|(Δ[n] : SSet.{u})| ⊗ TopCat.I)) : unitInterval :=
  TopCat.I.homeomorph y.2

lemma pos (i : Fin (n+1)) (t : D (n+1)) :
    position (n := n) (prismMap _ (stair.{u} i t)) = base i t :=
  project _ (nonDegenerateEquiv i).val (fst Δ[n] Δ[1]) t

lemma clk (i : Fin (n+1)) (t : D (n+1)) :
    (clockVal (n := n) (prismMap _ (stair.{u} i t))).val = level i t := by
  have h := project _ (nonDegenerateEquiv.{u} i).val (snd Δ[n] Δ[1]) t
  exact congrArg (fun s : D 1 => s.weights 1) h

lemma bij (n : ℕ) : Bijective (prismMap (Δ[n] : SSet.{u})) := by
  constructor
  · intro a b h
    obtain ⟨i,t,rfl⟩ := cover a
    obtain ⟨j,v,rfl⟩ := cover b
    apply stair_eq
    · rw [← pos.{u}, ← pos.{u}, h]
    · rw [← clk.{u}, ← clk.{u}, h]
  · intro y
    obtain ⟨i,t,hb,ht⟩ := choose_slice (position y) (clockVal y)
    refine ⟨stair i t, Prod.ext (⦋n⦌.toTopHomeo.injective ?_)
      (TopCat.I.homeomorph.injective (Subtype.ext ?_))⟩
    · exact (pos i t).trans hb
    · exact (clk i t).trans ht

lemma compact (n : ℕ) : CompactSpace |prism.{u} n| := by
  have eq : Set.univ = ⋃ i : Fin (n+1), Set.range (stair.{u} i) := by
    ext z
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_range, true_iff]
    exact cover z
  constructor
  rw [eq]
  apply isCompact_iUnion
  intro i
  apply isCompact_range
  exact (chart (prism n) (nonDegenerateEquiv i).val).hom.continuous.comp
    continuous_uliftUp

/-- The staircase cover gives a compact source. Bijectivity onto the Hausdorff prism therefore suffices. -/
lemma standard (n : ℕ) : IsIso (prismMap (Δ[n] : SSet.{u})) := by
  let : CompactSpace |(Δ[n] ⊗ Δ[1] : SSet.{u})| := compact n
  let : T2Space (D n) := (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n+1))).t2Space
  let : T2Space |(Δ[n] : SSet.{u})| := ⦋n⦌.toTopHomeo.symm.t2Space
  let : T2Space TopCat.I.{u} := TopCat.I.homeomorph.symm.t2Space
  let : T2Space ↑(|(Δ[n] : SSet.{u})| ⊗ TopCat.I) :=
    inferInstanceAs (T2Space (|(Δ[n] : SSet.{u})| × TopCat.I.{u}))
  apply TopCat.isIso_of_bijective_of_isClosedMap _ (bij n)
  intro s hs
  exact (hs.isCompact.image (prismMap (Δ[n] : SSet.{u})).hom.continuous).isClosed

end Stair

theorem prismHomeomorphism : Specs.JointFoundations.FND08.prismHomeomorphism.{u} :=
  ⟨prism_of_standard (fun n => Stair.standard n.len), fun f => prism_natural f⟩

theorem realizationHomotopy : Specs.JointFoundations.FND08.realizationHomotopy.{u} :=
  homotopy_of_prisms prismHomeomorphism.1

theorem homotopyEquivalenceWeak : Specs.JointFoundations.FND08.homotopyEquivalenceWeak.{u} :=
  weak_of_realization_homotopy realizationHomotopy

end JointFoundations.FND08
