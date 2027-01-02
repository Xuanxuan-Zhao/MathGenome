import Mathlib.AlgebraicTopology.SimplicialSet.FiniteProd
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PermutationFiniteTests
import Mathlib.CategoryTheory.Presentable.Limits
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HWeakLaws

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open scoped Simplicial
open KTheoryFoundations.KanHomotopyPullback JointTopology.Homotopy
open MonoidalCategory MonoidalClosed
namespace IndexGeometry.TOP05.PermutationUnit.Unions
open PermutationSpec PermutationUnitSpec
universe u

private lemma one_unique {K : SSet.{u}} (m : ℕ)
    (f g : K ⟶ (one.level m).obj) : f = g := by
  ext q x
  exact Subsingleton.elim (α := PUnit) _ _

private lemma loops_unique {K : SSet.{u}} (m : ℕ)
    (f g : K ⟶ loopsAt (one.level m)) : f = g := by
  ext q x
  apply loop_ext
  intros
  exact Subsingleton.elim (α := PUnit) _ _

private lemma paths_unique {K : SSet.{u}} (n : ℕ)
    (f g : K ⟶ pathsAtLevel one n) : f = g := by
  apply pullback.hom_ext
  · exact one_unique n _ _
  · apply uncurry_injective
    exact loops_unique (n+1) _ _

private lemma endpoint_weak (X : SimSpec.{u}) (h : stableTest (forgetPoint X)) (n : ℕ) :
    weak (endpoint X n) := by
  apply HWeakLaws.ofHomotopyInverse
  apply realization_homotopyInverse_of_rlp_monomorphisms
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨k⟩
  constructor
  intro a v sq
  let b : (Δ[k] : SSet.{u}) ⟶ (one.level n).obj :=
    { app := fun _ => TypeCat.ofHom fun _ => PUnit.unit
      naturality := by intros; rfl }
  let w : Δ[k] ⟶ pathsAtLevel one n := pullback.lift b
    (b ≫ suspensionMap one n ≫ constantPaths Δ[1] _) (loops_unique (n+1) _ _)
  obtain ⟨l,ha,hv,_⟩ := h.2 n k a v w sq.w (paths_unique n _ _) (loops_unique (n+1) _ _)
  exact ⟨⟨⟨l,ha,hv⟩⟩⟩

private lemma factor_weak {A B : SSet.{u}} (d : A ⟶ B)
    (he : weak (pullback.snd d (pathEnd 0 B ≫ 𝟙 _) ≫ pathEnd 1 B)) : weak d := by
  let r := pullback.fst d (𝟙 B)
  let j := constantLiftedPath d (𝟙 B)
  let e := pullback.snd d (pathEnd 0 B ≫ 𝟙 _) ≫ pathEnd 1 B
  have hj : weak j := HWeakLaws.ofHomotopyInverse (constantLiftedPath_homotopyInverse d (𝟙 B))
  have hr : weak r := by
    apply HWeakLaws.ofHomotopyInverse
    apply realization_homotopyInverse_of_rlp_monomorphisms
    intro U V i hi
    dsimp [r]
    infer_instance
  have eq : r ≫ d = j ≫ e := by
    dsimp [r,j,e,constantLiftedPath]
    rw [pullback.condition]
    simp
  apply (HWeakLaws.twoOfThree (SSet.toTop.map r).hom (SSet.toTop.map d).hom).2.2 hr
  rw [← TopCat.hom_comp, ← Functor.map_comp, eq, Functor.map_comp, TopCat.hom_comp]
  exact (HWeakLaws.twoOfThree _ _).1 hj he

open SSet.modelCategoryQuillen
theorem testOmega (Z : SimSpec.{u}) (h : stableTest (forgetPoint Z)) : omega Z := by
  constructor
  · intro n
    rw [SSet.KanComplex, HomotopicalAlgebra.isFibrant_iff, SSet.modelCategoryQuillen.fibration_iff]
    intro A B i hi
    simp only [SSet.modelCategoryQuillen.J, iSup_iff] at hi
    obtain ⟨k,⟨j⟩⟩ := hi
    constructor
    intro a v sq
    let b : (Δ[k+1] : SSet.{u}) ⟶ (one.level n).obj :=
      { app := fun _ => TypeCat.ofHom fun _ => PUnit.unit
        naturality := by intros; rfl }
    have s : CommSq a Λ[k+1,j].ι ((evaluate n).map (forgetPoint Z)) b :=
      ⟨one_unique n _ _⟩
    have : s.HasLift := (h.1 n k j).sq_hasLift s
    exact ⟨⟨⟨s.lift,s.fac_left,terminalIsTerminal.hom_ext _ _⟩⟩⟩
  · intro n
    exact ⟨loopsAt (Z.level (n+1)), fun _ => Equiv.refl _, suspensionMap Z n,
      factor_weak _ (endpoint_weak Z h n), by intros; rfl, by intros; rfl⟩

set_option linter.unusedSectionVars false
attribute [local instance] Cardinal.fact_isRegular_aleph0
section Construction
variable [HasColimitsOfSize.{u,u} SimSpec.{u}]
private lemma fp_push {A B C : SimSpec.{u}} (f : A ⟶ B) (g : A ⟶ C)
    (ha : IsFinitelyPresentable.{u} A) (hb : IsFinitelyPresentable.{u} B)
    (hc : IsFinitelyPresentable.{u} C) : IsFinitelyPresentable.{u} (pushout f g) := by
  have h : ∀ i, IsCardinalPresentable ((span f g).obj i) Cardinal.aleph0.{u} := by
    intro i
    cases i
    · exact ha
    · rename_i j
      cases j
      · exact hb
      · exact hc
  exact isCardinalPresentable_of_isColimit' _ (pushoutIsPushout f g) Cardinal.aleph0.{u}
    ((hasCardinalLT_aleph0_iff _).mpr inferInstance)

structure Probe where
  obj : SimSpec.{u} → Type u
  map : ∀ {X Y}, (X ⟶ Y) → obj X → obj Y

structure Rep (P : Probe.{u}) where
  body : SimSpec.{u}
  fp : IsFinitelyPresentable.{u} body
  hom : ∀ X, (body ⟶ X) ≃ P.obj X
  nat : ∀ {X Y} (f : body ⟶ X) (p : X ⟶ Y), hom Y (f ≫ p) = P.map p (hom X f)

structure Rule (P Q : Probe.{u}) where
  app : ∀ X, P.obj X → Q.obj X
  nat : ∀ {X Y} (p : X ⟶ Y) x, app Y (P.map p x) = Q.map p (app X x)

variable {P Q R : Probe.{u}}

def Rule.arrow (a : Rule P Q) (s : Rep P) (t : Rep Q) : t.body ⟶ s.body :=
  (t.hom _).symm (a.app _ (s.hom _ (𝟙 _)))

lemma Rule.arrow_eq (a : Rule P Q) (s : Rep P) (t : Rep Q)
    {X} (f : s.body ⟶ X) :
    t.hom X (a.arrow s t ≫ f) = a.app X (s.hom X f) := by
  rw [t.nat, Rule.arrow, Equiv.apply_symm_apply, ← a.nat, ← s.nat, Category.id_comp]

def Rule.Lifts (a : Rule P Q) {X Y : SimSpec.{u}} (p : X ⟶ Y) : Prop :=
  ∀ x y, Q.map p x = a.app Y y → ∃ l, a.app X l = x ∧ P.map p l = y

lemma Rule.lifts_iff (a : Rule P Q) (s : Rep P) (t : Rep Q)
    {X Y : SimSpec.{u}} (p : X ⟶ Y) :
    HasLiftingProperty (a.arrow s t) p ↔ a.Lifts p := by
  constructor
  · intro h x y e
    obtain ⟨f,rfl⟩ := (t.hom X).surjective x
    obtain ⟨g,rfl⟩ := (s.hom Y).surjective y
    have sq : CommSq f (a.arrow s t) p g :=
      ⟨(t.hom Y).injective (by rw [t.nat, a.arrow_eq, e])⟩
    exact ⟨s.hom X sq.lift, by rw [← a.arrow_eq, sq.fac_left], by rw [← s.nat,sq.fac_right]⟩
  · intro h
    constructor
    intro f g sq
    obtain ⟨l,hl,hr⟩ := h (t.hom _ f) (s.hom _ g) (by rw [← t.nat, sq.w, a.arrow_eq])
    obtain ⟨d,rfl⟩ := (s.hom X).surjective l
    exact ⟨⟨⟨d,(t.hom X).injective (by rw [a.arrow_eq,hl]),
      (s.hom Y).injective (by rw [s.nat,hr])⟩⟩⟩

def glueRep {T : Probe.{u}} (p : Rep P) (q : Rep Q) (r : Rep R)
    (a : Rule P R) (b : Rule Q R) (l : Rule T P) (d : Rule T Q)
    (comm : ∀ X x, a.app X (l.app X x) = b.app X (d.app X x))
    (unique : ∀ X x y, l.app X x = l.app X y → d.app X x = d.app X y → x = y)
    (make : ∀ X x y, a.app X x = b.app X y → ∃ z, l.app X z = x ∧ d.app X z = y) :
    Rep T := by
  let f := a.arrow p r
  let g := b.arrow q r
  let A := pushout f g
  let L := pushout.inl f g
  let D := pushout.inr f g
  have h (X : SimSpec.{u}) (u : A ⟶ X) :
      a.app X (p.hom X (L ≫ u)) = b.app X (q.hom X (D ≫ u)) := by
    rw [← a.arrow_eq, ← b.arrow_eq, ← Category.assoc, ← Category.assoc]
    exact congrArg (fun i => r.hom X (i ≫ u)) (pushout.condition (f := f) (g := g))
  let e (X : SimSpec.{u}) (u : A ⟶ X) := (make X _ _ (h X u)).choose
  have el X u : l.app X (e X u) = p.hom X (L ≫ u) := (make X _ _ (h X u)).choose_spec.1
  have ed X u : d.app X (e X u) = q.hom X (D ≫ u) := (make X _ _ (h X u)).choose_spec.2
  have bij X : Function.Bijective (e X) := by
    constructor
    · intro x y hxy
      apply pushout.hom_ext
      · exact (p.hom X).injective (by rw [← el,← el,hxy])
      · exact (q.hom X).injective (by rw [← ed,← ed,hxy])
    · intro z
      obtain ⟨x,hx⟩ := (p.hom X).surjective (l.app X z)
      obtain ⟨y,hy⟩ := (q.hom X).surjective (d.app X z)
      have hh : f ≫ x = g ≫ y := (r.hom X).injective (by
        dsimp [f,g]
        rw [a.arrow_eq,b.arrow_eq,hx,hy,comm])
      refine ⟨pushout.desc x y hh,unique X _ _ ?_ ?_⟩
      · rw [el]; simpa [L] using hx
      · rw [ed]; simpa [D] using hy
  refine ⟨A,fp_push f g r.fp p.fp q.fp,fun X => Equiv.ofBijective _ (bij X),?_⟩
  intro X Y x y
  change e Y (x ≫ y) = T.map y (e X x)
  apply unique
  · rw [el,l.nat,el,← p.nat,Category.assoc]
  · rw [ed,d.nat,ed,← q.nat,Category.assoc]

abbrev points (K : SSet.{u}) (m : ℕ) : Probe.{u} where
  obj X := K ⟶ (X.level m).obj
  map p x := x ≫ (evaluate m).map p

structure FreeData where
  F : ℕ → SSet.{u} ⥤ SimSpec.{u}
  adj : ∀ n, F n ⊣ evaluate n
  fp : ∀ n (K : SSet.{u}) [K.Finite], IsFinitelyPresentable.{u} ((F n).obj K)

def pointsRep (F : FreeData.{u}) (K : SSet.{u}) [K.Finite] (m : ℕ) : Rep (points K m) :=
  ⟨_,F.fp m K,(F.adj m).homEquiv K,fun f p => (F.adj m).homEquiv_naturality_right f p⟩


section Loop
variable {A B K : SSet.{u}} {X Y : SimSpec.{u}} {m : ℕ}

def baseMap (K : SSet.{u}) (T : Based.{u}) : K ⟶ T.obj where
  app q := TypeCat.ofHom fun _ => T.pt q
  naturality _ _ f := by ext x; exact (T.nat f).symm

def flatten {T : Based.{u}} (a : K ⟶ loopsAt T) : K ⊗ Δ[1] ⟶ T.obj where
  app q := TypeCat.ofHom fun z => (a.app q z.1).eval q (𝟙 _)
    (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv z.2))
  naturality q r g := by
    ext z
    let s : Edge q := SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv z.2)
    have h := a.naturality_apply g z.1
    change (a.app r (K.map g z.1)).eval r (𝟙 _) _ =
      T.obj.map g ((a.app q z.1).eval q (𝟙 _) s)
    rw [h, (a.app q z.1).nat]
    rfl

lemma flat_zero {T : Based.{u}} (a : K ⟶ loopsAt T) :
    SSet.ι₀ ≫ flatten a = baseMap K T := by
  ext q x
  exact (a.app q x).ends q (𝟙 _) 0

lemma flat_one {T : Based.{u}} (a : K ⟶ loopsAt T) :
    SSet.ι₁ ≫ flatten a = baseMap K T := by
  ext q x
  exact (a.app q x).ends q (𝟙 _) 1

def roll {T : Based.{u}} (a : K ⊗ Δ[1] ⟶ T.obj)
    (h : SSet.ι₀ ≫ a = baseMap K T) (h' : SSet.ι₁ ≫ a = baseMap K T) : K ⟶ loopsAt T where
  app q := TypeCat.ofHom fun x =>
    { eval := fun r f s => a.app r (K.map f x,
        SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv s))
      ends := by
        intro r f i
        have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        rcases hi with rfl|rfl
        · exact congrArg (fun z : K ⟶ T.obj => z.app r (K.map f x)) h
        · exact congrArg (fun z : K ⟶ T.obj => z.app r (K.map f x)) h'
      nat := by
        intro r t g f s
        rw [Functor.map_comp]
        let z : (K ⊗ (Δ[1] : SSet.{u})).obj r := (K.map f x,
          SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv s))
        exact (a.naturality_apply g z).symm }
  naturality q r f := by
    ext x
    apply loop_ext
    intro t g s
    let v : (Δ[1] : SSet.{u}).obj t := SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv s)
    change a.app t (K.map g (K.map f x),v) = a.app t (K.map (f ≫ g) x,v)
    rw [Functor.map_comp]
    rfl

lemma flat_roll {T : Based.{u}} (a : K ⊗ Δ[1] ⟶ T.obj) h h' :
    flatten (roll a h h') = a := by
  ext q z
  change a.app q (K.map (𝟙 _) z.1,z.2) = a.app q z
  rw [K.map_id]
  rfl

lemma flat_inj {T : Based.{u}} {a b : K ⟶ loopsAt T} (h : flatten a = flatten b) : a = b := by
  ext q x
  apply loop_ext
  intro r f s
  have e := congrArg (fun z : K ⊗ Δ[1] ⟶ T.obj =>
    z.app r (K.map f x,SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv s))) h
  change (a.app r (K.map f x)).eval r (𝟙 _) s = (b.app r (K.map f x)).eval r (𝟙 _) s at e
  rw [a.naturality_apply,b.naturality_apply] at e
  change (a.app q x).eval r (f ≫ 𝟙 r) s = (b.app q x).eval r (f ≫ 𝟙 r) s at e
  rwa [Category.comp_id] at e

abbrev loopProbe (K : SSet.{u}) (m : ℕ) : Probe.{u} where
  obj X := K ⟶ loopsAt (X.level m)
  map p a := a ≫ loopMap p m

def loopRep (F : FreeData.{u}) (K : SSet.{u}) [K.Finite] (m : ℕ) : Rep (loopProbe K m) := by
  let ends : K ⨿ K ⟶ K ⊗ Δ[1] := coprod.desc SSet.ι₀ SSet.ι₁
  refine glueRep (pointsRep F (K ⊗ Δ[1]) m) (pointsRep F (⊥_ SSet.{u}) m)
    (pointsRep F (K ⨿ K) m) ⟨fun _ a => ends ≫ a,fun _ _ => rfl⟩
    ⟨fun X _ => baseMap _ (X.level m),?_⟩
    ⟨fun _ a => flatten a,fun _ _ => rfl⟩
    ⟨fun _ _ => initial.to _,fun _ _ => initialIsInitial.hom_ext _ _⟩ ?_ ?_ ?_
  · intro X Y p x
    ext q z
    all_goals exact ((show Hom _ _ from p).pt _ _).symm
  · intro X a
    change ends ≫ flatten a = baseMap _ (X.level m)
    apply coprod.hom_ext
    · rw [← Category.assoc,coprod.inl_desc,flat_zero]; rfl
    · rw [← Category.assoc,coprod.inr_desc,flat_one]; rfl
  · exact fun _ _ _ h _ => flat_inj h
  · intro X a b h
    change ends ≫ a = baseMap _ (X.level m) at h
    have h₀ := congrArg (fun z => (coprod.inl : K ⟶ K ⨿ K) ≫ z) h
    have h₁ := congrArg (fun z => (coprod.inr : K ⟶ K ⨿ K) ≫ z) h
    dsimp [ends] at h₀ h₁
    rw [← Category.assoc,coprod.inl_desc] at h₀
    rw [← Category.assoc,coprod.inr_desc] at h₁
    exact ⟨roll a h₀ h₁,flat_roll _ _ _,initialIsInitial.hom_ext _ _⟩
end Loop

section Path
variable (K : SSet.{u}) (n : ℕ)

abbrev pathProbe : Probe.{u} where
  obj X := K ⟶ pathsAtLevel X n
  map p a := a ≫ pathMap p n

lemma susp_nat {X Y : SimSpec.{u}} (p : X ⟶ Y) (n : ℕ) :
    suspensionMap X n ≫ loopMap p (n+1) = (evaluate n).map p ≫ suspensionMap Y n := by
  ext q x
  apply loop_ext
  intro r f s
  symm
  exact (congrArg (fun z => Y.act ⟨_, .susp s⟩ z)
    (((evaluate n).map p).naturality_apply f x).symm).trans
    ((show Hom _ _ from p).nat _ _).symm

def pathRep (F : FreeData.{u}) [K.Finite] : Rep (pathProbe K n) := by
  refine glueRep (pointsRep F K n) (loopRep F (Δ[1] ⊗ K) (n+1))
    (loopRep F K (n+1))
    ⟨fun X a => a ≫ suspensionMap X n,?_⟩
    ⟨fun X b => curry b ≫ pathEnd 0 _,?_⟩
    ⟨fun X t => t ≫ pullback.fst _ _,?_⟩
    ⟨fun X t => uncurry (t ≫ pullback.snd _ _),?_⟩ ?_ ?_ ?_
  · intro X Y p a
    change (a ≫ (evaluate n).map p) ≫ suspensionMap Y n =
      (a ≫ suspensionMap X n) ≫ loopMap p (n+1)
    erw [Category.assoc,Category.assoc,susp_nat]
    rfl
  · intro X Y p a
    change curry (a ≫ loopMap p (n+1)) ≫ pathEnd 0 _ =
      (curry a ≫ pathEnd 0 _) ≫ loopMap p (n+1)
    rw [curry_natural_right, Category.assoc, pathEnd_natural, Category.assoc]
  · intro X Y p t
    change (t ≫ pathMap p n) ≫ pullback.fst _ _ =
      (t ≫ pullback.fst _ _) ≫ (evaluate n).map p
    simp [pathMap]; exact (Category.assoc _ _ _).symm
  · intro X Y p t
    change uncurry ((t ≫ pathMap p n) ≫ pullback.snd _ _) =
      uncurry (t ≫ pullback.snd _ _) ≫ loopMap p (n+1)
    rw [← uncurry_natural_right]
    simp [pathMap]
  · intro X t
    change (t ≫ pullback.fst _ _) ≫ suspensionMap X n =
      curry (uncurry (t ≫ pullback.snd _ _)) ≫ pathEnd 0 _
    rw [curry_uncurry,Category.assoc,pullback.condition]
    simp
  · exact fun _ _ _ h e => pullback.hom_ext h (uncurry_injective e)
  · intro X x y h
    change x ≫ suspensionMap X n = curry y ≫ pathEnd 0 _ at h
    let z : K ⟶ pathsAtLevel X n := pullback.lift x (curry y) (by rw [Category.comp_id,h])
    exact ⟨z,pullback.lift_fst _ _ _,by
      change uncurry (z ≫ pullback.snd _ _) = y
      simp [z]⟩

lemma endpoint_nat {X Y : SimSpec.{u}} (p : X ⟶ Y) (n : ℕ) :
    pathMap p n ≫ endpoint Y n = endpoint X n ≫ loopMap p (n+1) := by
  simp [pathMap,endpoint]

end Path

section Tests
variable {A B : SSet.{u}} (i : A ⟶ B) (n : ℕ)

@[ext] structure BoundaryData (X : SimSpec.{u}) where
  side : A ⟶ pathsAtLevel X n
  top : B ⟶ loopsAt (X.level (n+1))
  agree : side ≫ endpoint X n = i ≫ top

abbrev boundaryProbe : Probe.{u} where
  obj := BoundaryData i n
  map p a := ⟨a.side ≫ pathMap p n,a.top ≫ loopMap p (n+1),by
    rw [Category.assoc,endpoint_nat,← Category.assoc,a.agree,Category.assoc]⟩

def boundaryRep (F : FreeData.{u}) [A.Finite] [B.Finite] : Rep (boundaryProbe i n) :=
  glueRep (pathRep A n F) (loopRep F B (n+1)) (loopRep F A (n+1))
    ⟨fun X t => t ≫ endpoint X n,by
      intro X Y p t
      change (t ≫ pathMap p n) ≫ endpoint Y n = (t ≫ endpoint X n) ≫ loopMap p (n+1)
      rw [Category.assoc,endpoint_nat,Category.assoc]⟩
    ⟨fun _ a => i ≫ a,fun _ _ => (Category.assoc _ _ _).symm⟩
    ⟨fun _ x => x.side,fun _ _ => rfl⟩ ⟨fun _ x => x.top,fun _ _ => rfl⟩
    (fun _ x => x.agree) (fun _ _ _ => BoundaryData.ext)
    (fun _ x y h => ⟨⟨x,y,h⟩,rfl,rfl⟩)

def restriction : Rule (pathProbe B n) (boundaryProbe i n) where
  app X l := ⟨i ≫ l,l ≫ endpoint X n, Category.assoc _ _ _⟩
  nat := by
    intro X Y p l
    apply BoundaryData.ext
    · exact (Category.assoc _ _ _).symm
    · change (l ≫ pathMap p n) ≫ endpoint Y n = (l ≫ endpoint X n) ≫ loopMap p (n+1)
      rw [Category.assoc,endpoint_nat,Category.assoc]

def testCell (F : FreeData.{u}) [A.Finite] [B.Finite] :=
  (restriction i n).arrow (pathRep B n F) (boundaryRep i n F)

lemma testCell_iff (F : FreeData.{u}) [A.Finite] [B.Finite] {X Y : SimSpec.{u}} (p : X ⟶ Y) :
    HasLiftingProperty (testCell i n F) p ↔
    ∀ (a : A ⟶ pathsAtLevel X n) (v : B ⟶ loopsAt (X.level (n+1))) (w : B ⟶ pathsAtLevel Y n),
    a ≫ endpoint X n = i ≫ v →
    a ≫ pathMap p n = i ≫ w →
    v ≫ loopMap p (n+1) = w ≫ endpoint Y n →
    ∃ l : B ⟶ pathsAtLevel X n, i ≫ l = a ∧ l ≫ endpoint X n = v ∧ l ≫ pathMap p n = w := by
  unfold testCell
  rw [Rule.lifts_iff]
  constructor
  · intro h a v w ha hb hc
    obtain ⟨l,e,r⟩ := h ⟨a,v,ha⟩ w (BoundaryData.ext hb hc)
    exact ⟨l,congrArg BoundaryData.side e,congrArg BoundaryData.top e,r⟩
  · intro h x w e
    obtain ⟨l,hl,hv,hw⟩ := h x.side x.top w x.agree
      (congrArg BoundaryData.side e) (congrArg BoundaryData.top e)
    exact ⟨l,BoundaryData.ext hl hv,hw⟩
end Tests

section Prism
open private mono_cylinder_ends from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.KanHomotopyPullback

lemma mono_glue {D A B T : SSet.{u}} {f : D ⟶ A} {g : D ⟶ B}
    (a : A ⟶ T) (b : B ⟶ T) [Mono a] [Mono b] (h : f ≫ a = g ≫ b)
    (mix : ∀ m (x : A.obj m) (y : B.obj m), a.app m x = b.app m y →
      ∃ z, f.app m z = x ∧ g.app m z = y) : Mono (pushout.desc a b h) := by
  let j := pushout.desc a b h
  change Mono j
  rw [NatTrans.mono_iff_mono_app]
  intro m
  rw [CategoryTheory.mono_iff_injective]
  let L := pushout.inl f g
  let R := pushout.inr f g
  have cover (x : (pushout f g).obj m) :
      (∃ y, L.app m y = x) ∨ (∃ y, R.app m y = x) := by
    let hc := isColimitOfPreserves ((evaluation _ _).obj m) (pushoutIsPushout f g)
    obtain ⟨k,y,hy⟩ := Types.jointly_surjective_of_isColimit hc x
    cases k
    · exact Or.inl ⟨f.app m y,hy⟩
    · rename_i v
      cases v
      · exact Or.inl ⟨y,hy⟩
      · exact Or.inr ⟨y,hy⟩
  have jl (x : A.obj m) : j.app m (L.app m x) = a.app m x :=
    congrArg (fun k : A ⟶ T => k.app m x) (pushout.inl_desc a b h)
  have jr (y : B.obj m) : j.app m (R.app m y) = b.app m y :=
    congrArg (fun k : B ⟶ T => k.app m y) (pushout.inr_desc a b h)
  have mixed (x : A.obj m) (y : B.obj m) (e : a.app m x = b.app m y) :
      L.app m x = R.app m y := by
    obtain ⟨z,rfl,rfl⟩ := mix m x y e
    exact congrArg (fun k : D ⟶ pushout f g => k.app m z) pushout.condition
  intro x y e
  rcases cover x with ⟨x,rfl⟩|⟨x,rfl⟩ <;> rcases cover y with ⟨y,rfl⟩|⟨y,rfl⟩ <;>
    simp only [jl,jr] at e
  · exact congrArg _ ((CategoryTheory.mono_iff_injective (a.app m)).mp inferInstance e)
  · exact mixed x y e
  · exact (mixed y x e.symm).symm
  · exact congrArg _ ((CategoryTheory.mono_iff_injective (b.app m)).mp inferInstance e)

abbrev endsInc (A : SSet.{u}) : A ⨿ A ⟶ A ⊗ Δ[1] := coprod.desc SSet.ι₀ SSet.ι₁

variable {A B X Y : SSet.{u}} (i : A ⟶ B) [Mono i]

lemma prism_comm : endsInc A ≫ i ▷ Δ[1] = coprod.map i i ≫ endsInc B := by
  apply coprod.hom_ext <;> simp [endsInc]

lemma mono_prism : Mono (pushout.desc _ _ (prism_comm i)) := by
  have : Mono (endsInc B) := mono_cylinder_ends B
  have : Mono (i ▷ (Δ[1] : SSet.{u})) := by
    rw [NatTrans.mono_iff_mono_app]
    intro m
    rw [CategoryTheory.mono_iff_injective]
    intro x y h
    have hs := congrArg Prod.snd h
    exact Prod.ext ((CategoryTheory.mono_iff_injective (i.app m)).mp inferInstance
      (congrArg Prod.fst h)) hs
  apply mono_glue
  intro m x y e
  have cover : (∃ b, (coprod.inl : B ⟶ B ⨿ B).app m b = y) ∨
      (∃ b, (coprod.inr : B ⟶ B ⨿ B).app m b = y) := by
    let hc := isColimitOfPreserves ((evaluation _ _).obj m) (coprodIsCoprod B B)
    obtain ⟨⟨k⟩,z,hz⟩ := Types.jointly_surjective_of_isColimit hc y
    cases k
    · exact Or.inl ⟨z,hz⟩
    · exact Or.inr ⟨z,hz⟩
  rcases cover with ⟨b,rfl⟩|⟨b,rfl⟩
  · have h : (i ▷ Δ[1]).app m x = SSet.ι₀.app m b :=
      e.trans (congrArg (fun k : B ⟶ B ⊗ Δ[1] => k.app m b) (coprod.inl_desc _ _))
    refine ⟨(coprod.inl : A ⟶ A ⨿ A).app m x.1,?_,?_⟩
    · refine (congrArg (fun k : A ⟶ A ⊗ Δ[1] => k.app m x.1)
        (coprod.inl_desc (SSet.ι₀ : A ⟶ _) SSet.ι₁)).trans ?_
      have hs := congrArg Prod.snd h.symm
      exact Prod.ext rfl hs
    · refine (congrArg (fun k : A ⟶ B ⨿ B => k.app m x.1)
        (coprod.inl_map i i)).trans ?_
      exact congrArg ((coprod.inl : B ⟶ B ⨿ B).app m) (congrArg Prod.fst h)
  · have h : (i ▷ Δ[1]).app m x = SSet.ι₁.app m b :=
      e.trans (congrArg (fun k : B ⟶ B ⊗ Δ[1] => k.app m b) (coprod.inr_desc _ _))
    refine ⟨(coprod.inr : A ⟶ A ⨿ A).app m x.1,?_,?_⟩
    · refine (congrArg (fun k : A ⟶ A ⊗ Δ[1] => k.app m x.1)
        (coprod.inr_desc (SSet.ι₀ : A ⟶ _) SSet.ι₁)).trans ?_
      have hs := congrArg Prod.snd h.symm
      exact Prod.ext rfl hs
    · refine (congrArg (fun k : A ⟶ B ⨿ B => k.app m x.1)
        (coprod.inr_map i i)).trans ?_
      exact congrArg ((coprod.inr : B ⟶ B ⨿ B).app m) (congrArg Prod.fst h)
end Prism

lemma prism_lift {A B X Y : SSet.{u}} (i : A ⟶ B) [Mono i] (p : X ⟶ Y)
    (hp : (monomorphisms SSet).rlp p)
    (a : A ⊗ Δ[1] ⟶ X) (b c : B ⟶ X) (w : B ⊗ Δ[1] ⟶ Y)
    (ha : SSet.ι₀ ≫ a = i ≫ b) (ha' : SSet.ι₁ ≫ a = i ≫ c)
    (hw : a ≫ p = i ▷ Δ[1] ≫ w) (hb : b ≫ p = SSet.ι₀ ≫ w) (hc : c ≫ p = SSet.ι₁ ≫ w) :
    ∃ l : B ⊗ Δ[1] ⟶ X, i ▷ Δ[1] ≫ l = a ∧ SSet.ι₀ ≫ l = b ∧
      SSet.ι₁ ≫ l = c ∧ l ≫ p = w := by
  have e : endsInc A ≫ a = coprod.map i i ≫ coprod.desc b c := by
    apply coprod.hom_ext <;> simp [endsInc,ha,ha']
  let j := pushout.desc _ _ (prism_comm i)
  let t := pushout.desc _ _ e
  have sq : CommSq t j p w := by
    constructor
    apply pushout.hom_ext
    · simp [t,j,hw]
    · simp only [t,j,pushout.inr_desc_assoc]
      apply coprod.hom_ext <;> simp [endsInc,hb,hc]
  have := hp j (mono_prism i)
  have left : i ▷ Δ[1] ≫ sq.lift = a := by
    simpa only [j,t,pushout.inl_desc_assoc,pushout.inl_desc] using congrArg (fun z => pushout.inl _ _ ≫ z) sq.fac_left
  have right : endsInc B ≫ sq.lift = coprod.desc b c := by
    simpa only [j,t,pushout.inr_desc_assoc,pushout.inr_desc] using congrArg (fun z => pushout.inr _ _ ≫ z) sq.fac_left
  refine ⟨sq.lift,left,?_,?_,sq.fac_right⟩
  · simpa [endsInc] using congrArg (fun z => coprod.inl ≫ z) right
  · simpa [endsInc] using congrArg (fun z => coprod.inr ≫ z) right

lemma level_rlp {X Y : SimSpec.{u}} {p : X ⟶ Y} (hp : PermutationSpec.trivial p) (m : ℕ) :
    (monomorphisms SSet).rlp ((evaluate m).map p) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨k⟩
  exact hp m k

lemma loops_rlp {X Y : SimSpec.{u}} {p : X ⟶ Y} (hp : PermutationSpec.trivial p) (m : ℕ) :
    (monomorphisms SSet).rlp (loopMap p m) := by
  intro A B i hi
  have : Mono i := hi
  constructor
  intro a w sq
  have h : flatten a ≫ (evaluate m).map p = i ▷ Δ[1] ≫ flatten w :=
    congrArg flatten sq.w
  have b : baseMap B (X.level m) ≫ (evaluate m).map p = baseMap B (Y.level m) := by
    ext q x
    exact (show Hom _ _ from p).pt m q
  obtain ⟨l,hl,h₀,h₁,he⟩ := prism_lift i _ (level_rlp hp m) (flatten a)
    (baseMap B (X.level m)) (baseMap B (X.level m)) (flatten w) (flat_zero a)
    (flat_one a) h (b.trans (flat_zero w).symm) (b.trans (flat_one w).symm)
  refine ⟨⟨⟨roll l h₀ h₁,flat_inj ?_,flat_inj ?_⟩⟩⟩
  · change i ▷ Δ[1] ≫ flatten (roll l h₀ h₁) = flatten a
    exact (congrArg (fun z => i ▷ Δ[1] ≫ z) (flat_roll l h₀ h₁)).trans hl
  · change flatten (roll l h₀ h₁) ≫ (evaluate m).map p = flatten w
    exact (congrArg (fun z => z ≫ (evaluate m).map p) (flat_roll l h₀ h₁)).trans he

section Right
variable {A B X Y : SSet.{u}}

def traceEquiv (K X : SSet.{u}) :
    (K ⟶ SimplicialPaths X) ≃ (K ⊗ Δ[1] ⟶ X) where
  toFun f := (β_ K (Δ[1] : SSet.{u})).hom ≫ uncurry f
  invFun h := curry ((β_ K (Δ[1] : SSet.{u})).inv ≫ h)
  left_inv f := by simp
  right_inv h := by simp

lemma trace_left (i : A ⟶ B) (a : B ⟶ SimplicialPaths X) :
    traceEquiv _ _ (i ≫ a) = i ▷ Δ[1] ≫ traceEquiv _ _ a := by
  dsimp [traceEquiv]
  rw [uncurry_natural_left]
  rfl

lemma trace_right (p : X ⟶ Y) (a : A ⟶ SimplicialPaths X) :
    traceEquiv _ _ (a ≫ (ihom Δ[1]).map p) = traceEquiv _ _ a ≫ p := by
  dsimp [traceEquiv]
  rw [uncurry_natural_right, Category.assoc]

lemma trace_start (a : A ⟶ SimplicialPaths X) :
    SSet.ι₀ ≫ traceEquiv _ _ a = a ≫ pathEnd 0 _ := by
  rw [comp_pathEnd]
  rfl

lemma trace_finish (a : A ⟶ SimplicialPaths X) :
    SSet.ι₁ ≫ traceEquiv _ _ a = a ≫ pathEnd 1 _ := by
  rw [comp_pathEnd]
  rfl

lemma path_lift (i : A ⟶ B) [Mono i] (p : X ⟶ Y) (hp : (monomorphisms SSet).rlp p)
    (a : A ⟶ SimplicialPaths X) (b c : B ⟶ X) (w : B ⟶ SimplicialPaths Y)
    (ha : a ≫ pathEnd 0 _ = i ≫ b) (ha' : a ≫ pathEnd 1 _ = i ≫ c)
    (hw : a ≫ (ihom Δ[1]).map p = i ≫ w)
    (hb : b ≫ p = w ≫ pathEnd 0 _) (hc : c ≫ p = w ≫ pathEnd 1 _) :
    ∃ l : B ⟶ SimplicialPaths X, i ≫ l = a ∧ l ≫ pathEnd 0 _ = b ∧
      l ≫ pathEnd 1 _ = c ∧ l ≫ (ihom Δ[1]).map p = w := by
  obtain ⟨z,hz,h₀,h₁,e⟩ := prism_lift i p hp (traceEquiv _ _ a) b c (traceEquiv _ _ w)
    (by rw [trace_start,ha]) (by rw [trace_finish,ha'])
    (by rw [← trace_right,hw,trace_left]) (by rw [trace_start,hb]) (by rw [trace_finish,hc])
  obtain ⟨l,rfl⟩ := (traceEquiv B X).surjective z
  rw [trace_start] at h₀
  rw [trace_finish] at h₁
  exact ⟨l,(traceEquiv _ _).injective (by rw [trace_left,hz]),h₀,h₁,
    (traceEquiv _ _).injective (by rw [trace_right,e])⟩
end Right

abbrev sourceAt (X : SimSpec.{u}) (n : ℕ) : pathsAtLevel X n ⟶ (X.level n).obj :=
  pullback.fst _ _
abbrev trackAt (X : SimSpec.{u}) (n : ℕ) :
    pathsAtLevel X n ⟶ SimplicialPaths (loopsAt (X.level (n+1))) :=
  pullback.snd _ _

lemma start_eq (X : SimSpec.{u}) (n : ℕ) :
    trackAt X n ≫ pathEnd 0 _ = sourceAt X n ≫ suspensionMap X n := by
  unfold sourceAt trackAt
  rw [pullback.condition]; simp

lemma trivial_test {X Y : SimSpec.{u}} {p : X ⟶ Y} (hp : PermutationSpec.trivial p) :
    stableTest p := by
  constructor
  · intro n k j
    exact level_rlp hp n _ (monomorphisms.infer_property _)
  intro n k a v w ha hw hv
  let i := (SSet.boundary.{u} k).ι
  have e₁ : pathMap p n ≫ sourceAt Y n = sourceAt X n ≫ (evaluate n).map p :=
    by simp [pathMap,sourceAt]; rfl
  have e₂ : pathMap p n ≫ trackAt Y n =
      trackAt X n ≫ (ihom Δ[1]).map (loopMap p (n+1)) :=
    by simp [pathMap,trackAt]
  have sq : CommSq (a ≫ sourceAt X n) i ((evaluate n).map p) (w ≫ sourceAt Y n) := by
    constructor
    erw [Category.assoc,← e₁,← Category.assoc,hw,Category.assoc]
  have : sq.HasLift := (hp n k).sq_hasLift sq
  let b := sq.lift ≫ suspensionMap X n
  have left : (a ≫ trackAt X n) ≫ pathEnd 0 _ = i ≫ b := by
    dsimp only [b]
    rw [Category.assoc,start_eq,← Category.assoc i,sq.fac_left,Category.assoc]
  have right : (a ≫ trackAt X n) ≫ pathEnd 1 _ = i ≫ v := by
    rw [Category.assoc]
    exact ha
  have mid : (a ≫ trackAt X n) ≫ (ihom Δ[1]).map (loopMap p (n+1)) = i ≫ w ≫ trackAt Y n := by
    rw [Category.assoc,← e₂,← Category.assoc,hw,Category.assoc]
  have bot : b ≫ loopMap p (n+1) = (w ≫ trackAt Y n) ≫ pathEnd 0 _ := by
    dsimp only [b]
    erw [Category.assoc,susp_nat,← Category.assoc,sq.fac_right,Category.assoc,Category.assoc,start_eq]
    rfl
  obtain ⟨l,h₁,h₂,h₃,h₄⟩ := path_lift i _ (loops_rlp hp (n+1))
    (a ≫ trackAt X n) b v (w ≫ trackAt Y n) left right mid bot
    (by rw [Category.assoc]; exact hv)
  let z : Δ[k] ⟶ pathsAtLevel X n := pullback.lift sq.lift l (by rw [Category.comp_id,h₂])
  have zl : z ≫ sourceAt X n = sq.lift := pullback.lift_fst _ _ _
  have zr : z ≫ trackAt X n = l := pullback.lift_snd _ _ _
  refine ⟨z,pullback.hom_ext ?_ ?_,?_,pullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc,zl]; exact sq.fac_left
  · rw [Category.assoc,zr]; exact h₁
  · change z ≫ trackAt X n ≫ pathEnd 1 _ = v
    rw [← Category.assoc,zr,h₃]
  · rw [Category.assoc,e₁]
    erw [← Category.assoc,zl,sq.fac_right]
    rfl
  · rw [Category.assoc,e₂,← Category.assoc,zr,h₄]

abbrev TestIndex := (ℕ × (Σ k : ℕ, Fin (k+2))) ⊕ (ℕ × ℕ)
def cell (F : FreeData.{u}) : TestIndex → CategoryTheory.Arrow SimSpec.{u} :=
  Sum.elim (fun x => CategoryTheory.Arrow.mk ((F.F x.1).map Λ[x.2.1+1,x.2.2].ι))
    (fun x => CategoryTheory.Arrow.mk (testCell ∂Δ[x.2].ι x.1 F))

lemma cell_iff (F : FreeData.{u}) {X Y : SimSpec.{u}} (p : X ⟶ Y) :
    (∀ i, HasLiftingProperty (cell F i).hom p) ↔ stableTest p := by
  constructor
  · intro h
    exact ⟨fun n k j => ((F.adj n).hasLiftingProperty_iff _ _).mp (h (.inl (n,⟨k,j⟩))),
      fun n k => (testCell_iff ∂Δ[k].ι n F p).mp (h (.inr (n,k)))⟩
  · rintro h (⟨n,k,j⟩|⟨n,k⟩)
    · exact ((F.adj n).hasLiftingProperty_iff _ _).mpr (h.1 n k j)
    · exact (testCell_iff ∂Δ[k].ι n F p).mpr (h.2 n k)

end Construction
theorem finiteTests (F : ℕ → SSet.{u} ⥤ SimSpec.{u}) (a : ∀ m, F m ⊣ evaluate m)
    [HasColimitsOfSize.{u,u} SimSpec.{u}]
    (hf : ∀ m (K : SSet.{u}) [K.Finite], IsFinitelyPresentable.{u} ((F m).obj K)) :
    ∃ (I : Type u) (A B : I → SimSpec.{u}) (s : ∀ i, A i ⟶ B i),
    (∀ i, IsFinitelyPresentable.{u} (A i)) ∧
    (MorphismProperty.ofHoms s).rlp = stableTest ∧
    MorphismProperty.ofHoms s ≤ PermutationSpec.trivial.llp := by
  let D : FreeData.{u} := ⟨F,a,hf⟩
  refine ⟨ULift.{u} TestIndex,fun i => (cell D i.down).left,fun i => (cell D i.down).right,
    fun i => (cell D i.down).hom,?_,?_,?_⟩
  · rintro ⟨⟨n,k,j⟩|⟨n,k⟩⟩
    · exact hf n (Λ[k+1,j] : SSet.{u})
    · exact (boundaryRep ∂Δ[k].ι n D).fp
  · ext X Y p
    rw [← cell_iff D]
    constructor
    · intro h i
      exact h _ (MorphismProperty.ofHoms.mk (ULift.up i))
    · rintro h _ _ _ ⟨i⟩
      exact h i.down
  · rintro _ _ _ ⟨i⟩ X Y p hp
    exact (cell_iff D p).mpr (trivial_test hp) i.down

end IndexGeometry.TOP05.PermutationUnit.Unions
