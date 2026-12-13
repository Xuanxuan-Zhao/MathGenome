import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteProd
import Mathlib.CategoryTheory.Presentable.IsCardinalFiltered
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotMapping

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u w

/- A reduced product over tails. Partial families allow empty spaces at early
indices. The transition maps are restrictions, so no monicity is required. -/
namespace GeoVolumeTwo.MotFilteredLimits.Tails
open GeoVolumeTwo.Mot SSet
variable {I : Type u} [SemilatticeSup I]

structure Rep (A : I → Type w) where
  start : I
  get : ∀ i, start ≤ i → A i

namespace Rep
variable {A B C : I → Type w}

def Same (x y : Rep A) : Prop :=
  ∃ k : I, x.start ≤ k ∧ y.start ≤ k ∧
    ∀ i, k ≤ i → ∀ hx hy, x.get i hx = y.get i hy

def setoid (A : I → Type w) : Setoid (Rep A) where
  r := Same
  iseqv := by
    constructor
    · intro x
      exact ⟨x.start,le_rfl,le_rfl,fun _ _ _ _ => rfl⟩
    · rintro x y ⟨k,a,b,h⟩
      exact ⟨k,b,a,fun i e _ _ => (h i e _ _).symm⟩
    · rintro x y z ⟨k,a,b,h⟩ ⟨l,c,d,g⟩
      refine ⟨k ⊔ l,a.trans le_sup_left,d.trans le_sup_right,?_⟩
      intro i e hx hz
      have f : k ≤ i := le_sup_left.trans e
      exact (h i f hx (b.trans f)).trans (g i (le_sup_right.trans e) _ hz)

def map (f : ∀ i, A i → B i) (x : Rep A) : Rep B :=
  ⟨x.start, fun i h => f i (x.get i h)⟩
end Rep

def Germ (A : I → Type w) := Quotient (Rep.setoid A)

namespace Germ
variable {A B C : I → Type w}

def mk (x : Rep A) : Germ A := Quotient.mk _ x

lemma eq (x y : Rep A) : mk x = mk y ↔ x.Same y :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound (s := Rep.setoid A) h⟩

lemma surj (x : Germ A) : ∃ y, mk y = x := Quotient.exists_rep x

def map (f : ∀ i, A i → B i) : Germ A → Germ B :=
  Quotient.map (Rep.map f) (by
    rintro x y ⟨k,a,b,h⟩
    exact ⟨k,a,b,fun i e u v => congrArg (f i) (h i e u v)⟩)

lemma map_mk (f : ∀ i, A i → B i) (x : Rep A) :
    map f (mk x) = mk (x.map f) := rfl

lemma map_id (f : ∀ i, A i → A i) (hf : ∀ i x, f i x = x) (x : Germ A) :
    map f x = x := by
  obtain ⟨y,rfl⟩ := surj x
  exact (eq _ _).mpr ⟨y.start,le_rfl,le_rfl,fun i _ _ _ => hf i _⟩

lemma map_comp (f : ∀ i, A i → B i) (g : ∀ i, B i → C i) (h : ∀ i, A i → C i)
    (w : ∀ i x, g i (f i x) = h i x) (x : Germ A) : map g (map f x) = map h x := by
  obtain ⟨y,rfl⟩ := surj x
  exact (eq _ _).mpr ⟨y.start,le_rfl,le_rfl,fun i _ _ _ => w i _⟩

def const [Nonempty I] {X : Type w} (x : X) : Germ (fun _ : I => X) :=
  mk ⟨Classical.arbitrary I,fun _ _ => x⟩

lemma const_inj [Nonempty I] {X : Type w} :
    Function.Injective (const (I := I) (X := X)) := by
  intro x y h
  obtain ⟨k,a,b,e⟩ := (eq _ _).mp h
  exact e k le_rfl a b
end Germ

variable (X : I → SSet.{u})

def reduced (Y : I → SSet.{w}) : SSet.{max u w} where
  obj m := Germ (fun i => (Y i).obj m)
  map f := ↾(Germ.map fun i => (Y i).map f)
  map_id := by
    intro m
    ext x
    exact Germ.map_id (fun i => (Y i).map (𝟙 m)) (by intros; simp) x
  map_comp := by
    intro a b c f g
    ext x
    exact (Germ.map_comp (fun i => (Y i).map f) (fun i => (Y i).map g)
      (fun i => (Y i).map (f ≫ g)) (by intros; simp) x).symm

def diagonalMap (I : Type u) [SemilatticeSup I] [Nonempty I] (A : SSet.{u}) :
    A ⟶ reduced (fun _ : I => A) where
  app _ := ↾Germ.const
  naturality := by intros; rfl

def tail (k : I) : SSet.{u} where
  obj m := ∀ i, k ≤ i → (X i).obj m
  map f := ↾fun x i h => (X i).map f (x i h)
  map_id := by intros; ext x i h; simp
  map_comp := by intros; ext x i h; simp

def projection (k i : I) (h : k ≤ i) : tail X k ⟶ X i where
  app _ := ↾fun x => x i h
  naturality := by intros; rfl

def system : I ⥤ SSet.{u} where
  obj := tail X
  map f :=
    { app := fun _ => ↾fun x i h => x i (leOfHom f |>.trans h)
      naturality := by intros; rfl }
  map_id := by intros; rfl
  map_comp := by intros; rfl

def includeTail (k : I) : tail X k ⟶ reduced X where
  app _ := ↾fun x => Germ.mk ⟨k,x⟩
  naturality := by intros; rfl

def cocone : Limits.Cocone (system X) where
  pt := reduced X
  ι :=
    { app := includeTail X
      naturality := by
        intro i j f
        ext m x
        exact (Germ.eq _ _).mpr ⟨j,le_rfl,leOfHom f,fun _ _ _ _ => rfl⟩ }

def descend (c : Limits.Cocone (system X)) : reduced X ⟶ c.pt where
  app m := ↾(Quotient.lift (s := Rep.setoid (fun i => (X i).obj m))
    (fun x => (c.ι.app x.start).app m x.get) (by
      rintro x y ⟨k,a,b,e⟩
      have w : ((system X).map (homOfLE a)).app m x.get =
          ((system X).map (homOfLE b)).app m y.get := funext fun i => funext fun h => e i h _ _
      have t (z : Rep (fun i => (X i).obj m)) (h : z.start ≤ k) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app (c.w (homOfLE h)) m) z.get
      exact (t x a).symm.trans ((congrArg ((c.ι.app k).app m) w).trans (t y b))))
  naturality := by
    intro m l f
    ext x
    obtain ⟨x,rfl⟩ := Germ.surj x
    exact NatTrans.naturality_apply (c.ι.app x.start) f x.get

def colimit : Limits.IsColimit (cocone X) where
  desc := descend X
  fac := by intros; rfl
  uniq c f h := by
    ext m x
    obtain ⟨x,rfl⟩ := Germ.surj x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (h x.start) m) x.get

lemma realization [Nonempty I] {A : SSet.{u}} [A.Finite] (p : A ⟶ reduced X) :
    ∃ k : I, ∃ a : A ⟶ tail X k, a ≫ includeTail X k = p :=
  IsFinitelyPresentable.exists_hom_of_isColimit (colimit X) p

theorem kan (Sp : I → SSet.{u}) [Nonempty I] (h : ∀ i, (Sp i).KanComplex) : (reduced Sp).KanComplex := by
  apply (HomotopicalAlgebra.isFibrant_iff _).mpr
  constructor
  rw [modelCategoryQuillen.fibrations_eq]
  intro A B f hf
  simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n,⟨j⟩⟩ := hf
  refine ⟨fun {p _} _ => ?_⟩
  obtain ⟨k,a,ha⟩ := realization _ p
  choose b hb using fun i hi => KanComplex.hornFilling (a ≫ projection Sp k i hi)
  let t : Δ[n+1] ⟶ tail Sp k :=
    { app := fun m => ↾fun x i hi => (b i hi).app m x
      naturality := by
        intro m l f
        ext x; funext i hi
        exact NatTrans.naturality_apply (b i hi) f x }
  have e : (horn _ j).ι ≫ t = a := by
    ext m x; funext i hi
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (hb i hi).symm m) x
  exact ⟨⟨t ≫ includeTail Sp k,by rw [← Category.assoc,e,ha],by subsingleton⟩⟩

end GeoVolumeTwo.MotFilteredLimits.Tails

namespace GeoVolumeTwo.MotFilteredLimits.Tails
open GeoVolumeTwo.Mot SSet
variable {I : Type u} [SemilatticeSup I] {A B C : I → SSet.{u}} {n m l : SimplexCategory}

def map (f : ∀ i, A i ⟶ B i) : reduced A ⟶ reduced B where
  app m := ↾(Germ.map fun i => (f i).app m)
  naturality := by
    intro m l g
    ext x
    exact Germ.map_comp (fun i => (A i).map g) (fun i => (f i).app l)
      (fun i x => (B i).map g ((f i).app m x)) (fun i x => NatTrans.naturality_apply (f i) g x) x
      |>.trans (Germ.map_comp (fun i => (f i).app m) (fun i => (B i).map g)
        _ (fun _ _ => rfl) x).symm

def action (f : ∀ i, Family m (A i) (B i)) : Family m (reduced A) (reduced B) where
  app l := ↾fun x => Germ.map (fun i z => (f i).app l (x.1,z)) x.2
  naturality := by
    intro a b g
    ext x
    obtain ⟨s,t⟩ := x
    obtain ⟨t,rfl⟩ := Germ.surj t
    refine (Germ.eq _ _).mpr ⟨t.start,le_rfl,le_rfl,?_⟩
    intro i e h h₂
    let y : (stdSimplex.obj m ⊗ A i).obj a := (s,t.get i h)
    exact NatTrans.naturality_apply (f i) g y

lemma action_pre (f : ∀ i, Family m (A i) (B i)) (g : l ⟶ m) :
    action (fun i => (stdSimplex.map g ▷ A i) ≫ f i) =
      (stdSimplex.map g ▷ reduced A) ≫ action f := rfl

variable [Nonempty I]

def space (X : I → Space.{u}) : Space.{u} :=
  ⟨reduced (fun i => (X i).val),kan _ (fun i => (X i).property)⟩

abbrev Simplex (n : SimplexCategory) := CoherentSimplex KanComplex.{u} false n

def simplex (x : I → Simplex.{u} n) : Simplex.{u} n where
  ob a := space (fun i => (x i).ob a)
  act a b m s h := action (fun i => (x i).act a b m s h)
  inv := by intros; contradiction
  natural a b m s h l f k := by
    change action (fun i => (x i).act a b l _ k) = _
    simp_rw [fun i => (x i).natural a b m s h l f k]
    rfl
  unit a m s h e y := Germ.map_id (fun i => run ((x i).act _ _ _ _ h))
    (fun i => (x i).unit a m s h e) y
  comp a b c m s t r h g d e y :=
    (Germ.map_comp (fun i => run ((x i).act _ _ _ _ h)) (fun i => run ((x i).act _ _ _ _ g))
      (fun i => run ((x i).act _ _ _ _ d))
      (fun i z => ((x i).comp a b c m s t r h g d e z).symm) y).symm

def diagram {K : SSet.{u+1}} (F : I → (K ⟶ Spaces.{u})) : K ⟶ Spaces.{u} where
  app m := ↾fun x => simplex (fun i => (F i).app m x)
  naturality := by
    intro a b g
    ext x
    change simplex (fun i => (F i).app _ (K.map g x)) = _
    simp_rw [NatTrans.naturality_apply]
    rfl

def power (I : Type u) [SemilatticeSup I] [Nonempty I] : Spaces.{u} ⟶ Spaces.{u} :=
  diagram (fun _ : I => 𝟙 Spaces)

def evaluate {J : SSet.{u+1}} (j : I → Vertex J) : Mapping J Spaces.{u} ⟶ Spaces.{u} :=
  diagram (fun i => Diagram.evaluate _ (j i))

end GeoVolumeTwo.MotFilteredLimits.Tails
namespace GeoVolumeTwo.MotFilteredLimits.Tails
open GeoVolumeTwo.Mot SSet
variable {κ : Cardinal.{u}} [reg : Fact κ.IsRegular] {J : SSet.{u+1}} [Small.{u} J.N]

abbrev Index (κ : Cardinal.{u}) (J : SSet.{u+1}) [Small.{u} J.N] :=
  HasCardinalLT.Set (Shrink.{u} J.N) κ

instance indexSup : SemilatticeSup (Index κ J) where
  sup a b := ⟨a.val ∪ b.val,hasCardinalLT_union reg.out.aleph0_le a.property b.property⟩
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ := Set.union_subset

instance indexNonempty : Nonempty (Index κ J) :=
  ⟨⟨∅,hasCardinalLT_of_finite _ _ reg.out.aleph0_le⟩⟩

def chart (s : Shrink.{u} J.N) : J.Subcomplex :=
  Subcomplex.range (SSet.yonedaEquiv.symm ((equivShrink.{u} J.N).symm s).simplex)

def region (i : Index κ J) : J.Subcomplex := ⨆ s : i.val, chart (J := J) s.val

lemma regionSmall (i : Index κ J) : HasCardinalLT (region i).toSSet.N κ := by
  let U (s : i.val) := chart (J := J) s.val
  let V := ⨆ s, U s
  let f : (Σ s, (U s).toSSet.N) → V.toSSet.N := fun z =>
    N.mk ((Subcomplex.homOfLE (le_iSup U z.1)).app _ z.2.simplex)
      (by simpa only [nonDegenerate_iff_of_mono] using z.2.nonDegenerate)
  apply (hasCardinalLT_sigma (fun s => (U s).toSSet.N) κ i.property
    (fun s => by unfold U chart; exact hasCardinalLT_of_finite _ _ reg.out.aleph0_le)).of_surjective f
  intro t
  obtain ⟨m,⟨⟨x,hx⟩,hn⟩,rfl⟩ := t.mk_surjective
  simp only [V,U,Subfunctor.iSup_obj,Set.mem_iUnion] at hx
  obtain ⟨s,hs⟩ := hx
  rw [Subcomplex.mem_nonDegenerate_iff] at hn
  exact ⟨⟨s,N.mk ⟨x,hs⟩ (by rwa [Subcomplex.mem_nonDegenerate_iff])⟩,rfl⟩

lemma supported (κ : Cardinal.{u}) [r : Fact κ.IsRegular]
    (n : SimplexCategoryᵒᵖ) (x : J.obj n) :
    ∃ k : Index κ J, ∀ i : Index κ J, k ≤ i → x ∈ (region i).obj n := by
  obtain ⟨m,f,_,y,rfl⟩ := J.exists_nonDegenerate x
  let s := N.mk y.val y.property
  let a := equivShrink.{u} J.N s
  refine ⟨⟨{a},hasCardinalLT_of_finite _ _ r.out.aleph0_le⟩,fun i hi => ?_⟩
  simp only [region,Subfunctor.iSup_obj,Set.mem_iUnion]
  refine ⟨⟨a,hi (Set.mem_singleton a)⟩,?_⟩
  change J.map f.op y.val ∈ (chart (J := J) a).obj n
  unfold chart a
  rw [Equiv.symm_apply_apply]
  exact ⟨stdSimplex.objEquiv.symm f,rfl⟩

open Mot.MappingCore

def stage (h : FilteredAt κ J) (i : Index κ J) : Vertex (cocones (region i).ι) :=
  Classical.choice (h.2 _ (regionSmall i) _)

def tip (h : FilteredAt κ J) (i : Index κ J) := apex _ (stage h i)

def family {A C : SSet.{u+1}} (F : Index κ J → (A ⟶ C)) :
    A ⟶ reduced (fun _ : Index κ J => C) where
  app n := ↾fun x => Germ.mk ⟨Classical.arbitrary _,fun i _ => (F i).app n x⟩
  naturality := by
    intro n m f
    ext x
    apply (Germ.eq _ _).mpr
    exact ⟨_,le_rfl,le_rfl,fun i _ _ _ => NatTrans.naturality_apply (F i) f x⟩

end GeoVolumeTwo.MotFilteredLimits.Tails

namespace GeoVolumeTwo.MotFilteredLimits.Tails
open GeoVolumeTwo.Mot SSet
variable {K : SSet.{u+1}}

/-- The two components of postcomposition on the pullback of endpoints. -/
def coneImage {C D : SSet.{u+1}} (F : K ⟶ C) (T : C ⟶ D) :
    cones F ⟶ cones (F ≫ T) where
  app n := ↾fun c => ⟨(T.app n c.val.1,
    ((ihom Δ[1]).map ((ihom K).map T)).app n c.val.2), by
      have d : T ≫ diagonal K D = diagonal K C ≫ (ihom K).map T := by
        apply uncurry_injective
        rw [diagonal,diagonal,uncurry_natural_left,uncurry_natural_right,uncurry_curry,uncurry_curry]
        rfl
      have f : T ≫ fixedDiagram (F ≫ T) = fixedDiagram F ≫ (ihom K).map T := by
        unfold fixedDiagram name
        rw [← Category.assoc,show T ≫ toUnit _ = toUnit _ from
          SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.assoc]
        congr 1
      have e (i : Fin 2) : (ihom Δ[1]).map ((ihom K).map T) ≫ evalAt _ 1 i =
          evalAt _ 1 i ≫ (ihom K).map T := by
        have aux {A : SSet.{u+1}} (p : Mapping Δ[1] (Mapping K C) ⟶ Mapping Δ[1] A) :
            MappingCore.atEnd i _ ≫ uncurry p = p ≫ evalAt A 1 i := by
          have y := uncurry_natural_left p (𝟙 (Mapping Δ[1] A))
          rw [Category.comp_id] at y
          rw [y, ← Category.assoc]
          rfl
        rw [← aux,← Category.id_comp (evalAt (Mapping K C) 1 i),← aux,
          ← Category.id_comp ((ihom Δ[1]).map ((ihom K).map T)),uncurry_natural_right,
          Category.assoc]
      have step (i : Fin 2) (p : C ⟶ Mapping K C) (r : D ⟶ Mapping K D)
          (a : T ≫ r = p ≫ (ihom K).map T)
          (l : p.app n c.val.1 = (evalAt _ 1 i).app n c.val.2) :
          r.app n (T.app n c.val.1) = (evalAt _ 1 i).app n
            (((ihom Δ[1]).map ((ihom K).map T)).app n c.val.2) := by
        have y := ConcreteCategory.congr_hom (NatTrans.congr_app a n) c.val.1
        have z := ConcreteCategory.congr_hom (NatTrans.congr_app (e i) n) c.val.2
        simp only [NatTrans.comp_app, types_comp_apply] at y z
        rw [y,l,z]
      exact Prod.ext (step 0 _ _ d (congrArg Prod.fst c.property))
        (step 1 _ _ f (congrArg Prod.snd c.property))⟩
  naturality := by
    intro n m g
    ext x
    let c : (Mot.cones F).obj n := x
    have l := NatTrans.naturality_apply T g c.val.1
    have r := NatTrans.naturality_apply ((ihom Δ[1]).map ((ihom K).map T)) g c.val.2
    exact Subtype.ext (Prod.ext l r)

def pointVertex (X : Space.{u}) : Vertex Spaces.{u} where
  ob _ := X
  act _ _ _ _ _ := snd _ _
  inv _ _ _ _ _ h := by contradiction
  natural _ _ _ _ _ _ _ _ := rfl
  unit _ _ _ _ _ _ := rfl
  comp _ _ _ _ _ _ _ _ _ _ _ _ := rfl

def boundaryCondition (T : Spaces.{u} ⟶ Spaces.{u}) (F : K ⟶ Spaces.{u})
    (c : Vertex (cones F)) : Prop :=
  let q := coneImage F T
  ∀ (a : Vertex (cones F)) (X : Space.{u}), a.val.1 = pointVertex X → X.val = 𝟙_ SSet →
    ∀ (n : ℕ) (b : (SSet.boundary n : SSet) ⟶ Mapping Δ[1] (cones F)),
    b ≫ evalAt _ 1 0 = SSet.const a → b ≫ evalAt _ 1 1 = SSet.const c →
    ∃ B : Δ[n] ⟶ Mapping Δ[1] (cones (F ≫ T)),
      B ≫ evalAt _ 1 0 = SSet.const (q.app _ a) ∧
      B ≫ evalAt _ 1 1 = SSet.const (q.app _ c) ∧
      (SSet.boundary n).ι ≫ B = b ≫ (ihom Δ[1]).map q

namespace Expected
def boundaryType := type_of% (@boundaryCondition.{u})

def evaluation : Prop :=
  ∀ {I : Type u} [SemilatticeSup I] [Nonempty I] {K J : SSet.{u+1}}
    {κ : Cardinal.{u}} [Fact κ.IsRegular] [IsCardinalFiltered I κ]
    (_ : HasCardinalLT K.N κ) (_ : Small.{u} J.N)
    (j : I → Vertex J) (D : K ⟶ Mapping J Spaces.{u}) (d : Vertex (cones D)),
    IsLimit D d → IsLimit (D ≫ evaluate j) ((coneImage D (evaluate j)).app _ d)

def powers : Prop :=
  ∀ {K : SSet.{u+1}} {κ : Cardinal.{u}} [Fact κ.IsRegular]
    (I : Type u) [SemilatticeSup I] [Nonempty I] [IsCardinalFiltered I κ]
    (_ : HasCardinalLT K.N κ) (D : K ⟶ Spaces.{u}) (d : Vertex (cones D)),
    IsLimit D d → IsLimit (D ≫ power I) ((coneImage D (power I)).app _ d)

def prism : Prop :=
  ∀ {κ : Cardinal.{u}} [Fact κ.IsRegular] {J : SSet.{u+1}} [Small.{u} J.N]
    (h : FilteredAt κ J), Nonempty (MappingCore.Prism (𝟙_ SSet)
      (family (fun _ : Index κ J => 𝟙 J))
      (family (fun i : Index κ J => SSet.const (X := J) (tip h i))))

def diagonalPath : Prop :=
  ∀ (I : Type u) [SemilatticeSup I] [Nonempty I],
    ∃ H : MappingCore.Prism (𝟙_ SSet) (𝟙 Spaces.{u}) (power I),
      (∀ (n : SimplexCategory) (z : (Spaces.{u} ⊗ (Δ[1] ⊗ 𝟙_ SSet)).obj (op n))
        (a b : Mot.Index n) (m : SimplexCategory) (s : Flag n m) (w : Admissible a b s),
        (stdSimplex.objEquiv z.2.1).toOrderHom a = 0 →
        (stdSimplex.objEquiv z.2.1).toOrderHom b = 1 →
        HEq (run ((H.val.app _ z).act a b m s w))
          (fun x => Germ.const (I := I) (run (z.1.act a b m s w) x))) ∧
      let d := curry ((β_ Δ[1] Spaces).hom ≫ (Spaces ◁ (ρ_ Δ[1]).inv) ≫ H.val)
      d ≫ evalAt _ 1 0 = 𝟙 _ ∧ d ≫ evalAt _ 1 1 = power I
end Expected
end GeoVolumeTwo.MotFilteredLimits.Tails
