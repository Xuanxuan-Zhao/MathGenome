import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSegalFlagResolution

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotSegalFullyFaithful
open Mot MotCategoriesComparison


variable {A B C D T U : SSet.{u}}

@[ext] structure Transformation (C D T : SSet.{u}) where
  app : ∀ i, (gamma.obj C).obj i ⊗ T ⟶ (gamma.obj D).obj i
  natural : ∀ {i j} (a : i ⟶ j),
    ((gamma.obj C).map a ▷ T) ≫ app j = app i ≫ (gamma.obj D).map a

def changeParameter (f : Transformation C D T) (a : U ⟶ T) : Transformation C D U where
  app i := (_ ◁ a) ≫ f.app i
  natural := by
    intro i j b
    rw [← Category.assoc,← whisker_exchange,Category.assoc,f.natural,Category.assoc]

def transformations (C D : SSet.{u}) : SSet.{u} where
  obj n := Transformation C D (stdSimplex.obj n.unop)
  map a := ↾fun f => changeParameter f (stdSimplex.map a.unop)
  map_id := by
    intro n
    ext f : 3
    apply Transformation.ext
    funext i
    change (_ ◁ stdSimplex.map (𝟙 _)) ≫ f.app i = _
    rw [CategoryTheory.Functor.map_id,whiskerLeft_id,Category.id_comp]
    rfl
  map_comp := by
    intro n m l a b
    ext f : 3
    apply Transformation.ext
    funext i
    change (_ ◁ stdSimplex.map (b.unop ≫ a.unop)) ≫ f.app i =
      (_ ◁ stdSimplex.map b.unop) ≫ (_ ◁ stdSimplex.map a.unop) ≫ f.app i
    rw [Functor.map_comp,MonoidalCategory.whiskerLeft_comp,Category.assoc]

abbrev up := SSet.uliftFunctor.{u+1,u}

open MotSegalFlagResolution Strict

structure Transport (n : ℕ) where
  simplex : up.obj Δ[n] ≅ Δ[n]
  bd : up.obj (∂Δ[n] : SSet.{u}) ≅ (∂Δ[n] : SSet.{u+1})
  prism : up.obj (Δ[n] ⊗ Δ[1]) ≅ Δ[n] ⊗ Δ[1]
  wall : up.obj ((∂Δ[n] : SSet.{u}) ⊗ Δ[1]) ≅ (∂Δ[n] : SSet.{u+1}) ⊗ Δ[1]
  inc : up.map (∂Δ[n]).ι ≫ simplex.hom = bd.hom ≫ (∂Δ[n]).ι
  side : up.map ((∂Δ[n]).ι ▷ Δ[1]) ≫ prism.hom = wall.hom ≫ ((∂Δ[n]).ι ▷ Δ[1])
  start : up.map SSet.ι₀ ≫ prism.hom = simplex.hom ≫ SSet.ι₀
  stop : up.map SSet.ι₁ ≫ prism.hom = simplex.hom ≫ SSet.ι₁
  proj : up.map (fst _ _) ≫ simplex.hom = prism.hom ≫ fst _ _
  startBd : up.map SSet.ι₀ ≫ wall.hom = bd.hom ≫ SSet.ι₀
  stopBd : up.map SSet.ι₁ ≫ wall.hom = bd.hom ≫ SSet.ι₁
  projBd : up.map (fst _ _) ≫ bd.hom = wall.hom ≫ fst _ _

variable {x y : Vertex simplicialSpaces.{u}}

def readPanel (f : up.obj T ⟶ mappingSpace x y) :
    simplexIndex.{u}.op ⊗ (Δ[1] ⊗ up.obj T) ⟶ Spaces.{u} :=
  uncurry (uncurry (f ≫ forgetEndpoints _ _))

structure Representation (C D : SSet.{u}) (R : Resolution (gamma.obj C))
    (x y : Vertex simplicialSpaces.{u})
    (i : up.obj (transformations C D) ⟶ mappingSpace x y) where
  coherent : ∀ T, (up.obj T ⟶ mappingSpace x y) ≃ (R.W.obj T ⟶ gamma.obj D)
  strict : ∀ T, (up.obj T ⟶ up.obj (transformations C D)) ≃
    ((tensor (gamma.obj C)).obj T ⟶ gamma.obj D)
  cohNat : ∀ {U T} (k : U ⟶ T) f, coherent U (up.map k ≫ f) = R.W.map k ≫ coherent T f
  strNat : ∀ {U T} (k : U ⟶ T) f, strict U (up.map k ≫ f) =
    (tensor (gamma.obj C)).map k ≫ strict T f
  square : ∀ {T} f, coherent T (f ≫ i) = R.project.app T ≫ strict T f
  eval : ∀ {T} f j m (z : ((gamma.obj C).obj j).obj (op m)) (t : T.obj (op m)),
    ((strict T f).app j).app _ (z,t) =
      (((f.app _ ⟨t⟩).down).app j).app _ (z,stdSimplex.objEquiv.symm (𝟙 m))
  action : ∀ {T} (f : up.obj T ⟶ mappingSpace x y) {n m : SimplexCategory}
    (q : simplexIndex.{u}.op.obj (op n)) (p : n ⟶ ⦋1⦌) (t : T.obj (op n))
    {a b : Index n} {s : Flag n m} (h : Admissible a b s)
    (e : p.toOrderHom a = 0) (v : p.toOrderHom b = 1)
    (z : ((gamma.obj C).obj ((indices q).obj a)).obj (op m)),
    let L : CoherentSimplex KanComplex.{u} false n :=
      (readPanel f).app _ (q,stdSimplex.objEquiv.symm p,⟨t⟩)
    ∃ w : (L.ob a).val.obj (op m), HEq w z ∧ HEq (run (L.act a b m s h) w)
      (((coherent T f).app _).app _ (R.gen ⟨n,indices q,p,t,a,b,s,h,e,v,z,𝟙 _⟩))

def Expected.representation : Prop :=
  ∀ (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory] (R : Resolution (gamma.obj C))
    (x y : Vertex simplicialSpaces.{u}), IsGamma C x → IsGamma D y →
    ∃ i, Nonempty (Representation C D R x y i)

def Expected.transport : Prop := ∀ n, Nonempty (Transport.{u} n)
end GeoVolumeTwo.MotSegalFullyFaithful
