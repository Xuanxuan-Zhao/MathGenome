import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MOTA01
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotCorr

noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open P202Specs P202Specs.RelativeSingularChains P202Specs.CohomologyPairs
namespace GeoVolumeTwo.Betti.Action
open MotCorr Fundamental GeoVolumeTwo.Betti.Dual Rational Comparison

abbrev Obj := MotProduct.Variety ℂ
abbrev alg (X : Obj) : Analytification.Variety := Over.mk X.p
abbrev space (X : Obj) := full (alg X)
abbrev B (X : Obj) (i : ℤ) := Co (space X) i
abbrev grade (X : Obj) (j m : ℤ) := B X (j + 2*m)

variable {X Y Z : Obj}

abbrev overMap (f : Mor X Y) : alg X ⟶ alg Y := Over.homMk f.val f.property
abbrev fst (P : Products ℂ) (X Y : Obj) : Mor (prod P X Y) X :=
  ⟨pullback.fst _ _,rfl⟩
abbrev snd (P : Products ℂ) (X Y : Obj) : Mor (prod P X Y) Y :=
  ⟨pullback.snd _ _,(pullback.condition).symm⟩

instance algNoeth (X : Obj) : IsNoetherian (alg X).left := X.noeth

structure Data (X : Obj) where
  model : Model (alg X) (space X)
  incl : ∀ t, model.incl t = t
  pd : PD model X.dim
  cl : ∀ r, ClassMap (alg X) X.dim r
  represents : ∀ r, RepresentsClass pd r (cl r)

structure Maps where
  map : ∀ {X Y : Obj}, Mor X Y → (space X ⟶ space Y)
  points : ∀ {X Y : Obj} (f : Mor X Y) t, (map f).map t = Analytification.push (overMap f) t

abbrev back (F : Maps) (f : Mor X Y) (i : ℤ) : B Y i →ₗ[ℚ] B X i :=
  ((ordinaryCohomologyFunctor ℚ ℚ i).map (F.map f).map.op).hom

def cupZ (R : RingData) (P : Pair.{0}) (i k : ℤ) :
    Co P i →ₗ[ℚ] Co P k →ₗ[ℚ] Co P (i+k) :=
  if h : 0 ≤ i ∧ 0 ≤ k then
    (((R.ring P.space).product i.toNat k.toNat).compr₂
      (regrade P (show ((i.toNat+k.toNat : ℕ) : ℤ) = i+k by omega)).toLinearMap).compl₁₂
        (regrade P (show i = (i.toNat : ℤ) by omega)).toLinearMap
        (regrade P (show k = (k.toNat : ℤ) by omega)).toLinearMap
  else 0

/-- For r = n-m and i = j+2m the target has degree i+2r. -/
def act (P : Products ℂ) (D : ∀ X, Data X) (F : Maps) (R : RingData)
    (X Y : Obj) (j m n : ℤ) :
    Arrow X Y m n →ₗ[ℚ] grade X j m →ₗ[ℚ] grade Y j n :=
  let W := prod P X Y
  let r := (Y.dim : ℤ) - (n-m)
  let i := j + 2*m
  let k := degree W.dim r
  let t := ((2*Y.dim : ℕ) : ℤ) - (j + 2*n)
  let e : ((2*W.dim : ℕ) : ℤ) - (i+k) = t := by
    dsimp [t,i,k,degree,r]
    omega
  let integrate := ((D Y).pd.dual (j + 2*n)).symm.toLinearMap.comp
    ((Betti.push (F.map (snd P X Y)) t).comp
      ((shift (space W) e).toLinearMap.comp ((D W).pd.dual (i+k)).toLinearMap))
  (((cupZ R (space W) i k).flip.compr₂ integrate).compl₁₂
    ((D W).cl r) (back F (fst P X Y) i))

structure Laws (P : Products ℂ) (C : Operations ℂ) (D : ∀ X, Data X)
    (F : Maps) (R : RingData) : Prop where
  compose : ∀ {X Y Z : Obj} (j m n l : ℤ) (x : Arrow X Y m n) (y : Arrow Y Z n l)
    (u : grade X j m), act P D F R X Z j m l (C.comp x y) u =
      act P D F R Y Z j n l y (act P D F R X Y j m n x u)
  diagonal : ∀ (X : Obj) (j m : ℤ) (u : grade X j m),
    act P D F R X X j m m (C.trans (ident X) m) u = u
  graph : ∀ {X Y : Obj} (f : Mor X Y) (j m : ℤ) (u : grade Y j m),
    act P D F R Y X j m m (C.trans f m) u = back F f _ u

def realization : Prop :=
  ∃ (D : ∀ X, Data X) (F : Maps) (R : RingData),
    ∀ (M : MotProduct.Family.{0}), Good M → ∀ (P : Products ℂ) (C : Operations ℂ),
      Formula C P M → GraphFormula C → Laws P C D F R
end GeoVolumeTwo.Betti.Action
