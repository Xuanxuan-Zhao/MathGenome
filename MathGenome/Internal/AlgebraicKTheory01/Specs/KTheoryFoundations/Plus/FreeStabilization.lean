import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.SmallModuleModels
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.StabilizationHomology
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ProjectiveBaseChange
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.StableGeneralLinear
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.GroupClassifyingSpace

/-! The free-stage comparison with the zero component of projective stabilization. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u

namespace KTheoryFoundations.FreeStabilizationSpec

open Specs.C07 Specs.C02SmallModels StabilizationHomologySpec
open TopologyModelSpec GroupClassifyingSpec SimplicialHomologySpec
open Specs.StableLinear
open _root_.Specs.KTheoryFoundations (MonoidCompletion)

abbrev Projectives (R : Type u) [Ring R] := SmallFiniteProjective R

abbrev underlying (R : Type u) [Ring R] := realizeProjective R

variable (R : Type u) [Ring R]

/-- The free module in the quotient presentation with zero relation submodule. -/
def freeObject (n : ℕ) : Projectives R :=
  ⟨⟨n, ⊥⟩, by
    let : Module.Projective Rᵐᵒᵖ (Fin n → R) := (Specs.freeColumns R n).property.2
    exact Module.Projective.of_equiv' (Submodule.quotEquivOfEqBot _ rfl).symm⟩

abbrev coordinates (n : ℕ) :
    (underlying R).obj (freeObject R n) ≃ₗ[Rᵐᵒᵖ] (Fin n → R) :=
  Submodule.quotEquivOfEqBot _ rfl

/-- A free matrix acts on the chosen presentation by its right-linear column action. -/
def freeAutomorphism {n : ℕ} (g : FiniteGL R n) : freeObject R n ≅ freeObject R n :=
  (underlying R).preimageIso
    (((coordinates R n).trans ((columnEquiv R n g).trans (coordinates R n).symm)).toModuleIso)

/-- The category of free stages, with arrows labeled by a matrix in the target rank.
The arrow with label `1` is the block-stabilization arrow. -/
structure Telescope (R : Type u) : Type u where
  rank : ℕ

abbrev stageObject (n : ℕ) : Telescope R := ⟨n⟩

structure StageHom (n m : Telescope R) where
  rankLE : n.rank ≤ m.rank
  matrix : FiniteGL R m.rank

@[ext] theorem StageHom.ext {n m : Telescope R} {f g : StageHom R n m}
    (h : f.matrix = g.matrix) : f = g := by
  cases f
  cases g
  cases h
  rfl

instance : SmallCategory (Telescope R) where
  Hom := StageHom R
  id _ := ⟨le_rfl, 1⟩
  comp f g := ⟨f.rankLE.trans g.rankLE, g.matrix * blockGL g.rankLE f.matrix⟩
  id_comp f := StageHom.ext R (by simp)
  comp_id f := StageHom.ext R (by
    change 1 * blockGL (le_refl _) f.matrix = f.matrix
    rw [one_mul]
    exact DirectedSystem.map_self' (fun _ _ h => blockGL (R := R) h) f.matrix)
  assoc f g h := StageHom.ext R (by
    change h.matrix * blockGL h.rankLE (g.matrix * blockGL g.rankLE f.matrix) =
      (h.matrix * blockGL h.rankLE g.matrix) * blockGL (g.rankLE.trans h.rankLE) f.matrix
    rw [map_mul, ← mul_assoc]
    rw [DirectedSystem.map_map' (fun _ _ h => blockGL (R := R) h)])

def stageArrow {n m : ℕ} (h : n ≤ m) (g : FiniteGL R m) :
    stageObject R n ⟶ stageObject R m := ⟨h, g⟩

def stage (n : ℕ) : GroupCategory (FiniteGL R n) ⥤ Telescope R where
  obj _ := stageObject R n
  map g := stageArrow R le_rfl g
  map_id _ := rfl
  map_comp f g := StageHom.ext R (by
    let a : FiniteGL R n := f
    let b : FiniteGL R n := g
    change b * a = b * blockGL (le_refl _) a
    rw [DirectedSystem.map_self' (fun _ _ h => blockGL (R := R) h)])

open ALG02GroupTheory.Extensions in
def toStable : Telescope R ⥤ GroupCategory (StableGL R) where
  obj _ := groupObject _
  map {n m} f := ofFinite m.rank f.matrix
  map_id _ := (ofFinite _).map_one
  map_comp f g := by
    change ofFinite _ (g.matrix * blockGL g.rankLE f.matrix) = _
    rw [map_mul, StableSteinberg.ofFinite_blockGL]
    rfl

def telescopeMap {S : Type u} [Ring S] (f : R →+* S) : Telescope R ⥤ Telescope S where
  obj n := stageObject S n.rank
  map a := ⟨a.rankLE, finiteMap f _ a.matrix⟩
  map_id _ := StageHom.ext S ((finiteMap f _).map_one)
  map_comp a b := StageHom.ext S (by
    change finiteMap f _ (b.matrix * blockGL b.rankLE a.matrix) = _
    rw [map_mul, finiteMap_blockGL]
    rfl)

abbrev TelescopeSpace := classifyingSpace.obj (Cat.of (Telescope R))
abbrev telescopePoint : TelescopeSpace R := classifyingVertex (stageObject R 0)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable [HasFiniteBiproducts (Projectives R)]

abbrev ProjectiveFractions := Fractions (Projectives R)

abbrev zeroPair : ProjectiveFractions R := Specs.C07.pair (freeObject R 0) (freeObject R 0)

abbrev FractionSpace := classifyingSpace.obj (Cat.of (ProjectiveFractions R))

/-- The component of the actual zero pair, as a subspace of the stabilization. -/
abbrev ZeroComponent := ↥(pathComponent (classifyingVertex (zeroPair R)))

abbrev zeroPoint : ZeroComponent R := ⟨_, Joined.refl _⟩

def componentInclusion : TopCat.of (ZeroComponent R) ⟶ FractionSpace R :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The preceding block of columns is retained and the new block is appended.
This specifies both legs of the common-addition arrow on the free stages. -/
def IsBlockSum {n m : ℕ} (h : n ≤ m)
    (e : freeObject R (m - n) ⊞ freeObject R n ≅ freeObject R m) : Prop :=
  ∀ x i,
    coordinates R m ((underlying R).map e.hom x) i =
      if hi : i.val < n then
        coordinates R n ((underlying R).map biprod.snd x) ⟨i.val, hi⟩
      else
        coordinates R (m - n) ((underlying R).map biprod.fst x)
          ⟨i.val - n, by omega⟩

/-- The telescope-to-fractions functor with the prescribed common additions
and the prescribed action of finite general linear groups in the second slot. -/
structure FreeStageFunctor where
  functor : Telescope R ⥤ ProjectiveFractions R
  onObjects (n : Telescope R) :
    functor.obj n = Specs.C07.pair (freeObject R n.rank) (freeObject R n.rank)
  blockSum {n m : ℕ} (h : n ≤ m) :
    freeObject R (m - n) ⊞ freeObject R n ≅ freeObject R m
  blockSum_spec {n m : ℕ} (h : n ≤ m) : IsBlockSum R h (blockSum h)
  onArrows {n m : ℕ} (h : n ≤ m) (g : FiniteGL R m) :
    functor.map (stageArrow R h g) =
      eqToHom (onObjects (stageObject R n)) ≫
        Slots.arrow (X := Specs.C07.pair (freeObject R n) (freeObject R n))
          (Y := Specs.C07.pair (freeObject R m) (freeObject R m))
          ⟨freeObject R (m - n), fun b =>
            match b with
            | false => blockSum h
            | true => blockSum h ≪≫ freeAutomorphism R g⟩ ≫
        eqToHom (onObjects (stageObject R m)).symm

abbrev integralCoefficients : ModuleCat.{u} ℤ := ModuleCat.of ℤ (ULift.{u} ℤ)

abbrev integralH (q : ℕ) : TopCat.{u} ⥤ ModuleCat.{u} ℤ :=
  (singularHomology ℤ q).obj integralCoefficients

abbrev stablePoint : BG (StableGL R) := bgPoint _

/-- Data for the based map from the canonical stable BGL through the free-stage
telescope, including the actual map into the zero component. -/
structure Comparison where
  zeroFree : IsZero (freeObject R 0)
  stages : FreeStageFunctor R
  intoComponent : BasedMap (telescopePoint R) (zeroPoint R)
  factor :
    TopCat.ofHom intoComponent.map ≫ componentInclusion R =
      classifyingSpace.map stages.functor.toCatHom
  stableModel : BasedHomotopyEquiv (telescopePoint R) (stablePoint R)
  stableModel_forward :
    stableModel.forward.map = (classifyingSpace.map (toStable R).toCatHom).hom

abbrev Comparison.map (d : Comparison R) : BasedMap (stablePoint R) (zeroPoint R) :=
  d.intoComponent.comp d.stableModel.backward

/-- Scalar extension on the small projective model and on its stabilization.
The additive lift realizes the tensor functor, and on free columns the
comparison uses the standard basis. -/
structure ScalarExtension {S : Type u} [Ring S] [HasFiniteBiproducts (Projectives S)]
    (f : R →+* S) where
  projectives : Projectives R ⥤ Projectives S
  additive : projectives.Additive
  tensorIso : projectives ⋙ underlying S ≅ underlying R ⋙ Specs.BaseChange.functor f
  onFreeObjects (n : ℕ) : projectives.obj (freeObject R n) = freeObject S n
  onColumns (n : ℕ) (x : (underlying R).obj (freeObject R n)) (s : S) (i : Fin n) :
    coordinates S n ((underlying S).map (eqToHom (onFreeObjects n))
      ((tensorIso.app (freeObject R n)).inv (Specs.BaseChange.tmul f x s))) i =
        f (coordinates R n x i) * s
  fractions : ProjectiveFractions R ⥤ ProjectiveFractions S
  onObjects (X : ProjectiveFractions R) :
    fractions.obj X = ⟨fun i => projectives.obj (X.obj i)⟩
  onArrows {X Y : ProjectiveFractions R} (a : Slots.Rep X Y) :
    letI := additive
    letI := preservesBinaryBiproducts_of_preservesBiproducts projectives
    fractions.map (Slots.arrow a) =
      eqToHom (onObjects X) ≫
        Slots.arrow (X := ⟨fun i => projectives.obj (X.obj i)⟩)
          (Y := ⟨fun i => projectives.obj (Y.obj i)⟩)
          ⟨projectives.obj a.summand, fun i =>
            (projectives.mapBiprod a.summand (X.obj i)).symm ≪≫
              projectives.mapIso (a.leg i)⟩ ≫ eqToHom (onObjects Y).symm
  onZeroComponent : BasedMap (zeroPoint R) (zeroPoint S)
  componentComparison :
    TopCat.ofHom onZeroComponent.map ≫ componentInclusion S =
      componentInclusion R ≫ classifyingSpace.map fractions.toCatHom

/-- The actual comparison induces an integral homology isomorphism, and its
stage representatives and equalities are detected in the block system. -/
def Comparison.Homology (d : Comparison R) : Prop :=
  ∀ q : ℕ,
    IsIso ((integralH q).map (TopCat.ofHom d.map.map)) ∧
    let J := fun n => (integralH q).map
      (classifyingSpace.map (stage R n).toCatHom ≫ TopCat.ofHom d.intoComponent.map)
    (∀ y : (integralH q).obj (TopCat.of (ZeroComponent R)),
      ∃ (n : ℕ) (x : (integralH q).obj (BG (FiniteGL R n))), J n x = y) ∧
    ∀ (n m : ℕ) (x : (integralH q).obj (BG (FiniteGL R n)))
      (y : (integralH q).obj (BG (FiniteGL R m))),
      J n x = J m y ↔
      ∃ (k : ℕ) (hn : n ≤ k) (hm : m ≤ k),
        (integralH q).map (classifyingSpace.map (groupFunctor (blockGL hn)).toCatHom) x =
        (integralH q).map (classifyingSpace.map (groupFunctor (blockGL hm)).toCatHom) y

/-- Naturality under unital ring maps uses entrywise matrix base change on the
domain and tensoring both projective slots on the codomain. -/
def Comparison.Natural {S : Type u} [Ring S] [HasFiniteBiproducts (Projectives S)]
    (d : Comparison R) (e : Comparison S) (f : R →+* S) : Prop :=
  ∃ a : ScalarExtension R f,
    Nonempty
      ((a.onZeroComponent.map.comp d.map.map).HomotopyRel
        (e.map.map.comp (classifyingSpace.map (groupFunctor (Specs.StableLinear.map f)).toCatHom).hom)
        {stablePoint R})

/-- Choices of finite biproducts are permitted in the fixed small model.
The resulting based maps are compatible with scalar extension between any such choices. -/
def freeComparison : Prop :=
  ∃ d : ∀ (R : Type u) [Ring R] [HasFiniteBiproducts (Projectives R)], Comparison R,
    (∀ (R : Type u) [Ring R] [HasFiniteBiproducts (Projectives R)], (d R).Homology) ∧
    ∀ {R S : Type u} [Ring R] [Ring S] [HasFiniteBiproducts (Projectives R)]
      [HasFiniteBiproducts (Projectives S)] (f : R →+* S),
      (d R).Natural R (d S) f

/-- Every projective class has a complement and equality with a free class in
the completion can be witnessed by adding a finite free module. -/
def freeStability : Prop :=
  ∀ (R : Type u) [Ring R] [HasFiniteBiproducts (Projectives R)],
    (∀ P : Projectives R, ∃ (Q : Projectives R) (n : ℕ),
      Nonempty (P ⊞ Q ≅ freeObject R n)) ∧
    ∀ (P : Projectives R) (n : ℕ),
      MonoidCompletion.of (isoClass P) = MonoidCompletion.of (isoClass (freeObject R n)) ↔
        ∃ k : ℕ, Nonempty (P ⊞ freeObject R k ≅ freeObject R n ⊞ freeObject R k)

end KTheoryFoundations.FreeStabilizationSpec
