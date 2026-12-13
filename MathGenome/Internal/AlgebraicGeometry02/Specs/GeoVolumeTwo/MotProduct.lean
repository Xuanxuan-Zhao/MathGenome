import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotChowDescent
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Moving

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SchemeFoundations.ChowCycleSpecs
open SchemeFoundations.Specs.ProperPushforwardOnChow (LiftsProperPush)
open Specs.SchemeFoundations.FlatPullbackOnChow (PreservesRelations quotientPull)
open Specs.SchemeFoundations.ProperIntersectionTorCycle
open Specs.SchemeFoundations.ChowFirstChernAction (cycleClass)
open scoped TensorProduct AlgebraicGeometry

universe u
noncomputable section
namespace GeoVolumeTwo.MotProduct
open MotChowDescent

variable {k K : Type u} [Field k] [Field K] {X Y : Scheme.{u}}

structure Variety (k : Type u) [Field k] where
  space : Scheme.{u}
  p : space ⟶ Spec (.of k)
  smooth : Smooth p
  projective : ClassicallyProjective p
  qc : QuasiCompact p
  noeth : IsNoetherian space
  dim : ℕ
  pure : PureDimensional space dim

attribute [instance] Variety.smooth Variety.qc Variety.noeth

abbrev Multiplication (X : Scheme.{u}) [IsNoetherian X] (n : ℕ) :=
  ∀ i j : ℤ, ChowQ X i →ₗ[ℚ] ChowQ X j →ₗ[ℚ] ChowQ X (i+j-n)

variable [IsNoetherian X] [IsNoetherian Y] {n : ℕ}

def ProperFormula (m : Multiplication X n) : Prop :=
  ∀ (i j : ℤ) (a : Cycles X i) (b : Cycles X j), CyclesMeetProperly n a b →
    m i j (1 ⊗ₜ[ℤ] cycleClass i a) (1 ⊗ₜ[ℤ] cycleClass j b) =
      1 ⊗ₜ[ℤ] cycleClass _ (cycleProduct n a b)

structure Laws (m : Multiplication X n) : Prop where
  proper : ProperFormula m
  comm : ∀ i j a b, HEq (m i j a b) (m j i b a)
  assoc : ∀ i j l a b c, HEq (m _ l (m i j a b) c) (m i _ a (m j l b c))
  unit : ∀ i a, HEq (m n i (1 ⊗ₜ[ℤ] cycleClass _ (closedCycle n (𝟙 X))) a) a

def Compatible (f : Y ⟶ X) (m : Multiplication X n) (t : Multiplication Y n) : Prop :=
  ∀ i j (A : Pull f i) (B : Pull f j) (C : Pull f (i+j-n)) a b,
    C.map (m i j a b) = t i j (A.map a) (B.map b)

def CycleComparison (f : Y ⟶ X) (n : ℕ) : Prop :=
  ∀ i j (a : Cycles X i) (b : Cycles X j), CyclesMeetProperly n a b →
    CyclesMeetProperly n (extendCycles f i a) (extendCycles f j b) ∧
    extendCycles f _ (cycleProduct n a b) =
      cycleProduct n (extendCycles f i a) (extendCycles f j b)

abbrev Family := ∀ {k : Type u} [Field k] (V : Variety k), Multiplication V.space V.dim

def Projection (M : Family.{u}) (V W : Variety k) (f : V.space ⟶ W.space)
    [Flat f] [IsProper f] (e : ℕ) (h : PureRelativeDimension f e) : Prop :=
  ∀ i j (a : ChowQ W.space i) (b : ChowQ W.space j) (c : ChowQ V.space j)
    (H : ∀ r, PreservesRelations f r e h)
    (P : ∀ r, Chow V.space r →+ Chow W.space r), (∀ r, LiftsProperPush f r (P r)) →
    let F := fun r => rationalMap (quotientPull f r e h (H r))
    HEq (F _ (M W i j a b)) (M V _ _ (F i a) (F j b)) ∧
    HEq (rationalMap (P _) (M V _ j (F i a) c)) (M W i j a (rationalMap (P j) c)) ∧
    ∀ (s : W.space ⟶ V.space) [IsClosedImmersion s], s ≫ f = 𝟙 _ →
      ∀ (S : ∀ r, Chow W.space r →+ Chow V.space r), (∀ r, LiftsProperPush s r (S r)) →
        HEq (M V _ j (F i a) (rationalMap (S j) b)) (rationalMap (S _) (M W i j a b))

def Extension (M : Family.{u}) (V : Variety k) (K : Type u) [Field K]
    [Algebra k K] [IsAlgClosure k K] : Prop :=
  let q := pullback.snd V.p (specMap k K)
  ∃ (hp : ClassicallyProjective q) (hd : PureDimensional (stage V.p K) V.dim),
    let W : Variety K := ⟨_, q, inferInstance, hp, inferInstance, inferInstance, V.dim, hd⟩
    CycleComparison (proj V.p K) V.dim ∧ Compatible (proj V.p K) (M V) (M W) ∧
      ∀ σ : K ≃ₐ[k] K, CycleComparison (change V.p σ.toAlgHom) V.dim ∧
        Compatible (change V.p σ.toAlgHom) (M W) (M W)

end GeoVolumeTwo.MotProduct

namespace Specs.GeoVolumeTwo.MotProduct
open _root_.GeoVolumeTwo.MotProduct

def productType : Prop :=
  (∃ M : Family.{u}, ∀ {k : Type u} [Field k] (V : Variety k),
    Laws (M V) ∧
    (∀ (K : Type u) [Field K] [Algebra k K] [IsAlgClosure k K], Extension M V K) ∧
    ∀ (W : Variety k) (f : V.space ⟶ W.space) [Flat f] [IsProper f],
      f ≫ W.p = V.p → ∀ (e : ℕ) (h : PureRelativeDimension f e),
        V.dim = W.dim + e → Projection M V W f e h) ∧
  Specs.GeoVolumeTwo.Cycles.rationalBaseChangeType.{u}

end Specs.GeoVolumeTwo.MotProduct
