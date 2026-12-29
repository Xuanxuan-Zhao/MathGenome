import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.FilteredResolution

noncomputable section
universe u
namespace JointExpansions.AN19.Divisor
open CategoryTheory TopologicalSpace FourVolumes.AN05 Filtered AnalyticSpec OperatorSpec JetSpec SymbolSpec
set_option maxHeartbeats 1000000

def contractible {D : Type u} [Ring D] {B : Order D} (C : Chain B) : Prop :=
  ∃ (s : D →ₗ[D] (C.pos 0).M) (t : ∀ n, (C.pos n).M →ₗ[D] (C.pos (n+1)).M),
    (∀ a, C.first.f (s a) = a) ∧
    (∀ a, (C.higher 0).f (t 0 a) + s (C.first.f a) = a) ∧
    ∀ n a, (C.higher (n+1)).f (t (n+1) a) + t n ((C.higher n).f a) = a

variable {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
  {n : ℕ} (e : coordinateChart A (n+1)) (U : Opens X)

def generators (Z : filtration O U 0) (P : Fin n → filtration O U 1) (x : U) :
    Ops (St O x.val) :=
  let g := (operatorPresheaf O).germ U x.val x.property
  (0,g Z.val) :: (List.finRange n).map (fun j => (1,g (P j).val))

def expected : Prop :=
  ∀ {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
    {n : ℕ} (e : coordinateChart A (n+1)) (U : Opens X), U ≤ chartDomain e →
    ∃ (z : Scalars O.ring U) (Z : filtration O U 0) (P : Fin n → filtration O U 1),
      (∀ x : U, O.eval U z x = e.val x.val 0) ∧
      (∀ x : U, Z.val.val x = AddMonoid.End.mulLeft
        (TopCat.Presheaf.germ O.ring.obj U x.val x.property z)) ∧
      (∀ x ζ, symbol O e 0 Z.val x ζ = e.val x.val 0) ∧
      (∀ j, (∃ a : Coefficients O (n+1) 1 U, Normal O e (P j).val.val a ∧
        ∀ α, a α = if α.val = Pi.single j.succ 1 then 1 else 0) ∧
        ∀ x ζ, symbol O e 1 (P j).val x ζ = ζ j.succ) ∧
      (∀ j, Commute Z.val (P j).val) ∧ (∀ i j, Commute (P i).val (P j).val) ∧
      ∀ x : U, ∃ B : Order (St O x.val),
        (∀ k a, a ∈ B.F k ↔ localOrder O x.val k a) ∧
        let s := generators O U Z P x
        Koszul.regular (syms B s) ∧ resolution B s ∧
        (e.val x.val 0 ≠ 0 → IsUnit ((operatorPresheaf O).germ U x.val x.property Z.val) ∧
          contractible (chain B s))

end JointExpansions.AN19.Divisor
