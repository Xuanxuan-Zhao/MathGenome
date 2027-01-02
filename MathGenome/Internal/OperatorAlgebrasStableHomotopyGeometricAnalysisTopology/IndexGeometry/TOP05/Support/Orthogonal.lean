import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Orthogonal

noncomputable section
open JointGeometry.Spectra.Specs CategoryTheory
open scoped OnePoint unitInterval
namespace IndexGeometry.TOP05.Orthogonal
universe u

/- Preserve definitional equality with the shared models used by later Specs. -/
abbrev V := @OrthogonalSpec.V
abbrev Total := @OrthogonalSpec.Total
abbrev J := @OrthogonalSpec.J
abbrev unit := @OrthogonalSpec.unit
abbrev compose := @OrthogonalSpec.compose
abbrev split := @OrthogonalSpec.split
abbrev block := @OrthogonalSpec.block
abbrev directSum := @OrthogonalSpec.directSum
abbrev inclusion := @OrthogonalSpec.inclusion
abbrev standard := @OrthogonalSpec.standard
abbrev circle := @OrthogonalSpec.circle
abbrev Diagram := @OrthogonalSpec.Diagram
abbrev IsSpectrum := @OrthogonalSpec.IsSpectrum
abbrev OrthogonalSpectrum := @OrthogonalSpec.OrthogonalSpectrum
abbrev Map := @OrthogonalSpec.Map
abbrev restrict := @OrthogonalSpec.restrict
abbrev restriction := @OrthogonalSpec.restriction
abbrev homSpace := @OrthogonalSpec.homSpace
abbrev free := @OrthogonalSpec.free
abbrev Terms := @OrthogonalSpec.Terms
abbrev Balance := @OrthogonalSpec.Balance
abbrev coend := @OrthogonalSpec.coend
abbrev inject := @OrthogonalSpec.inject
abbrev coendMap := @OrthogonalSpec.coendMap
abbrev prolongation := @OrthogonalSpec.prolongation
abbrev prolongMap := @OrthogonalSpec.prolongMap
abbrev freeMap := @OrthogonalSpec.freeMap

end IndexGeometry.TOP05.Orthogonal

namespace IndexGeometry.TOP05.OrthogonalSpec

variable {a b c : ℕ}

@[simp] theorem compose_infty (f : J b c) : compose f (∞ : J a b) = ∞ := by
  cases f <;> rfl

@[simp] theorem infty_compose (f : J a b) : compose (∞ : J b c) f = ∞ := by
  cases f <;> rfl

@[simp] theorem compose_unit (f : J a b) : compose f (unit a) = f := by
  cases f using OnePoint.rec with
  | infty => rfl
  | coe p =>
    apply congrArg OnePoint.some
    apply closed_coords.injective
    apply Prod.ext
    · rfl
    · change p.vec + p.emb 0 = p.vec
      rw [map_zero, add_zero]

@[simp] theorem unit_compose (f : J a b) : compose (unit b) f = f := by
  cases f using OnePoint.rec with
  | infty => rfl
  | coe p =>
    apply congrArg OnePoint.some
    apply closed_coords.injective
    apply Prod.ext
    · rfl
    · exact zero_add p.vec

@[simp] theorem restrict_mk (X : OrthogonalSpectrum.{u}) (m : ℕ)
    (t : I) (x : X.val.level m) :
    (restrict X).obj.structureMap m (suspMk _ t x) = X.val.act (circle m t) x := rfl

theorem inject_step (E : Seq.{u}) (m : ℕ) (j : J (m+1) b) (t : I) (x : E.obj.stage m) :
    inject E b ⟨m, compose j (circle m t), x⟩ =
    inject E b ⟨m+1, j, E.obj.structureMap m (suspMk _ t x)⟩ :=
  congrArg (fun z : coend E b => (Quotient.mk _ z : weakHausdorffReflection (coend E b)))
    (Quot.sound (Balance.step m j t x))

@[simp] theorem prolongation_act (E : Seq.{u}) (f : J a b) (m : ℕ) (j : J m a)
    (x : E.obj.stage m) :
    (prolongation E).act f (inject E a ⟨m,j,x⟩) = inject E b ⟨m,compose f j,x⟩ := rfl

@[simp] theorem prolongMap_inject {E F : Seq.{u}} (f : E ⟶ F) (m : ℕ) (j : J m a)
    (x : E.obj.stage m) :
    prolongMap f a (inject E a ⟨m,j,x⟩) = inject F a ⟨m,j,f.hom.level m x⟩ := rfl

theorem inject_surjective (E : Seq.{u}) (n : ℕ) : Function.Surjective (inject E n) := by
  intro z
  refine Quotient.inductionOn z ?_
  intro q
  refine Quot.inductionOn q ?_
  exact fun p => ⟨p,rfl⟩

end IndexGeometry.TOP05.OrthogonalSpec
