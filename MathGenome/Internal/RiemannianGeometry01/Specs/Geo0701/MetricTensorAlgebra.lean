import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.LinearAlgebra.Trace

/-! Pointwise tensor algebra in the index convention of GEO-07-01, C02.13. -/

namespace Geo0701.MetricTensorAlgebra.Specs

open LinearMap (BilinForm)

universe u

variable {V : Type u} [AddCommGroup V] [Module ℝ V]

/-- A covariant four-tensor, evaluated in the order (i,j,k,l). -/
abbrev CovariantFour (V : Type u) [AddCommGroup V] [Module ℝ V] :=
  MultilinearMap ℝ (fun _ : Fin 4 => V) ℝ

/-- First-pair and last-pair skewness, pair exchange, and first Bianchi. -/
def IsAlgebraicCurvature (L : CovariantFour V) : Prop :=
  (∀ x y z t, L ![y, x, z, t] = -L ![x, y, z, t]) ∧
  (∀ x y z t, L ![x, y, t, z] = -L ![x, y, z, t]) ∧
  (∀ x y z t, L ![z, t, x, y] = L ![x, y, z, t]) ∧
  (∀ x y z t, L ![x, y, z, t] + L ![y, z, x, t] + L ![z, x, y, t] = 0)

/-- Regard a two-slot scalar multilinear map as a bilinear form. -/
def toBilin : MultilinearMap ℝ (fun _ : Fin 2 => V) ℝ →ₗ[ℝ] BilinForm ℝ V where
  toFun F :=
    { toFun := fun x =>
        { toFun := fun y => F (Fin.cons x (Fin.cons y Fin.elim0))
          map_add' := fun y z => by simpa using (F.curryLeft x).cons_add (Fin.elim0) y z
          map_smul' := fun a y => by simpa using (F.curryLeft x).cons_smul (Fin.elim0) a y }
      map_add' := fun x y => LinearMap.ext fun z =>
        F.cons_add (Fin.cons z Fin.elim0) x y
      map_smul' := fun a x => LinearMap.ext fun y =>
        F.cons_smul (Fin.cons y Fin.elim0) a x }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Slot placements list the two free slots first and the two traced slots second.
Each of the two pairs is ordered. -/
abbrev SlotPlacement := Fin 2 ⊕ Fin 2 ≃ Fin 4

/-- Fix the free variables and keep the two traced variables as a bilinear form. -/
def contractionSlices (p : SlotPlacement) (L : CovariantFour V) :
    MultilinearMap ℝ (fun _ : Fin 2 => V) (BilinForm ℝ V) :=
  toBilin.compMultilinearMap (L.domDomCongr p.symm).currySum

private def fromBilin (S : BilinForm ℝ V) : MultilinearMap ℝ (fun _ : Fin 2 => V) ℝ :=
  let c : ℝ ≃ₗ[ℝ] MultilinearMap ℝ (fun _ : Fin 0 => V) ℝ :=
    MultilinearMap.constLinearEquivOfIsEmpty ℝ ℝ (fun _ : Fin 0 => V) ℝ
  let F : V →ₗ[ℝ] MultilinearMap ℝ (fun _ : Fin 1 => V) ℝ :=
    { toFun := fun x => (c.toLinearMap.comp (S x)).uncurryLeft
      map_add' := fun x y => MultilinearMap.ext fun v => by simp
      map_smul' := fun a x => MultilinearMap.ext fun v => by simp [c] }
  F.uncurryLeft

private def pairProduct (S T : BilinForm ℝ V) : CovariantFour V :=
  ((fromBilin S).smulRight (fromBilin T)).uncurrySum.domDomCongr finSumFinEquiv

/-- The Kulkarni–Nomizu product, used on symmetric forms in C02.13. -/
def kulkarniNomizu (S T : BilinForm ℝ V) : CovariantFour V :=
  let p := Equiv.swap (1 : Fin 4) 2
  let q := p.trans (Equiv.swap 2 3)
  (pairProduct S T).domDomCongr p + (pairProduct T S).domDomCongr p -
    (pairProduct S T).domDomCongr q - (pairProduct T S).domDomCongr q

/-- Sectional Gaussian curvature in dimension two, evaluated on an ordered basis. -/
noncomputable def gaussianCurvature (g : BilinForm ℝ V) (L : CovariantFour V)
    (b : Module.Basis (Fin 2) ℝ V) : ℝ :=
  L ![b 0, b 1, b 0, b 1] / (g (b 0) (b 0) * g (b 1) (b 1) - g (b 0) (b 1) ^ 2)

variable [FiniteDimensional ℝ V]

/-- Raise a covector using a nondegenerate metric. -/
noncomputable def sharp (g : BilinForm ℝ V) (hg : g.Nondegenerate) :
    Module.Dual ℝ V ≃ₗ[ℝ] V :=
  (g.toDual hg).symm

/-- Trace a bilinear form by raising one index and taking the endomorphism trace. -/
noncomputable def metricTrace (g : BilinForm ℝ V) (hg : g.Nondegenerate) :
    BilinForm ℝ V →ₗ[ℝ] ℝ where
  toFun S := LinearMap.trace ℝ V ((sharp g hg).toLinearMap.comp S)
  map_add' S T := by rw [LinearMap.comp_add, map_add]
  map_smul' a S := by rw [LinearMap.comp_smul, map_smul]; rfl

/-- Contraction using the inverse metric in the pair indicated by `p`. -/
noncomputable def contract (g : BilinForm ℝ V) (hg : g.Nondegenerate)
    (p : SlotPlacement) (L : CovariantFour V) : BilinForm ℝ V :=
  toBilin ((metricTrace g hg).compMultilinearMap (contractionSlices p L))

/-- The free slots are (j,l) and the traced slots are (i,k). -/
def ricciSlots : SlotPlacement :=
  finSumFinEquiv.trans <| (Equiv.swap 0 1).trans <|
    (Equiv.swap 0 3).trans (Equiv.swap 0 2)

/-- Ricci in the order `L i j k l = g (R i j l) k`. -/
noncomputable def ricci (g : BilinForm ℝ V) (hg : g.Nondegenerate)
    (L : CovariantFour V) : BilinForm ℝ V :=
  contract g hg ricciSlots L

/-- Scalar curvature is the metric trace of Ricci. -/
noncomputable def scalarCurvature (g : BilinForm ℝ V) (hg : g.Nondegenerate)
    (L : CovariantFour V) : ℝ :=
  metricTrace g hg (ricci g hg L)

/-- Total trace-freeness tests every placement of a pair of traced slots. -/
def IsTotallyTraceFree (g : BilinForm ℝ V) (hg : g.Nondegenerate)
    (L : CovariantFour V) : Prop :=
  ∀ p : SlotPlacement, contract g hg p L = 0

/-- The Schouten tensor in dimension at least three. -/
noncomputable def schouten (g : BilinForm ℝ V) (hg : g.Nondegenerate)
    (_hn : 3 ≤ Module.finrank ℝ V) (L : CovariantFour V) : BilinForm ℝ V :=
  let n : ℝ := Module.finrank ℝ V
  (n - 2)⁻¹ • (ricci g hg L - (scalarCurvature g hg L / (2 * (n - 1))) • g)

/-- The covariant Weyl tensor in dimension at least three. -/
noncomputable def weyl (g : BilinForm ℝ V) (hg : g.Nondegenerate)
    (hn : 3 ≤ Module.finrank ℝ V) (L : CovariantFour V) : CovariantFour V :=
  L - kulkarniNomizu (schouten g hg hn L) g

section

omit [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- Component formula for the Kulkarni–Nomizu product. -/
def kulkarniNomizu_applyType : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] (S T : BilinForm ℝ V) (x y z t : V),
    kulkarniNomizu S T ![x, y, z, t] =
      S x z * T y t + T x z * S y t - S x t * T y z - T x t * S y z

/-- Component formula for the arbitrary two-slot slice. -/
def contractionSlices_applyType : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] (p : SlotPlacement) (L : CovariantFour V) (u v : Fin 2 → V),
    contractionSlices p L u (v 0) (v 1) = L ((Sum.elim u v) ∘ p.symm)

/-- Contraction evaluates to the metric trace of the corresponding slice. -/
def contract_applyType : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (g : BilinForm ℝ V) (hg : g.Nondegenerate)
    (p : SlotPlacement) (L : CovariantFour V) (y t : V),
    contract g hg p L y t = metricTrace g hg (contractionSlices p L ![y, t])

/-- In the Ricci slice the traced entries are in the first and third slots. -/
def ricciSlice_applyType : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] (L : CovariantFour V) (x y z t : V),
    contractionSlices ricciSlots L ![y, t] x z = L ![x, y, z, t]

end

abbrev CovariantFourType := type_of% (@CovariantFour)
abbrev IsAlgebraicCurvatureType := type_of% (@IsAlgebraicCurvature)
abbrev toBilinType := type_of% (@toBilin)
abbrev SlotPlacementType := type_of% (@SlotPlacement)
abbrev contractionSlicesType := type_of% (@contractionSlices)
abbrev kulkarniNomizuType := type_of% (@kulkarniNomizu)
abbrev gaussianCurvatureType := type_of% (@gaussianCurvature)
abbrev sharpType := type_of% (@sharp)
abbrev metricTraceType := type_of% (@metricTrace)
abbrev contractType := type_of% (@contract)
abbrev ricciSlotsType := type_of% (@ricciSlots)
abbrev ricciType := type_of% (@ricci)
abbrev scalarCurvatureType := type_of% (@scalarCurvature)
abbrev IsTotallyTraceFreeType := type_of% (@IsTotallyTraceFree)
abbrev schoutenType := type_of% (@schouten)
abbrev weylType := type_of% (@weyl)

end Geo0701.MetricTensorAlgebra.Specs
