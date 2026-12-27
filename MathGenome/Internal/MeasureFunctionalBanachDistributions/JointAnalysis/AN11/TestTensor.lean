import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.TestTensor
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.VectorOperators
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D03_03
import Mathlib.LinearAlgebra.TensorProduct.Basis

noncomputable section
open scoped TensorProduct
open TopologicalSpace P102.U4 ExpandedFA.P1
open JointAnalysis.AN07 hiding Space TestSpace
open Specs.JointAnalysis.AN11.Schwartz
namespace JointAnalysis.AN11.TestTensor
open TestTensorSpec VectorOperatorsSpec
universe u
section
variable {A B : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B]

/-- A pointwise product detects every tensor. First take slices at points
of the second space, then take arbitrary coordinates in the first space. -/
theorem product_injective {C X Y : Type} [AddCommGroup C] [Module ℂ C]
    (T : A →ₗ[ℂ] B →ₗ[ℂ] C)
    (e : X → A →ₗ[ℂ] ℂ) (f : Y → B →ₗ[ℂ] ℂ) (g : X → Y → C →ₗ[ℂ] ℂ)
    (he : ∀ a, (∀ x, e x a = 0) → a = 0)
    (hf : ∀ b, (∀ y, f y b = 0) → b = 0)
    (h : ∀ a b x y, g x y (T a b) = e x a * f y b) :
    Function.Injective (TensorProduct.lift T) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  let R (y : Y) := TensorProduct.lift (((LinearMap.lsmul ℂ A).comp (f y)).flip)
  have hr (y : Y) : R y w = 0 := by
    apply he
    intro x
    have H (v : A ⊗[ℂ] B) : e x (R y v) = g x y (TensorProduct.lift T v) := by
      induction v with
      | tmul a b => simp [R, h, mul_comm]
      | add v z hv hz => rw [map_add, map_add, hv, hz, map_add, map_add]
    rw [H, hw, map_zero]
  let p := Module.Free.chooseBasis ℂ A
  let q := Module.Free.chooseBasis ℂ B
  apply (p.tensorProduct q).repr.injective
  ext ⟨i,j⟩
  let L := TensorProduct.lift ((LinearMap.lsmul ℂ B).comp (p.coord i))
  have hl : L w = 0 := by
    apply hf
    intro y
    have H (v : A ⊗[ℂ] B) : f y (L v) = p.coord i (R y v) := by
      induction v with
      | tmul a b => simp [L, R, mul_comm]
      | add v z hv hz => rw [map_add, map_add, hv, hz, map_add, map_add]
    rw [H, hr, map_zero]
  have H (v : A ⊗[ℂ] B) : (p.tensorProduct q).repr v (i,j) = q.coord j (L v) := by
    induction v with
    | tmul a b => simp [L, Module.Basis.coord_apply, mul_comm]
    | add v z hv hz => rw [map_add, Finsupp.add_apply, hv, hz, map_add, map_add]
  rw [H, hl, map_zero, map_zero, Finsupp.zero_apply]

variable [TopologicalSpace A] [TopologicalSpace B]
    [IsTopologicalAddGroup A] [IsTopologicalAddGroup B]

theorem separate_mk :
    let := iotaTopology A B
    Separate (TensorProduct.mk ℂ A B) := by
  let := iotaTopology A B
  have h : WithSeminorms (family A B) := ⟨rfl⟩
  constructor
  · intro y
    exact h.continuous_of_continuous_comp ((TensorProduct.mk ℂ A B).flip y)
      (fun i => i.property.1 y)
  · intro x
    exact h.continuous_of_continuous_comp (TensorProduct.mk ℂ A B x)
      (fun i => i.property.2 x)

theorem separate_lift {G : Type u} [AddCommGroup G] [Module ℂ G] [Module ℝ G]
    [IsScalarTower ℝ ℂ G] [TopologicalSpace G] [T2Space G]
    (hG : LCS ℂ G) (b : A →ₗ[ℂ] B →ₗ[ℂ] G) :
    let := iotaTopology A B
    Separate b ↔ Continuous (TensorProduct.lift b) := by
  let := iotaTopology A B
  have h : WithSeminorms (family A B) := ⟨rfl⟩
  let := h.isTopologicalAddGroup
  constructor
  · intro hb
    apply (C02_01.converse ℂ G hG).1.continuous_of_continuous_comp
    intro q
    apply h.continuous_seminorm (⟨q.val.comp (TensorProduct.lift b), ?_⟩)
    constructor
    · intro y
      exact (q.property.comp (hb.1 y)).congr fun x =>
        congrArg q.val (TensorProduct.lift.tmul (f' := b) x y).symm
    · intro x
      exact (q.property.comp (hb.2 x)).congr fun y =>
        congrArg q.val (TensorProduct.lift.tmul (f' := b) x y).symm
  · intro hb
    have hs := separate_mk (A := A) (B := B)
    exact ⟨fun y => (hb.comp (hs.1 y)).congr fun x => TensorProduct.lift.tmul x y,
      fun x => (hb.comp (hs.2 x)).congr fun y => TensorProduct.lift.tmul x y⟩

variable [Module ℝ A] [IsScalarTower ℝ ℂ A]

theorem iotaLaw : tensorLaw.{u} false (iotaTopology A B) := by
  let t := iotaTopology A B
  have h : WithSeminorms (family A B) := ⟨rfl⟩
  refine ⟨⟨⟨h.isTopologicalAddGroup, h.continuousSMul⟩, h.toLocallyConvexSpace⟩,
    separate_mk, ?_, ?_⟩
  · intro s hs
    let := s
    let := hs.1
    have hc := (separate_lift hs.2.1 (TensorProduct.mk ℂ A B)).mp hs.2.2
    rw [TensorProduct.lift_mk] at hc
    exact continuous_id_iff_le.mp hc
  · intro G _ _ _ _ _ _ hG b
    exact separate_lift hG b

variable [Module ℝ B] [IsScalarTower ℝ ℂ B] [T2Space A] [T2Space B]

theorem piLaw (ha : LCS ℂ A) (hb : LCS ℂ B) :
    tensorLaw.{u} true (piTopology A B) := by
  let t := piTopology A B
  have h : WithSeminorms (E := A ⊗[ℂ] B) (TensorTopology.family true ℂ A B) :=
    TensorTopology.withFamily true ℂ A B
  refine ⟨⟨⟨h.isTopologicalAddGroup, h.continuousSMul⟩, h.toLocallyConvexSpace⟩,
    D03_03.continuous_tmul (𝕜 := ℂ) (E := A) (F := B), ?_, ?_⟩
  · intro s hs
    let := s
    let := hs.1
    have hc := (D03_03.universal ha hb hs.2.1 (TensorProduct.mk ℂ A B)).mp hs.2.2
    rw [TensorProduct.lift_mk] at hc
    exact continuous_id_iff_le.mp hc
  · intro G _ _ _ _ _ _ hG b
    exact D03_03.universal ha hb hG b
end

private def evalD {a : ℕ} {X : Opens (Space a)} (x : Space a) :
    TestSpace ℂ X →ₗ[ℂ] ℂ where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def evalS {a : ℕ} (x : Space a) : SpaceValue a →ₗ[ℂ] ℂ where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem compact : TestTensorSpec.compact := by
  intro a b X Y
  let t := iotaTopology (TestSpace ℂ X) (TestSpace ℂ Y)
  obtain ⟨T,hT,hs,_⟩ := VectorOperators.compactTensor.{0} X Y
  have hc := (separate_lift (G := TestSpace ℂ (productOpen X Y))
    ⟨⟨inferInstance,inferInstance⟩,inferInstance⟩ T).mp hs
  have hi := product_injective T evalD evalD
    (fun x y => evalD ((splitCoords a b).symm (x,y)))
    (fun _ h => TestFunction.ext h) (fun _ h => TestFunction.ext h)
    (fun u v x y => by
      change T u v _ = u x * v y
      rw [hT, ContinuousLinearEquiv.apply_symm_apply])
  exact ⟨iotaLaw, T2Space.of_injective_continuous hi hc, T,hT,hs,hc,hi⟩

theorem schwartz : TestTensorSpec.schwartz := by
  intro a b
  let t := piTopology (SpaceValue a) (SpaceValue b)
  obtain ⟨T,hT,hs,_⟩ := VectorOperators.schwartzTensor.{0} a b
  have hl (n : ℕ) : LCS ℂ (SpaceValue n) := ⟨⟨inferInstance,inferInstance⟩,inferInstance⟩
  have hc := (D03_03.universal (hl a) (hl b) (hl (a+b)) T).mp hs
  have hi := product_injective T evalS evalS
    (fun x y => evalS ((splitCoords a b).symm (x,y)))
    (fun _ h => SchwartzMap.ext h) (fun _ h => SchwartzMap.ext h)
    (fun u v x y => by
      change T u v _ = u x * v y
      rw [hT, ContinuousLinearEquiv.apply_symm_apply])
  exact ⟨piLaw (hl a) (hl b), T2Space.of_injective_continuous hi hc, T,hT,hs,hc,hi⟩

end JointAnalysis.AN11.TestTensor
