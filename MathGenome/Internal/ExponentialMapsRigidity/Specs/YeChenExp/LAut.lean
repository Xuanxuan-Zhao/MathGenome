import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Base
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch01.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.UniformSpace.CompactConvergence

noncomputable section

open Set Filter
open Classical
open scoped Topology

namespace Specs.YeChenExp.LAut

/-- A total representative of a homeomorphism between plane subsets. -/
def planeMap {A B : Set ℂ} (e : A ≃ₜ B) (z : ℂ) : ℂ :=
  if h : z ∈ A then (e ⟨z, h⟩ : ℂ) else 0

/-- On open sets, differentiability within the set is ordinary complex differentiability. -/
def HolomorphicEquiv {A B : Set ℂ} (e : A ≃ₜ B) : Prop :=
  DifferentiableOn ℂ (planeMap e) A ∧ DifferentiableOn ℂ (planeMap e.symm) B

private theorem differentiableOn_planeMap_trans {A B C : Set ℂ} {e : A ≃ₜ B} {f : B ≃ₜ C}
    (he : DifferentiableOn ℂ (planeMap e) A) (hf : DifferentiableOn ℂ (planeMap f) B) :
    DifferentiableOn ℂ (planeMap (e.trans f)) A := by
  refine (hf.comp he ?_).congr ?_
  · intro z hz
    simpa [planeMap, hz] using (e ⟨z, hz⟩).property
  · intro z hz
    simp [planeMap, hz, (e ⟨z, hz⟩).property]

/-- The subgroup of homeomorphisms holomorphic in both directions. -/
def autSubgroup (A : Set ℂ) : Subgroup (A ≃ₜ A) where
  carrier := {e | HolomorphicEquiv e}
  one_mem' := by
    change DifferentiableOn ℂ (planeMap (1 : A ≃ₜ A)) A ∧
      DifferentiableOn ℂ (planeMap (1 : A ≃ₜ A)) A
    have h : DifferentiableOn ℂ (planeMap (1 : A ≃ₜ A)) A :=
      differentiableOn_id.congr (fun z hz => by simp [planeMap, hz])
    exact ⟨h, h⟩
  mul_mem' := by
    intro e f he hf
    change HolomorphicEquiv e at he
    change HolomorphicEquiv f at hf
    exact ⟨differentiableOn_planeMap_trans hf.1 he.1,
      differentiableOn_planeMap_trans he.2 hf.2⟩
  inv_mem' := fun h => ⟨h.2, h.1⟩

abbrev Aut_type := Set ℂ → Type
def Aut : Aut_type := fun A => ↥(autSubgroup A)

instance (A : Set ℂ) : Group (Aut A) := inferInstanceAs (Group ↥(autSubgroup A))

abbrev toContinuousMap_type := {A : Set ℂ} → Aut A → C(A, A)
def toContinuousMap : toContinuousMap_type := fun e => ⟨e.val, e.val.continuous⟩

abbrev autTopology_type := (A : Set ℂ) → TopologicalSpace (Aut A)
@[instance_reducible] def autTopology : autTopology_type :=
  fun _ => TopologicalSpace.induced toContinuousMap inferInstance

instance (A : Set ℂ) : TopologicalSpace (Aut A) := autTopology A

abbrev DiskAut_type := Type
def DiskAut : DiskAut_type := Aut Specs.YeChenExp.Base.unitDisk

abbrev toPlaneMap_type := {A : Set ℂ} → Aut A → ℂ → ℂ
def toPlaneMap : toPlaneMap_type := fun e => planeMap e.val

def one_apply_type : Prop :=
  ∀ {A : Set ℂ} {z : ℂ}, z ∈ A → toPlaneMap (1 : Aut A) z = z

def mul_apply_type : Prop :=
  ∀ {A : Set ℂ} (e f : Aut A) {z : ℂ}, z ∈ A →
    toPlaneMap (e * f) z = toPlaneMap e (toPlaneMap f z)

def ext_iff_type : Prop :=
  ∀ {A : Set ℂ} (e f : Aut A), e = f ↔ EqOn (toPlaneMap e) (toPlaneMap f) A

def biholomorphicPair_type : Prop :=
  ∀ {A : Set ℂ}, IsOpen A → ∀ e : Aut A,
    D12Complex.BiholomorphicPair A A (toPlaneMap e) (toPlaneMap e⁻¹)

def exists_eqOn_of_biholomorphicPair_type : Prop :=
  ∀ {A : Set ℂ} {f g : ℂ → ℂ}, D12Complex.BiholomorphicPair A A f g →
    ∃ e : Aut A, EqOn (toPlaneMap e) f A ∧ EqOn (toPlaneMap e⁻¹) g A

def tendsto_iff_locallyUniformly_type : Prop :=
  ∀ {A : Set ℂ}, IsOpen A → ∀ {ι : Type*} {l : Filter ι} {F : ι → Aut A} {e : Aut A},
    Tendsto F l (𝓝 e) ↔ TendstoLocallyUniformlyOn (fun i => toPlaneMap (F i)) (toPlaneMap e) l A

def discrete_iff_isolated_one_type : Prop :=
  ∀ {A : Set ℂ} (H : Subgroup (Aut A)), DiscreteTopology H ↔ IsOpen ({1} : Set H)

end Specs.YeChenExp.LAut
