import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Foundations.Models
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.Homeomorph.Lemmas

/-! The ordinary chart models and ambient regularity convention of GEO-06 C01.01. -/

namespace Specs.Geo06.ManifoldModels

open _root_.SmoothManifolds _root_.SmoothManifolds.ModelData
open Set

universe u v

def EuclideanType := ℕ → Type
def EuclideanValue : EuclideanType := fun n => Fin n → ℝ

def halfSpaceSetType := (n : ℕ) → Set (Euclidean n)
def halfSpaceSetValue : halfSpaceSetType
  | 0 => univ
  | n + 1 => {x | 0 ≤ x (Fin.last n)}

def HalfSpaceType := ℕ → Type
def HalfSpaceValue : HalfSpaceType := fun n => ↥(halfSpaceSet n)

def halfSpaceFaceType := (n : ℕ) → Set (Euclidean n)
def halfSpaceFaceValue : halfSpaceFaceType
  | 0 => ∅
  | n + 1 => {x | x (Fin.last n) = 0}

def modelSetType := (n : ℕ) → ModelKind → Set (Euclidean n)
def modelSetValue : modelSetType
  | n, .halfSpace => halfSpaceSet n
  | _, .euclidean => univ

def ModelSpaceType := ℕ → ModelKind → Type
def ModelSpaceValue : ModelSpaceType := fun n kind => ↥(modelSet n kind)

def ModelChartType := ℕ → ModelKind → (M : Type u) → [TopologicalSpace M] → Type u
def ModelChartValue : ModelChartType :=
  fun n kind M _ => OpenPartialHomeomorph M (ModelSpace n kind)

def TopologicalManifoldType := ℕ → ModelKind → (M : Type u) → [TopologicalSpace M] → Type u
def TopologicalManifoldValue : TopologicalManifoldType := @ModelData.TopologicalManifold

def HasLocalContDiffExtensionAtType :=
  {n : ℕ} → {D : Type u} → {F : Type v} → [NormedAddCommGroup F] → [NormedSpace ℝ F] →
    ℕ∞ → (D → Euclidean n) → (D → F) → D → Prop

def HasLocalContDiffExtensionAtValue : HasLocalContDiffExtensionAtType :=
  fun {n} {D} {F} _ _ r ι f x =>
    ∃ U : Set (Euclidean n), IsOpen U ∧ ι x ∈ U ∧
      ∃ g : Euclidean n → F, ContDiffOn ℝ r g U ∧
        ∀ y : D, ι y ∈ U → g (ι y) = f y

def ModelMapContDiffOnType :=
  {n : ℕ} → ℕ∞ → {kind : ModelKind} → {m : ℕ} → {targetKind : ModelKind} →
    (s : Set (ModelSpace n kind)) → (s → ModelSpace m targetKind) → Prop

def ModelMapContDiffOnValue : ModelMapContDiffOnType :=
  fun {_} r {_} {_} {_} s f =>
    ∀ x : s, HasLocalContDiffExtensionAt r (fun y : s => y.val.val) (fun y => (f y).val) x

def MixedModelChartType := ℕ → (M : Type u) → [TopologicalSpace M] → Type u
def MixedModelChartValue : MixedModelChartType :=
  fun n M _ => Σ kind : ModelKind, ModelChart n kind M

def nonempty_topologicalManifold_iffType :=
  ∀ (n : ℕ) (kind : ModelKind) (M : Type u) [TopologicalSpace M],
    Nonempty (TopologicalManifold n kind M) ↔
      T2Space M ∧ SecondCountableTopology M ∧
        ∃ atlas : Set (ModelChart n kind M), ∀ p : M, ∃ c ∈ atlas, p ∈ c.source

def emptyManifoldType :=
  (n : ℕ) → (kind : ModelKind) → TopologicalManifold n kind Empty
def emptyManifoldValue : emptyManifoldType :=
  fun _ _ => ⟨inferInstance, inferInstance, ∅, fun p => Empty.elim p⟩

def modelSpace_zeroType :=
  ∀ kind : ModelKind, Nonempty (ModelSpace 0 kind ≃ₜ PUnit.{1})

def euclideanModelHomeomorphType :=
  (n : ℕ) → ModelSpace n .euclidean ≃ₜ Euclidean n
def euclideanModelHomeomorphValue : euclideanModelHomeomorphType :=
  fun n => Homeomorph.Set.univ (Euclidean n)

/-- The two coordinate maps are ambiently smooth on the full source and open target. -/
def exists_euclideanHalfSpaceChartType :=
  ∀ n : ℕ, ∃ e : OpenPartialHomeomorph (ModelSpace n .euclidean) (ModelSpace n .halfSpace),
    e.source = univ ∧ e.target = Subtype.val ⁻¹' interior (halfSpaceSet n) ∧
    ∀ r : ℕ∞,
      ModelMapContDiffOn r e.source (fun x => e x.val) ∧
      ModelMapContDiffOn r e.target (fun y => e.symm y.val)

/-- In positive dimension the conversion uses exp and log on the last coordinate. -/
def exists_euclideanHalfSpaceChart_succType :=
  ∀ n : ℕ,
    ∃ e : OpenPartialHomeomorph (ModelSpace (n + 1) .euclidean) (ModelSpace (n + 1) .halfSpace),
      e.source = univ ∧ e.target = {y | 0 < y.val (Fin.last n)} ∧
      (∀ x, (e x).val = Function.update x.val (Fin.last n) (Real.exp (x.val (Fin.last n)))) ∧
      (∀ y ∈ e.target,
        (e.symm y).val = Function.update y.val (Fin.last n) (Real.log (y.val (Fin.last n)))) ∧
      ∀ r : ℕ∞,
        ModelMapContDiffOn r e.source (fun x => e x.val) ∧
        ModelMapContDiffOn r e.target (fun y => e.symm y.val)

/-- Postcomposition converts the whole Euclidean chart, with exact recovery on
its original domain. -/
def postcompose_euclideanChartType :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (c : ModelChart n .euclidean M)
    (e : OpenPartialHomeomorph (ModelSpace n .euclidean) (ModelSpace n .halfSpace)),
    e.source = univ →
      (c.trans e).source = c.source ∧ (c.trans e).target = e '' c.target ∧
      ∀ p ∈ c.source, e.symm ((c.trans e) p) = c p

/-- The chart kind in the source atlas can vary from one chart to another. -/
def nonempty_topologicalManifold_iff_mixedType :=
  ∀ (n : ℕ) (M : Type u) [TopologicalSpace M],
    Nonempty (TopologicalManifold n .halfSpace M) ↔
      T2Space M ∧ SecondCountableTopology M ∧
        ∃ atlas : Set (Σ kind : ModelKind, ModelChart n kind M),
          ∀ p : M, ∃ c ∈ atlas, p ∈ c.2.source

end Specs.Geo06.ManifoldModels
