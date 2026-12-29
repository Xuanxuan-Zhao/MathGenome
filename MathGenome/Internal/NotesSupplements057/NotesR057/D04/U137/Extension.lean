import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D04.U137.Extension
import Mathlib.Topology.TietzeExtension
/-! R057-D04-137. Intrinsic weights on compact supports. -/
open Set
open scoped ContDiff
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C14.MetricTopFormsAndDensities.Model
open Specs.D04.C15.OrientedManifoldAndDensityIntegrals.Model

namespace NotesR057.D04.U137


theorem extendWeight :
  ∀ {n : ℕ} {M : Set (E n)} {K : Set M}, IsCompact K →
    ∀ w : M → ℝ, Continuous w → ∃ W : C(E n, ℝ), ∀ x ∈ K, W x.val = w x := by
  intro n M K hK w hw
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let e : K → E n := fun x => x.val.val
  have he : Topology.IsClosedEmbedding e := by
    apply Continuous.isClosedEmbedding
    · exact continuous_subtype_val.comp continuous_subtype_val
    · exact Subtype.val_injective.comp Subtype.val_injective
  let f : C(K, ℝ) := ⟨fun x => w x.val, hw.comp continuous_subtype_val⟩
  obtain ⟨W, hW⟩ := f.exists_extension' he
  exact ⟨W, fun x hx => congrFun hW ⟨x, hx⟩⟩

theorem extendTopWeight :
  ∀ {r : ℕ∞ω} {k n : ℕ} {M : Set (E n)} (η : TangentTopField r k M),
    IsCompact (topSupport η) → ∀ w : M → ℝ, Continuous w →
    ∃ W : C(E n, ℝ), (∀ x ∈ topSupport η, W x.val = w x) ∧
      (fun x : M => w x • η x) = (fun x : M => W x.val • η x) ∧
      topSupport (r := r) (k := k) (M := M) (fun x => w x • η x) ⊆ topSupport η ∧
      topSupport (r := r) (k := k) (M := M) (fun x => W x.val • η x) ⊆ topSupport η := by
  intro r k n M η hη w hw
  obtain ⟨W, hW⟩ := extendWeight hη w hw
  have bound (v : M → ℝ) :
      topSupport (r := r) (k := k) (M := M) (fun x => v x • η x) ⊆ topSupport η := by
    apply closure_mono
    intro x hx hzero
    exact hx (by change v x • η x = 0; rw [hzero, smul_zero])
  refine ⟨W, hW, ?_, bound w, bound (fun x => W x.val)⟩
  funext x
  by_cases hx : η x = 0
  · simp [hx]
  · rw [hW x (subset_closure (s := {y : M | η y ≠ 0}) hx)]

theorem extendDensityWeight :
  ∀ {n : ℕ} {M : Set (E n)} (ρ : DensityField M),
    IsCompact (tsupport ρ) → ∀ w : M → ℝ, Continuous w →
    ∃ W : C(E n, ℝ), (∀ x ∈ tsupport ρ, W x.val = w x) ∧
      (fun x : M => w x * ρ x) = (fun x : M => W x.val * ρ x) ∧
      tsupport (fun x : M => w x * ρ x) ⊆ tsupport ρ ∧
      tsupport (fun x : M => W x.val * ρ x) ⊆ tsupport ρ := by
  intro n M ρ hρ w hw
  obtain ⟨W, hW⟩ := extendWeight hρ w hw
  refine ⟨W, hW, ?_, tsupport_mul_subset_right (f := w) (g := ρ),
    tsupport_mul_subset_right (f := fun x : M => W x.val) (g := ρ)⟩
  funext x
  by_cases hx : ρ x = 0
  · simp [hx]
  · rw [hW x (subset_tsupport ρ hx)]

theorem reciprocalNoExtension :
  Continuous (fun x : Ioo (0 : ℝ) 1 => 1 / x.val) ∧
    ¬ ∃ W : ℝ → ℝ, ContinuousAt W 0 ∧ ∀ x ∈ Ioo (0 : ℝ) 1, W x = 1 / x := by
  refine ⟨continuous_const.div continuous_subtype_val (fun x => x.property.1.ne'), ?_⟩
  rintro ⟨W, hW, hagree⟩
  have hzero : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ⟨le_rfl, zero_le_one⟩
  have hc : ContinuousAt (fun x => W x * x) 0 := hW.mul continuousAt_id
  have hs : (fun x => W x * x) '' Ioo (0 : ℝ) 1 ⊆ {1} := by
    rintro _ ⟨x, hx, rfl⟩
    exact show W x * x = 1 by rw [hagree x hx, div_mul_cancel₀ _ hx.1.ne']
  have heq : W 0 * 0 = 1 := closure_minimal hs isClosed_singleton (mem_closure_image hc hzero)
  exact zero_ne_one ((mul_zero _).symm.trans heq)

end NotesR057.D04.U137
