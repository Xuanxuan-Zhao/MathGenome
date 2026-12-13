import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Characters
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.UniformSpace.Ultra.Completion
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

noncomputable section
namespace GeoVolumeTwo.Gauss
open UniformSpace IsUltrametricDist
universe u
variable {K : Type u} [NontriviallyNormedField K] {M : Type} [AddCommMonoid M]

theorem exists_max (p : AddMonoidAlgebra K M) :
    ∃ i, ∀ j, ‖p.coeff j‖ ≤ ‖p.coeff i‖ := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image (insert 0 p.coeff.support)
    (fun j => ‖p.coeff j‖) (Finset.insert_nonempty ..)
  refine ⟨i, fun j => ?_⟩
  by_cases h : j ∈ p.coeff.support
  · exact hi j (Finset.mem_insert_of_mem h)
  · simp [Finsupp.notMem_support_iff.mp h]

def gauss (p : AddMonoidAlgebra K M) := ‖p.coeff (exists_max p).choose‖

lemma bound (p : AddMonoidAlgebra K M) (i : M) : ‖p.coeff i‖ ≤ gauss p :=
  (exists_max p).choose_spec i

lemma gauss_le {p : AddMonoidAlgebra K M} {r : ℝ} (h : ∀ i, ‖p.coeff i‖ ≤ r) :
    gauss p ≤ r := h _

variable [IsUltrametricDist K]

lemma gauss_add (p q : AddMonoidAlgebra K M) :
    gauss (p+q) ≤ max (gauss p) (gauss q) := by
  apply gauss_le
  intro i
  change ‖p.coeff i + q.coeff i‖ ≤ _
  exact (norm_add_le_max ..).trans (max_le_max (bound p i) (bound q i))

def ringNorm : RingNorm (AddMonoidAlgebra K M) where
  toFun := gauss
  map_zero' := by simp [gauss]
  add_le' p q := (gauss_add p q).trans (max_le (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _)))
  neg' p := by
    apply le_antisymm
    · exact gauss_le fun i => by simpa using bound p i
    · exact gauss_le fun i => by simpa using bound (-p) i
  mul_le' p q := by
    classical
    refine gauss_le fun i => ?_
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    have h : 0 ≤ gauss p * gauss q := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    refine norm_sum_le_of_forall_le_of_nonneg h fun a _ => ?_
    rw [Finsupp.sum]
    refine norm_sum_le_of_forall_le_of_nonneg h fun b _ => ?_
    split
    · rw [norm_mul]
      exact mul_le_mul (bound p a) (bound q b) (norm_nonneg _) (norm_nonneg _)
    · simpa
  eq_zero_of_map_eq_zero' p h := by
    apply AddMonoidAlgebra.ext
    ext i
    exact norm_le_zero_iff.mp ((bound p i).trans_eq h)

scoped instance polyNorm : NormedCommRing (AddMonoidAlgebra K M) where
  mul_comm := mul_comm
  __ := (ringNorm (K := K) (M := M)).toNormedRing

scoped instance polyUltra : IsUltrametricDist (AddMonoidAlgebra K M) :=
  isUltrametricDist_of_forall_norm_add_le_max_norm gauss_add

lemma norm_single (i : M) (a : K) :
    ‖AddMonoidAlgebra.single i a‖ = ‖a‖ := by
  classical
  apply le_antisymm
  · apply gauss_le
    intro j
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split <;> simp
  · simpa [show ‖AddMonoidAlgebra.single i a‖ = gauss (AddMonoidAlgebra.single i a) from rfl] using bound (AddMonoidAlgebra.single i a) i

scoped instance polyOne : NormOneClass (AddMonoidAlgebra K M) :=
  ⟨(norm_single (0 : M) (1 : K)).trans norm_one⟩

scoped instance polyAlgebra : NormedAlgebra K (AddMonoidAlgebra K M) where
  norm_smul_le a p := by
    apply gauss_le
    intro i
    change ‖a * p.coeff i‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (bound p i) (norm_nonneg _)

abbrev Series (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]
    (M : Type) [AddCommMonoid M] := Completion (AddMonoidAlgebra K M)

abbrev Tate (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] (n : ℕ) :=
  Series K (Fin n → ℕ)

abbrev RestrictedLaurent (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] (n : ℕ) :=
  Completion (Toric.CoordLaurent K n)

def coeff (x : Series K M) (i : M) : K :=
  Completion.extension (fun p : AddMonoidAlgebra K M => p.coeff i) x

def Restricted (a : M → K) : Prop := Filter.Tendsto a Filter.cofinite (nhds 0)

section Ball
variable (A : Type u) [NormedCommRing A] [NormOneClass A] [IsUltrametricDist A]

def ball : Subring A where
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := by simp
  add_mem' {a b} ha hb := (norm_add_le_max a b).trans (max_le ha hb)
  mul_mem' {a b} ha hb := (norm_mul_le a b).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hb).trans ha)

def small : Ideal (ball A) where
  carrier := {x | ‖(x : A)‖ < 1}
  zero_mem' := by simp
  add_mem' {a b} ha hb := (norm_add_le_max (a : A) (b : A)).trans_lt (max_lt ha hb)
  smul_mem' a b hb := (norm_mul_le (a : A) (b : A)).trans_lt
    ((mul_le_of_le_one_left (norm_nonneg _) a.property).trans_lt hb)
end Ball

abbrev Residue (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] :=
  (ball K) ⧸ small K

scoped instance seriesOne : NormOneClass (Series K M) where
  norm_one := by rw [← Completion.coe_one, Completion.norm_coe, norm_one]

scoped instance seriesUltra : IsUltrametricDist (Series K M) := by
  apply isUltrametricDist_of_forall_norm_add_le_max_norm
  intro x y
  induction x, y using Completion.induction_on₂ with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih a b => simpa only [← Completion.coe_add, Completion.norm_coe] using norm_add_le_max a b

end GeoVolumeTwo.Gauss
namespace GeoVolumeTwo.GaussTypes
open GeoVolumeTwo.Gauss UniformSpace
universe u

def Tate := type_of% (@Gauss.Tate.{u})
def RestrictedLaurent := type_of% (@Gauss.RestrictedLaurent.{u})
def coeff := type_of% (@Gauss.coeff.{u})
def Restricted := type_of% (@Gauss.Restricted.{u})
def gauss := type_of% (@Gauss.gauss.{u})

variable (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] 
    (M : Type) [AddCommMonoid M]

def finiteCoeffs [CompleteSpace K] : Prop :=
  ∀ p : AddMonoidAlgebra K M, Gauss.coeff (p : Series K M) = p.coeff

def expansion [CompleteSpace K] : Prop :=
  (∀ x : Series K M, Gauss.Restricted (Gauss.coeff x)) ∧
  ∀ a : M → K, Gauss.Restricted a → ∃! x : Series K M, Gauss.coeff x = a

def maximum [CompleteSpace K] : Prop :=
  ∀ x : Series K M, IsGreatest (Set.range fun i => ‖Gauss.coeff x i‖) ‖x‖

def multiplicative [UniqueSums M] : Prop :=
  ∀ x y : Series K M, ‖x * y‖ = ‖x‖ * ‖y‖

def reduction [CompleteSpace K] : Prop :=
  ∃ ρ : ball (Series K M) →+* AddMonoidAlgebra (Residue K) M,
    Function.Surjective ρ ∧ RingHom.ker ρ = small (Series K M) ∧
    ∀ (x : ball (Series K M)) i, ∃ h : ‖Gauss.coeff (x : Series K M) i‖ ≤ 1,
      (ρ x).coeff i = Ideal.Quotient.mk (small K) ⟨Gauss.coeff (x : Series K M) i, h⟩

def units [CompleteSpace K] : Prop :=
  (∀ x : Series K M, ‖x‖ < 1 → IsUnit (1 - x)) ∧
  ∀ (x : Series K M) (a : K), ‖x‖ < ‖a‖ → IsUnit (x - algebraMap K _ a)

def finiteCoeffsStatement : Prop :=
  ∀ (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]
    (M : Type) [AddCommMonoid M] [CompleteSpace K], finiteCoeffs K M

def expansionStatement : Prop :=
  ∀ (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]
    (M : Type) [AddCommMonoid M] [CompleteSpace K], expansion K M

def maximumStatement : Prop :=
  ∀ (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]
    (M : Type) [AddCommMonoid M] [CompleteSpace K], maximum K M

def multiplicativeStatement : Prop :=
  ∀ (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]
    (M : Type) [AddCommMonoid M] [UniqueSums M], multiplicative K M

def reductionStatement : Prop :=
  ∀ (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]
    (M : Type) [AddCommMonoid M] [CompleteSpace K], reduction K M

def unitsStatement : Prop :=
  ∀ (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]
    (M : Type) [AddCommMonoid M] [CompleteSpace K], units K M

end GeoVolumeTwo.GaussTypes
