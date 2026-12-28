import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C3_4
import MathGenome.Internal.AlgebraCore.P103.Ch11.ArbitraryRankPIDSubmodules
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.EuclideanDomain.Int

noncomputable section
namespace JointTopology.Homotopy.Evaluation
universe u v
open LinearMap

namespace Chains
variable (K : Chains.{u})

private theorem freePart (h : ∀ i, Module.Free ℤ (K.C i)) (n : ℕ)
    (S : Submodule ℤ (K.C n)) : Module.Free ℤ S := by
  let := h n
  exact P103.Ch11.ArbitraryRankPIDSubmodules.free_of_basis
    (Module.Free.chooseBasis ℤ (K.C n)) S

/-- Project onto cycles by subtracting a lift of the boundary. -/
theorem cycles_split (h : ∀ i, Module.Free ℤ (K.C i)) (n : ℕ) :
    ∃ p : K.C n →ₗ[ℤ] K.cycles n, ∀ z : K.cycles n, p z.val = z := by
  cases n with
  | zero =>
    exact ⟨LinearMap.id.codRestrict _ (fun _ => Submodule.mem_top), fun _ => rfl⟩
  | succ n =>
    let := K.freePart h n (range (K.d n))
    obtain ⟨s, hs⟩ := (K.d n).rangeRestrict.exists_rightInverse_of_surjective
      (range_rangeRestrict _)
    let q := LinearMap.id - s.comp (K.d n).rangeRestrict
    have hq (x : K.C (n+1)) : q x ∈ K.cycles (n+1) := by
      have he : K.d n (s ((K.d n).rangeRestrict x)) = K.d n x :=
        congrArg Subtype.val (LinearMap.congr_fun hs ((K.d n).rangeRestrict x))
      change K.d n (x - s ((K.d n).rangeRestrict x)) = 0
      rw [map_sub, he, sub_self]
    refine ⟨q.codRestrict _ hq, fun z => Subtype.ext ?_⟩
    have hz : (K.d n).rangeRestrict z.val = 0 := Subtype.ext z.property
    change z.val - s ((K.d n).rangeRestrict z.val) = z.val
    rw [hz, map_zero, sub_zero]

variable (A : Type v) [AddCommGroup A]

/-- A cocycle restricts to cycles and kills boundaries. -/
def onHomology (r : ℕ) :
    K.cocycles A r →ₗ[ℤ] (K.homology r →ₗ[ℤ] A) where
  toFun f := (range (K.boundary r)).liftQ (f.val.comp (K.cycles r).subtype) (by
    rintro _ ⟨x, rfl⟩
    exact LinearMap.congr_fun (mem_ker.mp f.property) x)
  map_add' f g := by
    apply LinearMap.ext
    intro x
    exact Submodule.Quotient.induction_on _ x (fun _ => rfl)
  map_smul' a f := by
    apply LinearMap.ext
    intro x
    exact Submodule.Quotient.induction_on _ x (fun _ => rfl)

/-- Evaluation on cycles, independent of the coboundary representative. -/
def evaluate (n : ℕ) :
    K.cohomologySucc A n →ₗ[ℤ] (K.homology (n+1) →ₗ[ℤ] A) :=
  (range (K.coboundary A n)).liftQ (K.onHomology A (n+1)) (by
    rintro _ ⟨g, rfl⟩
    apply mem_ker.mpr
    apply LinearMap.ext
    intro x
    refine Submodule.Quotient.induction_on _ x ?_
    intro z
    change g (K.d n z.val) = 0
    rw [show K.d n z.val = 0 from z.property, map_zero])

theorem evaluate_mk (n : ℕ) (f : K.cocycles A (n+1)) (z : K.cycles (n+1)) :
    K.evaluate A n (Submodule.Quotient.mk f) (Submodule.Quotient.mk z) =
      f.val z.val := rfl

theorem evaluate_surjective (h : ∀ i, Module.Free ℤ (K.C i)) (n : ℕ) :
    Function.Surjective (K.evaluate A n) := by
  intro φ
  obtain ⟨p, hp⟩ := K.cycles_split h (n+1)
  let B := range (K.boundary (n+1))
  let f := φ.comp (B.mkQ.comp p)
  have hf : f ∈ K.cocycles A (n+1) := by
    apply mem_ker.mpr
    apply LinearMap.ext
    intro x
    change φ (Submodule.Quotient.mk (p (K.boundary (n+1) x).val)) = 0
    rw [hp, (Submodule.Quotient.mk_eq_zero B).mpr ⟨x, rfl⟩, map_zero]
  refine ⟨Submodule.Quotient.mk (⟨f, hf⟩ : K.cocycles A (n+1)), ?_⟩
  apply LinearMap.ext
  intro x
  refine Submodule.Quotient.induction_on _ x ?_
  intro z
  change φ (Submodule.Quotient.mk (p z.val)) = φ (Submodule.Quotient.mk z)
  rw [hp]

theorem evaluate_injective (h : ∀ i, Module.Free ℤ (K.C i)) (n : ℕ)
    (hv : Subsingleton (K.homology n)) : Function.Injective (K.evaluate A n) := by
  obtain ⟨p, hp⟩ := K.cycles_split h n
  have hb : range (K.boundary n) = ⊤ := by
    apply top_unique
    intro z _
    exact (Submodule.Quotient.mk_eq_zero _).mp (hv.elim _ _)
  let := K.freePart h n (K.cycles n)
  obtain ⟨s, hs⟩ := (K.boundary n).exists_rightInverse_of_surjective hb
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro c
  refine Submodule.Quotient.induction_on _ c ?_
  intro f hf
  have hz (z : K.cycles (n+1)) : f.val z.val = 0 :=
    LinearMap.congr_fun hf (Submodule.Quotient.mk z)
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨f.val.comp (s.comp p), ?_⟩
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  have hx : s (K.boundary n x) - x ∈ K.cycles (n+1) := by
    have he : K.d n (s (K.boundary n x)) = K.d n x :=
      congrArg Subtype.val (LinearMap.congr_fun hs (K.boundary n x))
    change K.d n (s (K.boundary n x) - x) = 0
    rw [map_sub, he, sub_self]
  change f.val (s (p (K.boundary n x).val)) = f.val x
  rw [hp, ← sub_eq_zero, ← map_sub]
  exact hz ⟨_, hx⟩

end Chains

/-- TOP04-3.4. The isomorphism is induced by evaluation on cycles. -/
theorem cohomologyEvaluation : expected.{u,v} := by
  intro K h A _ n hv
  exact ⟨LinearEquiv.ofBijective (K.evaluate A n)
    ⟨K.evaluate_injective A h n hv, K.evaluate_surjective A h n⟩,
    K.evaluate_mk A n⟩

end JointTopology.Homotopy.Evaluation
