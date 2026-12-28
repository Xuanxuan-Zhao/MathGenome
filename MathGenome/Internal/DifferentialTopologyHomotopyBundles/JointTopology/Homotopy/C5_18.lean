import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_18
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HMinimalUnion
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HRatCriterion
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_17

noncomputable section
universe u v
namespace JointTopology.Homotopy.C5_18
open PL PL.Step HMinimalRigid
variable {A : CDGA.{v}}

/-- Killing the degree n generators fixes the algebra generated below n. -/
private theorem separate (M : Minimal A) (n : ℕ) (x : M.V n)
    (hx : gen M n x ∈ low A n) : x = 0 := by
  let l : ∀ i, M.V i →ₗ[ℚ] A := fun i => if i < n then gen M i else 0
  obtain ⟨F,hF,_⟩ := gradedLift M.V A l (by
    intro i y
    unfold l
    split
    · exact genGrade M i y
    · exact zero_mem _)
  let G := F.comp M.e.symm.toAlgHom
  have fix (a : A) (ha : a ∈ low A n) : G a = a := by
    induction ha using Algebra.adjoin_induction with
    | algebraMap r => exact G.commutes r
    | add _ _ _ _ h k => rw [map_add,h,k]
    | mul _ _ _ _ h k => rw [map_mul,h,k]
    | mem a ha =>
      obtain ⟨i,hi,ha⟩ := ha
      obtain ⟨z,rfl⟩ := M.e.surjective a
      change F (M.e.symm (M.e z)) = _
      rw [M.e.symm_apply_apply]
      replace ha := (M.graded i z).mp ha
      induction ha using Submodule.span_induction with
      | zero => simp
      | add _ _ _ _ h k => rw [map_add,map_add,h,k]
      | smul _ _ _ h => rw [map_smul,map_smul,h]
      | mem z hz =>
        change Monomial M.V i z at hz
        induction hz with
        | unit => simp
        | @cons j w k y _ ih =>
          rw [map_mul,map_mul,hF,ih (by omega)]
          simp only [l,ite_eq_left (show k < n by omega)]
          rfl
  have h := fix _ hx
  change F (M.e.symm (M.e (generator M.V n x))) = M.e (generator M.V n x) at h
  rw [M.e.symm_apply_apply,hF] at h
  apply C5_17.genInj M.V n
  apply M.e.injective
  simpa [l] using h.symm

/-- All nonlinear monomials factor through two lower degrees. -/
private theorem decompose (M : Minimal A) (n : ℕ) (a : A) (ha : a ∈ A.grade n) :
    a ∈ LinearMap.range (gen M n) ⊔ (low A n).toSubmodule := by
  apply pieceInd M (fun i => LinearMap.range (gen M i) ⊔ (low A i).toSubmodule)
    _ _ _ n a ha
  · exact Submodule.mem_sup_right (one_mem (low A 0))
  · intro i x
    exact Submodule.mem_sup_left ⟨x,rfl⟩
  · intro i j hi hj b hb _ c hc _
    exact Submodule.mem_sup_right ((low A (i+j)).mul_mem
      (below (by omega) hb) (below (by omega) hc))

theorem indecomposables (M : Minimal A) (n : ℕ) :
    Nonempty (M.V n ≃ₗ[ℚ] ((A.grade n) ⧸ lowerPart A n)) := by
  let f := (lowerPart A n).mkQ.comp ((gen M n).codRestrict _ (genGrade M n))
  have ker (x : M.V n) : f x = 0 ↔ gen M n x ∈ low A n :=
    Submodule.Quotient.mk_eq_zero _
  refine ⟨LinearEquiv.ofBijective f ⟨?_,?_⟩⟩
  · intro x y h
    apply sub_eq_zero.mp
    apply separate M n
    rw [← ker,map_sub,h,sub_self]
  · intro y
    obtain ⟨a,rfl⟩ := (lowerPart A n).mkQ_surjective y
    obtain ⟨_,⟨x,rfl⟩,b,hb,e⟩ := Submodule.mem_sup.mp (decompose M n a.val a.property)
    refine ⟨x,Eq.symm (sub_eq_zero.mp ?_)⟩
    change (lowerPart A n).mkQ a - (lowerPart A n).mkQ ⟨gen M n x,genGrade M n x⟩ = 0
    rw [← map_sub]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change a.val - gen M n x ∈ low A n
    rwa [← e,add_sub_cancel_left]

theorem generators : Spec.generators.{u,v} := by
  intro S P X _ _ _ x fin M r
  obtain ⟨L,hL⟩ := HMinimalUnion.existence P x fin
  obtain ⟨f,hf,_⟩ := MinimalCompare.comparison _ M L
  obtain ⟨e,_⟩ := (rigidity M.minimal L.minimal f hf).2 (r+2)
  obtain ⟨a⟩ := indecomposables M.minimal (r+2)
  obtain ⟨b⟩ := indecomposables L.minimal (r+2)
  obtain ⟨c⟩ := hL r
  exact ⟨((a.trans e).trans b.symm).trans c⟩

theorem maps : Spec.maps.{u} := HRatCriterion.criterion

end JointTopology.Homotopy.C5_18
