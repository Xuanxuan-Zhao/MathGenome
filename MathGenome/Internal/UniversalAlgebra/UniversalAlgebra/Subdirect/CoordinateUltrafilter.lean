import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.TermConditions
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Subdirect.Classification
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Subuniverses
import Mathlib.Order.Filter.Ultrafilter.Basic

universe s w v

namespace UniversalAlgebra.Subalgebra

variable {S : Signature.{s}} {I : Type w} {A : I → Type v}
  (M : ∀ i, Algebra S (A i)) (B : Subalgebra (Algebra.pi M))

/-- The kernel of the projection of a product subalgebra onto the coordinates in `J`. -/
def coordinateKernel (J : Set I) : Congruence (IsSubuniverse.algebra B.val.property) :=
  (Hom.piLift (fun i : J =>
    (Hom.piProj M i.val).comp (IsSubuniverse.inclusion B.val.property))).ker

theorem coordinateKernel_iff (J : Set I) (b c : B.val.val) :
    coordinateKernel M B J b c ↔ ∀ i ∈ J, b.val i = c.val i := by
  change (fun i : J => b.val i.val) = (fun i : J => c.val i.val) ↔ _
  exact ⟨fun h i hi => congrFun h ⟨i, hi⟩, fun h => funext fun i => h i.val i.property⟩

theorem coordinateKernel_empty : coordinateKernel M B ∅ = ⊤ := by
  apply Congruence.ext
  intro b c
  rw [coordinateKernel_iff]
  exact ⟨fun _ => Congruence.top_rel b c, fun _ _ hi => False.elim hi⟩

theorem coordinateKernel_univ : coordinateKernel M B Set.univ = ⊥ := by
  apply Congruence.ext
  intro b c
  rw [coordinateKernel_iff, Congruence.bot_rel_iff]
  exact ⟨fun h => Subtype.ext (funext fun i => h i (Set.mem_univ i)), fun h => h ▸ fun _ _ => rfl⟩

theorem coordinateKernel_union (J L : Set I) :
    coordinateKernel M B (J ∪ L) = coordinateKernel M B J ⊓ coordinateKernel M B L := by
  apply Congruence.ext
  intro b c
  rw [Congruence.inf_rel_iff]
  simp only [coordinateKernel_iff]
  exact ⟨fun h => ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩,
    fun ⟨hJ, hL⟩ i hi => hi.elim (hJ i) (hL i)⟩

/-- A proper completely meet-irreducible congruence of a congruence-distributive
product subalgebra admits an ultrafilter whose large coordinate sets have kernel below it. -/
theorem exists_coordinateUltrafilter [Nonempty I] [∀ i, Nonempty (A i)]
    (hDistrib : (IsSubuniverse.algebra B.val.property).CongruenceDistributive)
    (θ : Congruence (IsSubuniverse.algebra B.val.property))
    (hProper : θ < ⊤) (hIrred : θ.IsCompletelyMeetIrreducible) :
    ∃ U : Ultrafilter I, ∀ J : Set I, J ∈ U → coordinateKernel M B J ≤ θ := by
  classical
  let : DistribLattice (Congruence (IsSubuniverse.algebra B.val.property)) :=
    DistribLattice.ofInfSupLe fun a b c => (hDistrib a b c).le
  have badUnion {J L : Set I} (hJ : ¬ coordinateKernel M B J ≤ θ)
      (hL : ¬ coordinateKernel M B L ≤ θ) : ¬ coordinateKernel M B (J ∪ L) ≤ θ := by
    intro h
    have hMeet : (θ ⊔ coordinateKernel M B J) ⊓ (θ ⊔ coordinateKernel M B L) = θ := by
      rw [← sup_inf_left, ← coordinateKernel_union, sup_eq_left.mpr h]
    have hm := hIrred {θ ⊔ coordinateKernel M B J, θ ⊔ coordinateKernel M B L}
      (sInf_pair.trans hMeet)
    rcases Set.mem_insert_iff.mp hm with heq | heq
    · exact hJ (le_sup_right.trans_eq heq.symm)
    · exact hL (le_sup_right.trans_eq (Set.mem_singleton_iff.mp heq).symm)
  let F : Set (Set I) := {J | ¬ coordinateKernel M B Jᶜ ≤ θ}
  have badComplement (T : Finset (Set I)) (hT : (T : Set (Set I)) ⊆ F) :
      ¬ coordinateKernel M B (⋂₀ (T : Set (Set I)))ᶜ ≤ θ := by
    induction T using Finset.induction_on with
    | empty =>
        simpa only [Finset.coe_empty, Set.sInter_empty, Set.compl_univ, coordinateKernel_empty]
          using (not_le_of_gt hProper)
    | insert J T _ ih =>
        rw [Finset.coe_insert, Set.sInter_insert, Set.compl_inter]
        exact badUnion (hT (Finset.mem_insert_self J T))
          (ih fun _ hK => hT (Finset.mem_insert_of_mem hK))
  have hFinite (T : Finset (Set I)) (hT : (T : Set (Set I)) ⊆ F) :
      (⋂₀ (T : Set (Set I))).Nonempty := by
    refine Set.nonempty_iff_ne_empty.mpr fun h => badComplement T hT ?_
    rw [h, Set.compl_empty, coordinateKernel_univ]
    exact bot_le
  obtain ⟨U, hU⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty F hFinite
  refine ⟨U, fun J hJ => ?_⟩
  by_contra hBad
  have hCompl : Jᶜ ∈ F := by simpa only [F, Set.mem_ofPred_eq, compl_compl] using hBad
  exact (Ultrafilter.compl_mem_iff_notMem.mp (hU hCompl)) hJ

end UniversalAlgebra.Subalgebra
