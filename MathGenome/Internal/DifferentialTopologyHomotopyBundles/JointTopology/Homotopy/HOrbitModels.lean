import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HOrbitModels
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HOrbitWFS

open CategoryTheory MorphismProperty HomotopicalAlgebra Limits
open SSet.modelCategoryQuillen (I J)
universe u
namespace JointTopology.Homotopy.Equivariant.Simplicial.OrbitModels
open OrbitWFS Factor
variable {G : Type u} [Group G] {C : Type (u+1)} [Category.{u} C]
  (E : Orbit G → C ⥤ SSet.{u}) (T : Orbit G → SSet.{u} ⥤ C)

private theorem twoOfThree (M : ModelCategory SSet.{u}) (h : Spec.IsKanQuillen M) :
    (weak E).HasTwoOutOfThreeProperty := by
  let _ := M
  let W := weakEquivalences SSet.{u}
  refine { comp_mem := ?_, of_postcomp := ?_, of_precomp := ?_ }
  · intro X Y Z f g hf hg A
    apply (h.1 _).mp
    rw [Functor.map_comp]
    exact W.comp_mem _ _ ((h.1 _).mpr (hf A)) ((h.1 _).mpr (hg A))
  · intro X Y Z f g hg hfg A
    have t := (h.1 _).mpr (hfg A)
    rw [Functor.map_comp] at t
    exact (h.1 _).mp (W.of_postcomp _ _ ((h.1 _).mpr (hg A)) t)
  · intro X Y Z f g hf hfg A
    have t := (h.1 _).mpr (hfg A)
    rw [Functor.map_comp] at t
    exact (h.1 _).mp (W.of_precomp _ _ ((h.1 _).mpr (hf A)) t)

-- Identify the boundary right class so the cellular factorization can be
-- used functorially, including on the left by rewriting the right class.
private theorem boundaryRight (M : ModelCategory SSet.{u}) (h : Spec.IsKanQuillen M)
    (b : conclusion boundaries T E) :
    (generators boundaries T).rlp = fib E ⊓ weak E := by
  let _ := M
  ext X Y p
  have test (A : Orbit G) : I.rlp ((E A).map p) ↔
      J.rlp ((E A).map p) ∧ Spec.realizationWeak ((E A).map p) :=
    (h.2.2 _).symm.trans (and_congr (h.2.1 _) (h.1 _))
  rw [b.2 p]
  refine ⟨fun hp => ?_, fun hp A k => (test A).mpr ⟨hp.1 A, hp.2 A⟩ _ ⟨k⟩⟩
  have perOrbit (A) : I.rlp ((E A).map p) := by
    rintro _ _ _ ⟨k⟩
    exact hp A k
  exact ⟨fun A => ((test A).mp (perOrbit A)).1, fun A => ((test A).mp (perOrbit A)).2⟩

private theorem construct [HasFiniteLimits C] [HasFiniteColimits C]
    (M : ModelCategory SSet.{u}) (h : Spec.IsKanQuillen M)
    (s : systems E T) (b : conclusion boundaries T E) (j : conclusion horns T E) :
    testedModel E := by
  let _ : CategoryWithFibrations C := ⟨fib E⟩
  let _ : CategoryWithCofibrations C := ⟨cof E⟩
  let _ : CategoryWithWeakEquivalences C := ⟨weak E⟩
  let N := @ModelCategory.mk' C _ _ _ _ _ _ (twoOfThree E M h) s.1 s.2.1
  refine ⟨N, rfl, rfl, rfl, ?_, ?_⟩
  · change HasFunctorialFactorization (cof E) (fib E ⊓ weak E)
    unfold cof
    rw [← boundaryRight E T M h b]
    exact ⟨⟨b.1.some.ofLE
      (transfiniteCompositionsOfShape_pushouts_coproducts_le_llp_rlp _ _) le_rfl⟩⟩
  · refine ⟨⟨j.1.some.ofLE s.2.2.1 ?_⟩⟩
    intro X Y p hp A U V i hi
    simp only [SSet.modelCategoryQuillen.J, iSup_iff] at hi
    obtain ⟨n, ⟨k⟩⟩ := hi
    exact (j.2 p).mp hp A ⟨n,k⟩

theorem orbitModels : statement.{u} := by
  intro M h G _ _
  obtain ⟨d, e⟩ := orbitSystems M h G
  obtain ⟨b, j⟩ := orbitFactorization G
  refine ⟨construct _ _ M h d b.1 j.1, construct _ _ M h e b.2 j.2,
    inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · intro A n
    exact ⟨inferInstance, inferInstance⟩
  · intro n
    exact ⟨inferInstance, inferInstance⟩

end JointTopology.Homotopy.Equivariant.Simplicial.OrbitModels
