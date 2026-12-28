import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HOrbitQuillen
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HOrbitModels
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_24
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_25
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory MorphismProperty HomotopicalAlgebra Limits Opposite
universe u
namespace JointTopology.Homotopy.Equivariant.Simplicial.OrbitQuillen
open Factor OrbitWFS Cells
open private fixedSums fixedIso from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HOrbitWFS
open private limitUnit emptyUnit stepUnit unionUnit testedUnit goodApp from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_24
open private sumMono from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HOrbitFactor
open private boundaryRight from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HOrbitModels

variable {G : Type u} [Group G]

private lemma tensorUnit (A : Orbit G) (X : SSet.{u}) :
    IsIso ((orbitAdj G).unit.app ((diagramTensor A).obj X)) := by
  have : IsIso ((orbitAdj G).unit.app ((diagramTensor A).obj X) ≫ (Phi G).map (tensorIso A X).hom) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro K
    exact (fixedIso K.unop A X).isIso_hom
  exact IsIso.of_isIso_comp_right _ ((Phi G).map (tensorIso A X).hom)

private lemma sumUnit {D : Type u} (F : Discrete D ⥤ Diagram G) (c : Cocone F)
    (hc : IsColimit c) (h : ∀ i, IsIso ((orbitAdj G).unit.app (F.obj i))) :
    IsIso ((orbitAdj G).unit.app c.pt) := by
  let : PreservesColimitsOfSize.{u,u} (L G) := (orbitAdj G).leftAdjoint_preservesColimits
  rw [NatTrans.isIso_iff_isIso_app]
  intro A
  let K := A.unop
  have := fixedSums K D
  exact unionUnit (testedUnit K) F c (isColimitOfPreserves (atOrbit K) hc)
    (isColimitOfPreserves (L G ⋙ test K) hc) (fun i => goodApp (h i) K)

private abbrev gen (G : Type u) [Group G] :=
  generators boundaries (diagramTensor (G := G))

private lemma sumInjective {X Y : Diagram G} (i : X ⟶ Y)
    (hi : coproducts.{u} (gen G) i) : Mono i := by
  rw [NatTrans.mono_iff_mono_app]
  intro A
  refine sumMono (evaluation A.unop) (gen G) ?_ i hi
  rintro _ _ _ ⟨⟨B,n⟩⟩
  change Mono ((evaluation A.unop).map ((diagramTensor B).map (SSet.boundary n).ι))
  rw [NatTrans.mono_iff_mono_app]
  intro k
  apply (mono_iff_injective _).mpr
  exact Function.Injective.prodMap Function.injective_id
    ((mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app _).mp
      (show Mono (SSet.boundary n).ι from inferInstance) k))

private lemma stage {X Y : Diagram G} (f : X ⟶ Y)
    (hf : (coproducts.{u} (gen G)).pushouts f) :
    Mono f ∧ (IsIso ((orbitAdj G).unit.app X) → IsIso ((orbitAdj G).unit.app Y)) := by
  obtain ⟨B,D,i,b,d,hi,sq⟩ := hf
  have hm := sumInjective i hi
  constructor
  · exact ((preservesAttachments.{u,0} (⟨⊥⟩ : Orbit G)).2.2.1 i b d f hm sq.flip).1
  obtain ⟨J,hJ⟩ := (coproducts_iff _ _).mp hi
  obtain ⟨P,Q,c,e,hc,he,g,hg⟩ := hJ
  have both (j : Discrete J) : IsIso ((orbitAdj G).unit.app (P.obj j)) ∧
      IsIso ((orbitAdj G).unit.app (Q.obj j)) := by
    have aux {R S : Diagram G} (p : R ⟶ S) (hp : gen G p) :
        IsIso ((orbitAdj G).unit.app R) ∧ IsIso ((orbitAdj G).unit.app S) := by
      obtain ⟨⟨A,n⟩⟩ := hp
      exact ⟨tensorUnit A _, tensorUnit A _⟩
    exact aux _ (hg j)
  exact stepUnit sq.flip hm (sumUnit P c hc fun j => (both j).1)
    (sumUnit Q e he fun j => (both j).2)

theorem replacementUnit {X : Diagram G} (hx : Spec.diagramCellular X) :
    IsIso ((orbitAdj G).unit.app X) := by
  obtain ⟨h⟩ := hx
  refine limitUnit h.F _ h.isColimit ?_ ?_
  · intro i j f
    have le : i ≤ j := leOfHom f
    induction le with
    | refl =>
      rw [Subsingleton.elim f (𝟙 _), h.F.map_id]
      infer_instance
    | @step j hj ih =>
      let g : j ⟶ j.succ := homOfLE (Nat.le_succ j)
      have : Mono (h.F.map g) := (stage _ (h.map_mem j (not_isMax j))).1
      have := ih (homOfLE hj)
      rw [Subsingleton.elim f (homOfLE hj ≫ g), h.F.map_comp]
      infer_instance
  · intro n
    induction n with
    | zero =>
      apply emptyUnit
      intro A k
      let U := evaluation A.unop ⋙ (CategoryTheory.evaluation SimplexCategoryᵒᵖ (Type u)).obj k
      exact Function.isEmpty ((initialIsInitial.ofIso h.isoBot.symm).isInitialObj U |>.to PEmpty)
    | succ n ih => exact (stage _ (h.map_mem n (not_isMax n))).2 ih

private lemma retractUnit {F Q : Diagram G} (i : F ⟶ Q) (q : Q ⟶ F)
    (e : i ≫ q = 𝟙 F) (h : IsIso ((orbitAdj G).unit.app Q)) :
    IsIso ((orbitAdj G).unit.app F) := by
  let a := (orbitAdj G).unit
  let T := L G ⋙ Phi G
  have r : RetractArrow (a.app F) (a.app Q) := {
    i := Arrow.homMk i (T.map i) (a.naturality i)
    r := Arrow.homMk q (T.map q) (a.naturality q)
    retract := Arrow.hom_ext _ _ e (by
      change T.map i ≫ T.map q = 𝟙 _
      rw [← T.map_comp, e, T.map_id]) }
  exact of_retract (P := isomorphisms _) r h

private lemma weakTest [ModelCategory (Diagram G)]
    (w : weakEquivalences (Diagram G) = weak evaluation) {X Y : Diagram G} (f : X ⟶ Y) :
    weakEquivalences (Diagram G) f ↔ Spec.objectwiseWeak f := by
  rw [w]
  exact ⟨fun h A => h A.unop, fun h A => h (op A)⟩

theorem orbitQuillen : statement.{u} := by
  refine ⟨OrbitModels.orbitModels, ?_⟩
  intro M h G _ _ D E wd fd cd we fe
  have b := (orbitFactorization G).1.1
  have right := boundaryRight _ _ M h b
  obtain ⟨Q,q,hq⟩ := cellReplacement G
  have sectionQ (F : Diagram G) (hf : IsCofibrant F) :
      ∃ i : F ⟶ Q.obj F, i ≫ q.app F = 𝟙 F := by
    have l := (cofibration_iff _).mp ((isCofibrant_iff F).mp hf)
    rw [cd] at l
    have r : (fib evaluation ⊓ weak evaluation) (q.app F) := by
      rw [← right]
      exact (b.2 _).mpr fun A n => (hq F).2.1 (op A) n
    have : HasLiftingProperty (initial.to F) (q.app F) := l _ r
    have sq : CommSq (initial.to (Q.obj F)) (initial.to F) (q.app F) (𝟙 F) :=
      ⟨initial.hom_ext _ _⟩
    exact ⟨sq.lift, sq.fac_right⟩
  have unit (F : Diagram G) (hf : IsCofibrant F) : IsIso ((orbitAdj G).unit.app F) := by
    obtain ⟨i,hi⟩ := sectionQ F hf
    exact retractUnit i (q.app F) hi (replacementUnit (hq F).1)
  refine ⟨orbitAdj G, ?_, ?_, ⟨Q,q,?_⟩, unit, ?_⟩
  · unfold orbitAdj
    rw [Adjunction.mkOfHomEquiv_homEquiv]
    intros
    rfl
  · rw [DerivedFormalization.Model.isQuillen_iff_right]
    unfold trivialFibrations
    rw [fd, fe, wd, we]
    exact ⟨fun _ _ _ hp => hp, fun _ _ _ hp => hp⟩
  · intro F
    refine ⟨(hq F).1, ?_, (hq F).2.1, (hq F).2.2, sectionQ F⟩
    rw [isCofibrant_iff, cofibration_iff, cd, cof, ← right]
    exact transfiniteCompositionsOfShape_pushouts_coproducts_le_llp_rlp
      (gen G) ℕ _ (hq F).1
  · intro F X hf _ p
    have := unit F hf
    unfold Spec.fixedPointWeak
    rw [Adjunction.homEquiv_unit, ← weakTest wd, ← weakTest wd]
    exact ((weakEquivalences (Diagram G)).cancel_left_of_respectsIso
      ((orbitAdj G).unit.app F) ((Phi G).map p)).symm

end JointTopology.Homotopy.Equivariant.Simplicial.OrbitQuillen
