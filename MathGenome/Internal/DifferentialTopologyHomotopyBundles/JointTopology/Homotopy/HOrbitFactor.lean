import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HOrbitFactor
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HAdjunction
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HOrbitPushout
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.Types.Monomorphisms
import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory

noncomputable section
open HomotopicalAlgebra CategoryTheory MorphismProperty Limits Opposite
universe u
namespace JointTopology.Homotopy.Equivariant.Simplicial.Factor
attribute [local instance] Cardinal.fact_isRegular_aleph0 Cardinal.orderBotAleph0OrdToType
variable {G : Type u} [Group G] {C : Type (u+1)} [Category.{u} C]
  {ι : Type} (a : ι → CategoryTheory.Arrow SSet.{u})
  (T : Orbit G → SSet.{u} ⥤ C) (E : Orbit G → C ⥤ SSet.{u})


-- Adjunction identifies maps out of a tensor with maps from the finite
-- simplicial domain into the evaluated chain. This gives smallness at ℵ₀.
private theorem factor [HasColimitsOfSize.{u,u} C]
    (adj : ∀ A, T A ⊣ E A) (fin : ∀ k, (a k).left.Finite)
    (pres : ∀ A {X Y : C} (f : X ⟶ Y)
      (h : RelativeCellComplex.{u} (fun (_ : Cardinal.aleph0.{u}.ord.ToType) => (generators a T).homFamily) f),
      PreservesColimit h.F (E A)) : conclusion a T E := by
  let I := generators a T
  have : IsSmall.{u} I := isSmall_ofHoms ..
  have : I.IsCardinalForSmallObjectArgument Cardinal.aleph0.{u} := by
    refine { preservesColimit := ?_ }
    rintro _ _ X Y _ ⟨⟨A,k⟩⟩ f h
    have := fin k
    have := pres A f h
    have : PreservesColimit h.F (E A ⋙ coyoneda.obj (op (a k).left)) := by infer_instance
    exact preservesColimit_of_natIso h.F (F := E A ⋙ coyoneda.obj (op (a k).left))
      (((adj A).compCoyonedaIso.app (op (a k).left)).symm)
  constructor
  · let d := SmallObject.functorialFactorizationData I Cardinal.aleph0.{u}
    refine ⟨{ Z := d.Z, i := d.i, p := d.p, fac := d.fac, hp := d.hp, hi := ?_ }⟩
    intro f
    let e : ℕ ≃o Cardinal.aleph0.{u}.ord.ToType := ULift.orderIso.{u}.symm.trans
      (OrderIso.ofRelIsoLT (Nonempty.some (by simp [← Ordinal.type_eq])))
    rw [transfiniteCompositionsOfShape_eq_of_orderIso _ e]
    exact SmallObject.transfiniteCompositionsOfShape_ιObj I Cardinal.aleph0.{u} f.hom
  · intro X Y p
    constructor
    · intro hp A k
      exact ((adj A).hasLiftingProperty_iff _ _).mp (hp _ (.mk (A,k)))
    · rintro hp _ _ _ ⟨⟨A,k⟩⟩
      exact ((adj A).hasLiftingProperty_iff _ _).mpr (hp A k)

private theorem sumMono (U : C ⥤ SSet.{u}) [PreservesColimitsOfSize.{u,u} U]
    (I : MorphismProperty C) (hi : I ≤ (monomorphisms _).inverseImage U) :
    coproducts.{u} I ≤ (monomorphisms _).inverseImage U := by
  intro X Y p hp
  obtain ⟨D,hd⟩ := (coproducts_iff _ _).mp hp
  obtain ⟨F,H,c,d,hc,hd,g,hg⟩ := hd
  refine coproducts_le.{u} (monomorphisms SSet.{u}) (U.map _) ?_
  apply colimitsOfShape_le_coproducts _ D
  refine colimitsOfShape.mk' _ _ _ _ (isColimitOfPreserves U hc)
    (isColimitOfPreserves U hd) (Functor.whiskerRight g U) (fun j => hi _ (hg j)) _ ?_
  intro j
  simp only [Functor.mapCocone_ι_app, Functor.whiskerRight_app, ← U.map_comp,
    hc.fac, NatTrans.comp_app]

private theorem stageMono (A : Orbit G) (hm : ∀ k, Mono (a k).hom) :
    (coproducts.{u} (generators a (orbitTensor (G := G)))).pushouts ≤
      (monomorphisms _).inverseImage (Action.forget SSet G) := by
  rintro X Y p ⟨B,D,i,b,d,hi,sq⟩
  apply ((Cells.preservesAttachments.{u,u} A).1 i b d p _ sq.flip).2.1
  refine sumMono (Action.forget SSet G) _ ?_ _ hi
  rintro _ _ _ ⟨⟨K,k⟩⟩
  change Mono ((orbitTensor K).map (a k).hom).hom
  rw [NatTrans.mono_iff_mono_app]
  intro n
  apply (mono_iff_injective _).mpr
  exact Function.Injective.prodMap Function.injective_id
    ((mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app _).mp (hm k) n))

-- Forget the action to check monicity of all transition maps, then use
-- the fixed-point union theorem on the original equivariant chain.
private theorem preserveFixed (hm : ∀ k, Mono (a k).hom) (A : Orbit G)
    {X Y : GSSet G} (f : X ⟶ Y) (h : RelativeCellComplex.{u}
      (fun (_ : Cardinal.aleph0.{u}.ord.ToType) => (generators a orbitTensor).homFamily) f) :
    PreservesColimit h.F (Spec.Phi G ⋙ evaluation A) := by
  have : IsStableUnderTransfiniteComposition.{u} (monomorphisms SSet.{u}) := by
    constructor
    infer_instance
  have le : (coproducts.{u} (ofHoms (generators a (orbitTensor (G := G))).homFamily)).pushouts ≤
      (monomorphisms _).inverseImage (Action.forget SSet G) := by
    rw [ofHoms_homFamily]
    exact stageMono a A hm
  have : PreservesWellOrderContinuousOfShape Cardinal.aleph0.{u}.ord.ToType
      (Action.forget SSet.{u} G) := by
    constructor
    infer_instance
  let t := ((h.transfiniteCompositionOfShape _).ofLE le).map
  apply preservesColimit_of_preserves_colimit_cocone h.isColimit
  exact ((Cells.preservesAttachments.{u,u} A).2.1 h.F _
    (fun g => t.mem_map g) h.isColimit).2.some

private theorem bothOfFinite (fin : ∀ k, (a k).left.Finite)
    (hm : ∀ k, Mono (a k).hom) (G : Type u) [Group G] : both a G := by
  constructor
  · apply factor a _ _ diagramAdj fin
    intro A X Y f h
    unfold evaluation
    infer_instance
  · exact factor a _ _ (fun A => (orbitEvaluation G A).choose) fin (preserveFixed a hm)

theorem orbitFactorization : statement.{u} := by
  intro G _ _
  constructor
  · apply bothOfFinite
    · intro n
      simp only [boundaries, CategoryTheory.Arrow.mk_left]
      infer_instance
    · intro n
      unfold boundaries
      change Mono (SSet.boundary n).ι
      infer_instance
  · apply bothOfFinite
    · intro k
      simp only [horns, CategoryTheory.Arrow.mk_left]
      infer_instance
    · intro k
      unfold horns
      change Mono (SSet.horn (k.1+1) k.2).ι
      infer_instance

end JointTopology.Homotopy.Equivariant.Simplicial.Factor
