import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HHureOne
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Chains
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.HurewiczOne
import Mathlib.Algebra.Group.Equiv.TypeTags

noncomputable section
namespace JointTopology.Homotopy.HHureOne
open CategoryTheory HomologicalComplex
open P202Specs.Topology P202Specs.SingularChains P202Specs.HurewiczOne
universe u
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private lemma short_map {S T : ShortComplex (ModuleCat.{u} ℤ)} (g : S ⟶ T)
    (a : LinearMap.ker S.g.hom) (b : LinearMap.ker T.g.hom) (h : g.τ₂ a.val = b.val) :
    ShortComplex.homologyMap g (S.moduleCatHomologyIso.inv (S.moduleCatLeftHomologyData.π a)) =
      T.moduleCatHomologyIso.inv (T.moduleCatLeftHomologyData.π b) := by
  have hc : ShortComplex.cyclesMap g (S.moduleCatCyclesIso.inv a) =
      T.moduleCatCyclesIso.inv b := by
    apply (ModuleCat.mono_iff_injective T.iCycles).mp inferInstance
    rw [← ModuleCat.comp_apply, ShortComplex.cyclesMap_i, ModuleCat.comp_apply,
      ← ModuleCat.comp_apply S.moduleCatCyclesIso.inv, S.moduleCatCyclesIso_inv_iCycles,
      ← ModuleCat.comp_apply T.moduleCatCyclesIso.inv, T.moduleCatCyclesIso_inv_iCycles]
    exact h
  rw [← ModuleCat.comp_apply T.moduleCatLeftHomologyData.π,
      ← T.moduleCatCyclesIso_inv_π, ModuleCat.comp_apply,
      ← ModuleCat.comp_apply S.moduleCatLeftHomologyData.π,
      ← S.moduleCatCyclesIso_inv_π, ModuleCat.comp_apply,
      ← ModuleCat.comp_apply, ShortComplex.homologyπ_naturality, ModuleCat.comp_apply, hc]

private abbrev shift (X : TopCat.{u}) :=
  (complex ℤ ℤ X).extendHomologyIso (degreeEmbedding 0) (j := 1) (j' := 1) rfl

private abbrev triple (X : TopCat.{u}) :=
  (complex ℤ ℤ X).isoSc' 2 1 0 (by simp) (by simp)

lemma cycle_map {X Y : TopCat.{u}} (f : X ⟶ Y) (a : OneCycles X) (b : OneCycles Y)
    (h : (chainMap ℤ ℤ f).f 1 a.val = b.val) :
    Spec.H₁.map f (cycleClass X a.val a.property) = cycleClass Y b.val b.property := by
  let F := chainMap ℤ ℤ f
  let g := (triple X).inv ≫ (shortComplexFunctor _ _ 1).map F ≫ (triple Y).hom
  have hs := short_map g a b h
  unfold g at hs
  rw [ShortComplex.homologyMap_comp, ShortComplex.homologyMap_comp,
    ModuleCat.comp_apply, ModuleCat.comp_apply] at hs
  apply (ModuleCat.mono_iff_injective ((shift Y).hom ≫
    (ShortComplex.homologyMapIso (triple Y)).hom)).mp inferInstance
  have rep (Z : TopCat.{u}) (z : OneCycles Z) :
      (shift Z).hom (cycleClass Z z.val z.property) =
        (ShortComplex.homologyMapIso (triple Z)).inv
          (((complex ℤ ℤ Z).sc' 2 1 0).moduleCatHomologyIso.inv
            (((complex ℤ ℤ Z).sc' 2 1 0).moduleCatLeftHomologyData.π z)) := by
    exact Iso.inv_hom_id_apply (shift Z) _
  have nat : Spec.H₁.map f ≫ (shift Y).hom = (shift X).hom ≫ homologyMap F 1 :=
    extendHomologyIso_hom_naturality F (degreeEmbedding 0) (j := 1) rfl
  erw [ModuleCat.comp_apply (shift Y).hom _ (Spec.H₁.map f _),
    ← ModuleCat.comp_apply (Spec.H₁.map f) (shift Y).hom, nat,
    ModuleCat.comp_apply (shift X).hom (homologyMap F 1), rep X a,
    ModuleCat.comp_apply (shift Y).hom _ (cycleClass Y b.val b.property),
    rep Y b, Iso.inv_hom_id_apply]
  exact hs

theorem hurewiczOne : Spec.hurewiczOne.{u} := by
  let e (X : TopCat.{u}) [PathConnectedSpace X] (x : X) :=
    (MulEquiv.toAdditive (HPi.oneEquiv x).abelianizationCongr).trans
      (P202.HurewiczOne.hurewiczOne X x).choose
  have formula (X : TopCat.{u}) [PathConnectedSpace X] (x : X) (a : CubeMap 1 x) :
      let c := pathChain (X := X) (genLoopEquivOfUnique (Fin 1) a)
      ∃ hc : boundary ℤ ℤ X 0 c = 0,
        e X x (Additive.ofMul (Abelianization.of (cubeClass a))) = cycleClass X c hc := by
    obtain ⟨hc, he⟩ := (P202.HurewiczOne.hurewiczOne X x).choose_spec
      (genLoopEquivOfUnique (Fin 1) a)
    rw [← C1_1.lowDegrees.{u,u}.1 X x a] at he
    exact ⟨hc, he⟩
  refine ⟨e, formula, ?_⟩
  rintro X Y _ _ x y f ⟨z⟩
  obtain ⟨a, rfl⟩ := C1_1.representatives.1 0 X x z
  obtain ⟨ha, ea⟩ := formula X x a
  obtain ⟨hb, eb⟩ := formula Y y (cubeMap f a)
  change e Y y (Additive.ofMul (Abelianization.of (cubeClass (cubeMap f a)))) =
    Spec.H₁.map (TopCat.ofHom f.map) (e X x (Additive.ofMul (Abelianization.of (cubeClass a))))
  rw [ea, eb]
  symm
  refine cycle_map (TopCat.ofHom f.map) ⟨_, ha⟩ ⟨_, hb⟩ ?_
  simp only [pathChain, P202.SingularChains.chainMap_single]
  rfl

end JointTopology.Homotopy.HHureOne
