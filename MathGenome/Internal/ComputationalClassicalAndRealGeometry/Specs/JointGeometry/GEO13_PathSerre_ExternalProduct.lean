import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PathSerre_ProductDiagonal
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PathSerre_SkeletalPages

/-! Filtered exterior products for the skeletal filtration of the endpoint fibration. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Set
open AdvancedHomologicalAlgebra AdvancedHomologicalAlgebra.FilteredPage
open scoped TensorProduct

universe u

namespace JointGeometry.PathSerre.ExternalProductSpecs

open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.Homology.Specs
open JointGeometry.PathLayers.Specs
open JointGeometry.PathSerre.Specs (Cochains pathCochains)
open JointGeometry.PathSerre.ProductDiagonalSpecs (endpointProductStage)
open JointGeometry.PathSerre.SkeletalSpecs (skeletalFiltration)
open JointGeometry.FilteredPages.Specs (FilteredPairing)
open P202Specs.AlexanderWhitney (productSpace)
open P202Specs.RelativeFundamentalClass.Triple (subspacePair)
open P202Specs.CohomologyPairs (cochainSequence)
open Top03Specs.HomologyCrossProduct (unionPair homologyCrossProduct)

abbrev total (B : BasedCW.{u}) := productSpace (pathSpace B) (pathSpace B)

abbrev productStageSpace (B : BasedCW.{u}) (p : ℕ) :=
  TopCat.of (endpointProductStage B p)

def productStageInclusion (B : BasedCW.{u}) (p : ℕ) :
    productStageSpace B p ⟶ total B :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

abbrev productRestriction (B : BasedCW.{u}) (p : ℤ) :
    Cochains (total B) ⟶ Cochains (productStageSpace B p.toNat) :=
  (cochains F₂).map (productStageInclusion B p.toNat).op

theorem productStage_mono (B : BasedCW.{u}) : Monotone (endpointProductStage B) := by
  intro p q hp z hz
  simp only [endpointProductStage, ProductDiagonalSpecs.productStage, mem_iUnion] at hz ⊢
  obtain ⟨a, b, hab, hz⟩ := hz
  exact ⟨a, b, hab.trans_le hp, hz⟩

/-- The sum filtration on the actual cochains of the product space. -/
def productFiltration (B : BasedCW.{u}) : Filtration (Cochains (total B)) where
  piece p k := kernelSubobject ((productRestriction B p).f k)
  decreasing p k := by
    let q := p + 1
    let i : productStageSpace B p.toNat ⟶ productStageSpace B q.toNat :=
      TopCat.ofHom ⟨Set.inclusion (productStage_mono B (Int.toNat_le_toNat (by dsimp [q]; omega))),
        continuous_inclusion _⟩
    have h : productRestriction B q ≫ (cochains F₂).map i.op =
        productRestriction B p := by
      rw [← Functor.map_comp, ← op_comp]
      rfl
    rw [← HomologicalComplex.congr_hom h k]
    exact kernelSubobject_comp_le _ _
  preserved p i j := by
    let ρ := productRestriction B p
    let a := (kernelSubobject (ρ.f i)).arrow
    have h : (a ≫ (Cochains (total B)).d i j) ≫ ρ.f j = 0 := by
      rw [Category.assoc, ← ρ.comm, ← Category.assoc, kernelSubobject_arrow_comp, zero_comp]
    exact ⟨factorThruKernelSubobject _ _ h, factorThruKernelSubobject_comp_arrow _ _ h⟩

def productLayer (B : BasedCW.{u}) (p : ℕ) : Pair.{u} :=
  subspacePair (endpointProductStage B p) (endpointProductStage B (p + 1))

abbrev endpointLayer (B : BasedCW.{u}) (p : ℕ) := layer (endpoint B) p

/-- The product of the two skeletal layer pairs maps into the corresponding
layer of the sum filtration. Each of the relative faces lands one stage lower. -/
def rectangleLayerMap (B : BasedCW.{u}) (p s : ℕ) :
    unionPair (endpointLayer B p) (endpointLayer B s) ⟶ productLayer B (p+s) := by
  let A := stageSet (endpoint B)
  have hrect {i j t : ℕ} (h : i+j<t) :
      A (i+1) ×ˢ A (j+1) ⊆ endpointProductStage B t :=
    fun _ hz => mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨h, hz⟩⟩⟩
  have hl {z : pathSpace B × pathSpace B}
      (h₁ : z.1 ∈ A p) (h₂ : z.2 ∈ A (s+1)) :
      z ∈ endpointProductStage B (p+s) := by
    cases p with
    | zero =>
      simp [A, stageSet, skeletonBelow, Topology.CWComplex.skeletonLT_zero_eq_empty] at h₁
    | succ p => exact hrect (i := p) (j := s) (by omega) ⟨h₁,h₂⟩
  have hr {z : pathSpace B × pathSpace B}
      (h₁ : z.1 ∈ A (p+1)) (h₂ : z.2 ∈ A s) :
      z ∈ endpointProductStage B (p+s) := by
    cases s with
    | zero =>
      simp [A, stageSet, skeletonBelow, Topology.CWComplex.skeletonLT_zero_eq_empty] at h₂
    | succ s => exact hrect (i := p) (j := s) (by omega) ⟨h₁,h₂⟩
  let g : (unionPair (endpointLayer B p) (endpointLayer B s)).space → total B :=
    fun z => (z.1.val, z.2.val)
  have hg (z : (unionPair (endpointLayer B p) (endpointLayer B s)).space) :
      g z ∈ endpointProductStage B (p+s+1) :=
    hrect (i := p) (j := s) (by omega) ⟨z.1.property,z.2.property⟩
  exact ⟨TopCat.ofHom ⟨fun z => ⟨g z, hg z⟩,
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).subtype_mk hg⟩,
    fun z hz => hz.elim (fun h => hl h z.2.property) (fun h => hr z.1.property h)⟩

abbrev ExteriorPairing (B : BasedCW.{u}) :=
  FilteredPairing (skeletalFiltration (endpoint B)) (skeletalFiltration (endpoint B))
    (productFiltration B)

/-- The cocycle representative equation for the absolute exterior cup product. -/
def InducesExteriorCup {B : BasedCW.{u}} (P : ExteriorPairing B) : Prop :=
  ∀ (a b : ℕ) (x : (pathCochains B).cycles (a : ℤ))
      (y : (pathCochains B).cycles (b : ℤ)),
    ∃ z : (Cochains (total B)).cycles ((a+b : ℕ) : ℤ),
      HEq ((Cochains (total B)).iCycles _ z)
        (P.mul a b ((pathCochains B).iCycles _ x) ((pathCochains B).iCycles _ y)) ∧
      (Cochains (total B)).homologyπ _ z =
        cohomologyCross F₂ (pathSpace B) (pathSpace B) a b
          ((pathCochains B).homologyπ _ x) ((pathCochains B).homologyπ _ y)

/-- A relative cocycle on a layer represents an ambient cochain when its image
in absolute cochains is the restriction of that ambient cochain. -/
def RepresentsOn {X : TopCat.{u}} (Q : Pair.{u}) (i : Q.space ⟶ X) (k : ℤ)
    (x : (Cochains X).X k) (c : HCR F₂ Q k) : Prop :=
  ∃ z : ((relativeCochains F₂).obj (op Q)).cycles k,
    (cochainSequence F₂ F₂ Q).f.f k (((relativeCochains F₂).obj (op Q)).iCycles k z) =
      ((cochains F₂).map i.op).f k x ∧
    ((relativeCochains F₂).obj (op Q)).homologyπ k z = c

/-- The relative homology cross product followed by the inclusion of the rectangle. -/
def rectangleCross (B : BasedCW.{u}) (p s a b : ℕ)
    (x : HR F₂ (endpointLayer B p) (a : ℤ)) (y : HR F₂ (endpointLayer B s) (b : ℤ)) :
    HR F₂ (productLayer B (p+s)) ((a+b : ℕ) : ℤ) :=
  (relativeHomologyFunctor F₂ ((a+b : ℕ) : ℤ)).map (rectangleLayerMap B p s)
    (homologyCrossProduct F₂ (endpointLayer B p) (endpointLayer B s) a b (x ⊗ₜ[F₂] y))

/-- Evaluation on the matching rectangle is the product of the two evaluations.
Tests in a different filtration or cohomological bidegree give zero.
In particular the matching tests include the prescribed cellProbe in each factor. -/
def InducesLayerProduct {B : BasedCW.{u}} (P : ExteriorPairing B) : Prop :=
  ∀ (p s a b : ℕ) (x : (pathCochains B).X (a : ℤ)) (y : (pathCochains B).X (b : ℤ)),
    x ∈ AdvancedHomologicalAlgebra.MultiplicativePages.carrier
      ((skeletalFiltration (endpoint B)).piece p a) →
    y ∈ AdvancedHomologicalAlgebra.MultiplicativePages.carrier
      ((skeletalFiltration (endpoint B)).piece s b) →
    ∀ (α : HCR F₂ (endpointLayer B p) (a : ℤ))
      (β : HCR F₂ (endpointLayer B s) (b : ℤ)),
    RepresentsOn (endpointLayer B p) (stageToTotal (endpoint B) (p+1)) a x α →
    RepresentsOn (endpointLayer B s) (stageToTotal (endpoint B) (s+1)) b y β →
    ∃ γ : HCR F₂ (productLayer B (p+s)) ((a+b : ℕ) : ℤ),
      RepresentsOn (productLayer B (p+s)) (productStageInclusion B (p+s+1))
        ((a+b : ℕ) : ℤ) ((by norm_cast : (a : ℤ)+b = ((a+b : ℕ) : ℤ)) ▸ P.mul a b x y) γ ∧
      (∀ (v : HR F₂ (endpointLayer B p) (a : ℤ))
          (w : HR F₂ (endpointLayer B s) (b : ℤ)),
        relativeKronecker F₂ _ _ γ (rectangleCross B p s a b v w) =
          relativeKronecker F₂ _ _ α v * relativeKronecker F₂ _ _ β w) ∧
      ∀ (i j c d : ℕ) (hf : i+j = p+s) (hk : c+d = a+b),
        (i ≠ p ∨ c ≠ a) →
        ∀ (v : HR F₂ (endpointLayer B i) (c : ℤ)) (w : HR F₂ (endpointLayer B j) (d : ℤ)),
          relativeKronecker F₂ (productLayer B (i+j)) ((c+d : ℕ) : ℤ)
            (hf.symm ▸ hk.symm ▸ γ) (rectangleCross B i j c d v w) = 0

namespace Expected

/-- The pairing exists with the absolute and relative normalizations on the same cochains. -/
def filteredExternalProduct : Prop :=
  ∀ B : BasedCW.{u}, ∃ P : ExteriorPairing B, InducesExteriorCup P ∧ InducesLayerProduct P

end Expected
end JointGeometry.PathSerre.ExternalProductSpecs
