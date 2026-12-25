import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.RelativeExternalProducts
import MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.MultiplicativePages
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PathSerre_ExternalProduct_LayerProduct

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PathSerre_ExternalProduct_CochainProduct
noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open AdvancedHomologicalAlgebra.MultiplicativePages (carrier mem_carrier_kernel)
open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.Homology.Specs
open JointGeometry.PathLayers.Specs
open JointGeometry.PathSerre.Specs (Cochains pathCochains)
open P202Specs.RelativeFundamentalClass.Triple (subspacePair)
open P202Specs.CohomologyPairs (cochainSequence)

universe u

namespace JointGeometry.PathSerre.ExternalProduct

open ExternalProductSpecs
open SkeletalSpecs (skeletalFiltration)
open ProductDiagonalSpecs (endpointProductStage)
open JointGeometry.PathSerre.Specs (cochainRestriction)

private theorem restriction_d_zero {X : TopCat.{u}} {Q : Pair.{u}} {i : Q.space ⟶ X}
    {k : ℤ} {x : (Cochains X).X k} {α : HCR F₂ Q k} (h : RepresentsOn Q i k x α) :
    ((cochains F₂).map i.op).f (k+1) ((Cochains X).d k (k+1) x) = 0 := by
  obtain ⟨z, hz, _⟩ := h
  let ρ := (cochains F₂).map i.op
  let S := cochainSequence F₂ F₂ Q
  change ρ.f (k+1) ((Cochains X).d k (k+1) x) = 0
  have hρ := ConcreteCategory.congr_hom (ρ.comm k (k+1)) x
  change (Cochains Q.space).d k (k+1) (ρ.f k x) =
    ρ.f (k+1) ((Cochains X).d k (k+1) x) at hρ
  rw [← hρ]
  change S.f.f k (S.X₁.iCycles k z) = ρ.f k x at hz
  have hS := ConcreteCategory.congr_hom (S.f.comm k (k+1)) (S.X₁.iCycles k z)
  change (Cochains Q.space).d k (k+1) (S.f.f k (S.X₁.iCycles k z)) =
    S.f.f (k+1) (S.X₁.d k (k+1) (S.X₁.iCycles k z)) at hS
  rw [← hz, hS]
  have e := ConcreteCategory.congr_hom (S.X₁.iCycles_d k (k+1)) z
  change S.X₁.d k (k+1) (S.X₁.iCycles k z) = 0 at e
  rw [e]
  exact map_zero _

private def productStageMap (B : BasedCW.{u}) {p q : ℕ} (h : p ≤ q) :
    productStageSpace B p ⟶ productStageSpace B q :=
  TopCat.ofHom ⟨Set.inclusion (productStage_mono B h), continuous_inclusion _⟩

private theorem productRestriction_factor (B : BasedCW.{u}) {p q : ℤ} (h : p ≤ q) :
    productRestriction B q ≫ (cochains F₂).map (productStageMap B (Int.toNat_le_toNat h)).op =
      productRestriction B p := by
  rw [← Functor.map_comp, ← op_comp]
  rfl

private theorem productRestriction_zero_of_le (B : BasedCW.{u}) {p q k : ℤ}
    (h : p ≤ q) {z : (Cochains (total B)).X k}
    (hz : z ∈ carrier ((productFiltration B).piece q k)) :
    (productRestriction B p).f k z = 0 := by
  have e := ConcreteCategory.congr_hom
    (HomologicalComplex.congr_hom (productRestriction_factor B h) k) z
  change ((cochains F₂).map (productStageMap B (Int.toNat_le_toNat h)).op).f k
    ((productRestriction B q).f k z) = _ at e
  exact e.symm.trans (by
    rw [(mem_carrier_kernel _ _).mp hz, map_zero])

private theorem layerProduct_restriction_d_zero {B : BasedCW.{u}} (P : ExteriorPairing B)
    (p s n m : ℤ) (x : (pathCochains B).X n) (y : (pathCochains B).X m)
    (hx : x ∈ carrier ((skeletalFiltration (endpoint B)).piece p n))
    (hy : y ∈ carrier ((skeletalFiltration (endpoint B)).piece s m))
    (hdx : (pathCochains B).d n (n+1) x ∈
      carrier ((skeletalFiltration (endpoint B)).piece (p+1) (n+1)))
    (hdy : (pathCochains B).d m (m+1) y ∈
      carrier ((skeletalFiltration (endpoint B)).piece (s+1) (m+1))) :
    (productRestriction B (p+s+1)).f (n+m+1)
      ((Cochains (total B)).d (n+m) (n+m+1) (P.mul n m x y)) = 0 := by
  have h₁ := productRestriction_zero_of_le B (show p+s+1 ≤ (p+1)+s by omega)
    (P.filtered (p+1) (n+1) s m _ _ hdx hy)
  have h₂ := productRestriction_zero_of_le B (show p+s+1 ≤ p+(s+1) by omega)
    (P.filtered p n (s+1) (m+1) _ _ hx hdy)
  rw [P.leibniz, map_add, map_smul]
  have move {k l : ℤ} (e : k = l) (z : (Cochains (total B)).X k)
      (hz : (productRestriction B (p+s+1)).f k z = 0) :
      (productRestriction B (p+s+1)).f l
        (eqToHom (congrArg (Cochains (total B)).X e) z) = 0 := by
    subst l
    simpa using hz
  rw [move (by omega) _ h₁, move (by omega) _ h₂, smul_zero, add_zero]

private theorem stage_d_mem {B : BasedCW.{u}} {p : ℕ} {k : ℤ}
    {x : (pathCochains B).X k} {α : HCR F₂ (endpointLayer B p) k}
    (h : RepresentsOn (endpointLayer B p) (stageToTotal (endpoint B) (p+1)) k x α) :
    (pathCochains B).d k (k+1) x ∈
      carrier ((skeletalFiltration (endpoint B)).piece ((p : ℤ)+1) (k+1)) := by
  change _ ∈ carrier (kernelSubobject ((cochainRestriction (endpoint B) ((p : ℤ)+1)).f (k+1)))
  apply (mem_carrier_kernel _ _).mpr
  have e : ((p : ℤ)+1).toNat = p+1 := by omega
  unfold cochainRestriction
  rw [e]
  exact @restriction_d_zero (pathSpace B) (endpointLayer B p) _ k x α h

set_option maxHeartbeats 600000 in
/-- The filtered product restricts to a relative cocycle on the product layer. -/
theorem exists_layerProduct_representative
    (lift : CochainProductSpecs.Expected.representsOn_exists.{u})
    {B : BasedCW.{u}} (P : ExteriorPairing B) (p s a b : ℕ)
    (x : (pathCochains B).X (a : ℤ)) (y : (pathCochains B).X (b : ℤ))
    (hx : x ∈ carrier ((skeletalFiltration (endpoint B)).piece p a))
    (hy : y ∈ carrier ((skeletalFiltration (endpoint B)).piece s b))
    {α : HCR F₂ (endpointLayer B p) (a : ℤ)} {β : HCR F₂ (endpointLayer B s) (b : ℤ)}
    (hα : RepresentsOn (endpointLayer B p) (stageToTotal (endpoint B) (p+1)) a x α)
    (hβ : RepresentsOn (endpointLayer B s) (stageToTotal (endpoint B) (s+1)) b y β) :
    ∃! γ : HCR F₂ (productLayer B (p+s)) ((a+b : ℕ) : ℤ),
      RepresentsOn (productLayer B (p+s)) (productStageInclusion B (p+s+1))
        ((a+b : ℕ) : ℤ) ((by norm_cast : (a : ℤ)+b = ((a+b : ℕ) : ℤ)) ▸ P.mul a b x y) γ := by
  have hdx := stage_d_mem hα
  have hdy := stage_d_mem hβ
  have hz := productRestriction_zero_of_le B (le_refl ((p : ℤ)+s))
    (P.filtered p a s b x y hx hy)
  have hd := layerProduct_restriction_d_zero P p s a b x y hx hy hdx hdy
  let j : (productLayer B (p+s)).sub ⟶ productStageSpace B (p+s) :=
    TopCat.ofHom ⟨fun z => ⟨z.1.1, z.2⟩,
      ((productStageInclusion B (p+s+1)).hom.continuous.comp
        (productLayer B (p+s)).inclusion.hom.continuous).subtype_mk _⟩
  have hinc : (productLayer B (p+s)).inclusion ≫ productStageInclusion B (p+s+1) =
      j ≫ productStageInclusion B (p+s) := rfl
  have hdeg : (a : ℤ)+b = ((a+b : ℕ) : ℤ) := by norm_cast
  have hcast (k l : ℤ) (e : k = l) (z : (Cochains (total B)).X k)
      (hz : (productRestriction B ((p : ℤ)+s)).f k z = 0) :
      (productRestriction B ((p : ℤ)+s)).f l (e ▸ z) = 0 := by
    subst l
    exact hz
  apply lift (productLayer B (p+s)) (productStageInclusion B (p+s+1))
  · rw [hinc, op_comp, Functor.map_comp, HomologicalComplex.comp_f, ModuleCat.comp_apply]
    have he := hcast _ _ hdeg _ hz
    have et : ((p : ℤ)+s).toNat = p+s := by omega
    unfold productRestriction at he
    rw [et] at he
    rw [he, map_zero]
  · change (productRestriction B ((p : ℤ)+s+1)).f _ _ = 0
    have move (k l : ℤ) (e : k = l) (z : (Cochains (total B)).X k)
        (hh : (productRestriction B ((p : ℤ)+s+1)).f (k+1)
          ((Cochains (total B)).d k (k+1) z) = 0) :
        (productRestriction B ((p : ℤ)+s+1)).f (l+1)
          ((Cochains (total B)).d l (l+1) (e ▸ z)) = 0 := by
      subst l
      exact hh
    exact move _ _ hdeg _ hd

open FilteredInverseSpecs (AmbientChains RectangularInverse)
open RectangularStageSpecs (rectangularChains IsRectangularSimplex stageRectangle)
open P202Specs.SingularChains (Chains)

set_option backward.isDefEq.respectTransparency false in
/-- A filtered homotopy to the identity does not change the evaluation
of a relative cocycle on a relative cycle in the rectangular filtration. -/
private theorem rectangularHomotopy_eval {B : BasedCW.{u}}
    {r : AmbientChains B ⟶ AmbientChains B} (hr : RectangularInverse r)
    (p n : ℕ) (φ : (AmbientChains B).X n →ₗ[F₂] F₂)
    (x : (AmbientChains B).X n)
    (hx : x ∈ rectangularChains B (p+1) n)
    (hboundary : (AmbientChains B).d n (n-1) x ∈ rectangularChains B p (n-1))
    (hzero : ∀ z ∈ rectangularChains B p n, φ z = 0)
    (hclosed : ∀ z ∈ rectangularChains B (p+1) (n+1),
      φ ((AmbientChains B).d (n+1) n z) = 0) :
    φ (r.f n x) = φ x := by
  obtain ⟨h, hh⟩ := hr.2.2
  have hprev (m : ℕ) : (ComplexShape.down ℕ).Rel (m+1) m := rfl
  have h₁ (m : ℕ) : prevD m h.hom = h.hom m (m+1) ≫ (AmbientChains B).d (m+1) m :=
    prevD_eq _ (hprev m)
  cases n with
  | zero =>
    have he := h.comm 0
    rw [h₁, dNext_nat, (AmbientChains B).shape 0 (0-1) (by decide),
      zero_comp, zero_add, HomologicalComplex.id_f] at he
    have he' := ConcreteCategory.congr_hom he x
    change r.f 0 x =
      (AmbientChains B).d 1 0 (h.hom 0 1 x) + x at he'
    rw [he', map_add, hclosed _ (hh (p+1) 0 x hx), zero_add]
  | succ n =>
    have he := h.comm (n+1)
    rw [h₁, dNext_eq _ (hprev n), HomologicalComplex.id_f] at he
    have he' := ConcreteCategory.congr_hom he x
    change r.f (n+1) x =
      h.hom n (n+1) ((AmbientChains B).d (n+1) n x) +
        (AmbientChains B).d (n+1+1) (n+1) (h.hom (n+1) (n+1+1) x) + x at he'
    have hb : (AmbientChains B).d (n+1) n x ∈ rectangularChains B p n := by
      rw [show n+1-1 = n by omega] at hboundary
      exact hboundary
    have hz : φ (h.hom n (n+1) ((AmbientChains B).d (n+1) n x)) = 0 :=
      hzero _ (hh p n _ hb)
    rw [he', map_add, map_add, hz,
      hclosed _ (hh (p+1) (n+1) x hx), add_zero, zero_add]

open CochainProductSpecs (ExteriorCochainFormula)
open P202Specs.CupProduct (Cochain delta pullback castCochain)
open P202Specs.AlexanderWhitney (firstProjection secondProjection)
open P202Specs.SingularChains (chainMap)
open P202Specs.CohomologyPairs (ordinaryCochainsEquiv)

private theorem delta_pullback {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) (x : Cochain F₂ Y n) :
    delta F₂ X n (pullback F₂ f n x) = pullback F₂ f (n+1) (delta F₂ Y n x) := by
  apply LinearMap.ext
  intro c
  exact congrArg x
    ((ConcreteCategory.congr_hom (P202.SingularChains.chainMap_boundary F₂ F₂ f n) c).symm)

private theorem exteriorCup_delta_vanishes
    (vanishes : CochainProductSpecs.Expected.exteriorCupCochain_vanishes_on_rectangularChains.{u})
    (B : BasedCW.{u}) (p s a b : ℕ)
    (x : Cochain F₂ (pathSpace B) a) (y : Cochain F₂ (pathSpace B) b)
    (hx : pullback F₂ (stageToTotal (endpoint B) p) a x = 0)
    (hy : pullback F₂ (stageToTotal (endpoint B) s) b y = 0)
    (hdx : pullback F₂ (stageToTotal (endpoint B) (p+1)) (a+1)
      (delta F₂ (pathSpace B) a x) = 0)
    (hdy : pullback F₂ (stageToTotal (endpoint B) (s+1)) (b+1)
      (delta F₂ (pathSpace B) b y) = 0)
    {c : Chains F₂ (total B) (a+b+1)}
    (hc : c ∈ rectangularChains B (p+s+1) (a+b+1)) :
    delta F₂ (total B) (a+b) (CochainProductSpecs.exteriorCupCochain B a b x y) c = 0 := by
  unfold CochainProductSpecs.exteriorCupCochain
  rw [P202.CupProduct.cup_leibniz, delta_pullback, delta_pullback]
  change (castCochain F₂ (by omega : a+1+b = a+b+1)
      (CochainProductSpecs.exteriorCupCochain B (a+1) b (delta F₂ (pathSpace B) a x) y)) c +
    (-1 : ℤ)^a • (castCochain F₂ (by omega : a+(b+1) = a+b+1)
      (CochainProductSpecs.exteriorCupCochain B a (b+1) x (delta F₂ (pathSpace B) b y))) c = 0
  have transfer {k l i j : ℕ} (ek : k = l) (ei : i = j)
      (φ : Cochain F₂ (total B) k)
      (hφ : ∀ {t}, t ∈ rectangularChains B i k → φ t = 0)
      (c' : Chains F₂ (total B) l) (hc' : c' ∈ rectangularChains B j l) :
      castCochain F₂ ek φ c' = 0 := by
    subst l
    subst j
    exact hφ hc'
  rw [transfer (by omega) (by omega) _ (vanishes B (p+1) s (a+1) b _ _ hdx hy) c hc,
    transfer (by omega) (by omega) _ (vanishes B p (s+1) a (b+1) _ _ hx hdy) c hc,
    smul_zero, add_zero]


private theorem pullback_zero_of_filtration {B : BasedCW.{u}} (p a : ℕ)
    {x : (pathCochains B).X (a : ℤ)}
    (hx : x ∈ carrier ((skeletalFiltration (endpoint B)).piece p a)) :
    pullback F₂ (stageToTotal (endpoint B) p) a
      (ordinaryCochainsEquiv F₂ F₂ (pathSpace B) a x) = 0 := by
  have h : (cochainRestriction (endpoint B) p).f a x = 0 :=
    (mem_carrier_kernel _ _).mp hx
  have he : ((p : ℤ).toNat) = p := Int.toNat_natCast p
  unfold cochainRestriction at h
  rw [he] at h
  rw [← P202.CupProduct.ordinaryCochainsEquiv_pullback]
  change ordinaryCochainsEquiv F₂ F₂ _ a
    (((cochains F₂).map (stageToTotal (endpoint B) p).op).f a x) = 0
  rw [h, map_zero]

set_option maxHeartbeats 500000 in
private theorem pullback_delta_zero_of_represents {B : BasedCW.{u}} (p a : ℕ)
    {x : (pathCochains B).X (a : ℤ)} {α : HCR F₂ (endpointLayer B p) (a : ℤ)}
    (hx : RepresentsOn (endpointLayer B p) (stageToTotal (endpoint B) (p+1)) a x α) :
    pullback F₂ (stageToTotal (endpoint B) (p+1)) (a+1)
      (delta F₂ (pathSpace B) a (ordinaryCochainsEquiv F₂ F₂ (pathSpace B) a x)) = 0 := by
  have h := @restriction_d_zero (pathSpace B) (endpointLayer B p) _ (a : ℤ) x α hx
  have he : delta F₂ (pathSpace B) a (ordinaryCochainsEquiv F₂ F₂ (pathSpace B) a x) =
      ordinaryCochainsEquiv F₂ F₂ (pathSpace B) (a+1)
        ((pathCochains B).d (a : ℤ) ((a : ℤ)+1) x) := by
    apply LinearMap.ext
    intro c
    have e := P202.CohomologyPairs.natural_coboundary F₂ F₂ (pathSpace B) a
      (ordinaryCochainsEquiv F₂ F₂ (pathSpace B) a x) c
    rw [LinearEquiv.symm_apply_apply] at e
    exact e.symm
  rw [he, ← P202.CupProduct.ordinaryCochainsEquiv_pullback]
  change ordinaryCochainsEquiv F₂ F₂ _ (a+1)
    (((cochains F₂).map (stageToTotal (endpoint B) (p+1)).op).f ((a : ℤ)+1)
      ((pathCochains B).d (a : ℤ) ((a : ℤ)+1) x)) = 0
  exact (congrArg (ordinaryCochainsEquiv F₂ F₂ (stage (endpoint B) (p+1)) (a+1)) h).trans
    (map_zero _)

/-- In chain coordinates the filtered product evaluates like the ordinary
exterior cup on cycles modulo the preceding rectangular stage. -/
theorem layerProduct_eval_relative_chain
    (vanishes : CochainProductSpecs.Expected.exteriorCupCochain_vanishes_on_rectangularChains.{u})
    {B : BasedCW.{u}} {r : AmbientChains B ⟶ AmbientChains B} (hr : RectangularInverse r)
    {P : ExteriorPairing B} (hP : ExteriorCochainFormula r P) (p s a b : ℕ)
    (x : (pathCochains B).X (a : ℤ)) (y : (pathCochains B).X (b : ℤ))
    (hx : x ∈ carrier ((skeletalFiltration (endpoint B)).piece p a))
    (hy : y ∈ carrier ((skeletalFiltration (endpoint B)).piece s b))
    {α : HCR F₂ (endpointLayer B p) (a : ℤ)} {β : HCR F₂ (endpointLayer B s) (b : ℤ)}
    (hα : RepresentsOn (endpointLayer B p) (stageToTotal (endpoint B) (p+1)) a x α)
    (hβ : RepresentsOn (endpointLayer B s) (stageToTotal (endpoint B) (s+1)) b y β)
    (c : Chains F₂ (total B) (a+b)) (hc : c ∈ rectangularChains B (p+s+1) (a+b))
    (hboundary : (AmbientChains B).d (a+b) (a+b-1) c ∈ rectangularChains B (p+s) (a+b-1)) :
    ordinaryCochainsEquiv F₂ F₂ (total B) (a+b)
      ((by norm_cast : (a : ℤ)+b = ((a+b : ℕ) : ℤ)) ▸ P.mul a b x y) c =
      CochainProductSpecs.exteriorCupCochain B a b (ordinaryCochainsEquiv F₂ F₂ (pathSpace B) a x)
        (ordinaryCochainsEquiv F₂ F₂ (pathSpace B) b y) c := by
  rw [hP a b x y]
  let φ := CochainProductSpecs.exteriorCupCochain B a b (ordinaryCochainsEquiv F₂ F₂ (pathSpace B) a x)
    (ordinaryCochainsEquiv F₂ F₂ (pathSpace B) b y)
  change φ ((r.f (a+b)).hom c) = φ c
  refine rectangularHomotopy_eval hr (p+s) (a+b) φ c hc hboundary ?_ ?_
  · intro t ht
    exact vanishes B p s a b _ _ (pullback_zero_of_filtration p a hx)
      (pullback_zero_of_filtration s b hy) ht
  · intro t ht
    exact exteriorCup_delta_vanishes vanishes B p s a b _ _
      (pullback_zero_of_filtration p a hx) (pullback_zero_of_filtration s b hy)
      (pullback_delta_zero_of_represents p a hα) (pullback_delta_zero_of_represents s b hβ) ht


open P202Specs.SingularChains (Simplex simplexEquiv)
open scoped Simplicial

private theorem chainMap_mem_rectangular_of_simplex {B : BasedCW.{u}}
    {X : TopCat.{u}} (f : X ⟶ total B) (p n : ℕ)
    (hf : ∀ z : Simplex X n, IsRectangularSimplex B p n
      ((TopCat.toSSet.map f).app (op ⦋n⦌) z))
    (z : Chains F₂ X n) :
    (chainMap F₂ F₂ f).f n z ∈ rectangularChains B p n := by
  classical
  let g : Chains F₂ X n →ₗ[F₂] Chains F₂ (total B) n := ((chainMap F₂ F₂ f).f n).hom
  change g z ∈ rectangularChains B p n
  refine Finsupp.induction_linear z ?_ ?_ ?_
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro v w hv hw
    rw [map_add]
    exact Submodule.add_mem _ hv hw
  · intro t b
    change ((chainMap F₂ F₂ f).f n).hom (Finsupp.single t b) ∈ _
    rw [P202.SingularChains.chainMap_single]
    exact Finsupp.single_mem_supported F₂ b (hf t)

open Top03Specs.HomologyCrossProduct (unionPair)

private abbrev rectangleToTotal (B : BasedCW.{u}) (i j : ℕ) :
    (unionPair (endpointLayer B i) (endpointLayer B j)).space ⟶ total B :=
  (rectangleLayerMap B i j).map ≫ productStageInclusion B (i+j+1)

private theorem simplex_range_rectangleToTotal {B : BasedCW.{u}}
    {X : TopCat.{u}} (i j n : ℕ)
    (f : X ⟶ (unionPair (endpointLayer B i) (endpointLayer B j)).space)
    (z : Simplex X n) :
    Set.range (simplexEquiv (total B) n
      ((TopCat.toSSet.map (f ≫ rectangleToTotal B i j)).app (op ⦋n⦌) z)) ⊆
      stageRectangle (endpoint B) i j := by
  rw [P202.SingularChains.simplexEquiv_postcomp]
  rintro x ⟨t, rfl⟩
  change (f (simplexEquiv X n z t)).1.val ∈ stageSet (endpoint B) (i+1) ∧
    (f (simplexEquiv X n z t)).2.val ∈ stageSet (endpoint B) (j+1)
  exact ⟨(f (simplexEquiv X n z t)).1.property, (f (simplexEquiv X n z t)).2.property⟩

/-- Chains from a single rectangle are supported in the upper rectangular stage. -/
theorem rectangleToTotal_mem_rectangular (B : BasedCW.{u}) (i j n : ℕ)
    (z : Chains F₂ (unionPair (endpointLayer B i) (endpointLayer B j)).space n) :
    (chainMap F₂ F₂ (rectangleToTotal B i j)).f n z ∈ rectangularChains B (i+j+1) n := by
  apply chainMap_mem_rectangular_of_simplex
  intro t
  let X := (unionPair (endpointLayer B i) (endpointLayer B j)).space
  refine ⟨i, j, Nat.lt_succ_self _, ?_⟩
  simpa only [Category.id_comp] using simplex_range_rectangleToTotal i j n (𝟙 X) t

private theorem rectangle_face_mem_rectangular {B : BasedCW.{u}}
    {X : TopCat.{u}} (i j n : ℕ)
    (f : X ⟶ (unionPair (endpointLayer B i) (endpointLayer B j)).space)
    (hf : (∀ z : X, (f z).1.val ∈ stageSet (endpoint B) i) ∨
      (∀ z : X, (f z).2.val ∈ stageSet (endpoint B) j))
    (z : Chains F₂ X n) :
    (chainMap F₂ F₂ (f ≫ rectangleToTotal B i j)).f n z ∈ rectangularChains B (i+j) n := by
  apply chainMap_mem_rectangular_of_simplex
  intro t
  apply (RectangularStageSpecs.isRectangularSimplex_previous_iff
    (simplex_range_rectangleToTotal i j n f t)).mpr
  rcases hf with hl | hr
  · left
    rw [P202.SingularChains.simplexEquiv_postcomp]
    rintro x ⟨q,rfl⟩
    exact ⟨hl _, (f (simplexEquiv X n t q)).2.property⟩
  · right
    rw [P202.SingularChains.simplexEquiv_postcomp]
    rintro x ⟨q,rfl⟩
    exact ⟨(f (simplexEquiv X n t q)).1.property, hr _⟩


open Top03.Products.Expected (productSubspaces)
open P202Specs.RelativeCupProduct (sumChains)

private abbrev rectangleFaces (B : BasedCW.{u}) (i j : ℕ) :=
  productSubspaces (endpointLayer B i) (endpointLayer B j)

/-- The sum of the two face chain groups maps into the preceding rectangular stage. -/
theorem rectangle_sumChains_mem_rectangular (B : BasedCW.{u}) (i j n : ℕ)
    {z : Chains F₂ (rectangleFaces B i j).space n} (hz : z ∈ sumChains F₂ (rectangleFaces B i j) n) :
    (chainMap F₂ F₂ (rectangleToTotal B i j)).f n z ∈ rectangularChains B (i+j) n := by
  let g : Chains F₂ (rectangleFaces B i j).space n →ₗ[F₂] Chains F₂ (total B) n :=
    ((chainMap F₂ F₂ (rectangleToTotal B i j)).f n).hom
  change z ∈ (rectangularChains B (i+j) n).comap g
  have hle : sumChains F₂ (rectangleFaces B i j) n ≤ (rectangularChains B (i+j) n).comap g := by
    unfold sumChains
    refine sup_le ?_ ?_
    · rintro _ ⟨t, rfl⟩
      have h := HomologicalComplex.congr_hom
        (P202.SingularChains.chainMap_comp F₂ F₂ (rectangleFaces B i j).leftPair.inclusion
          (rectangleToTotal B i j)) n
      change g ((chainMap F₂ F₂ (rectangleFaces B i j).leftPair.inclusion).f n t) ∈
        rectangularChains B (i+j) n
      have e := ConcreteCategory.congr_hom h t
      change (chainMap F₂ F₂ ((rectangleFaces B i j).leftPair.inclusion ≫
        rectangleToTotal B i j)).f n t =
        g ((chainMap F₂ F₂ (rectangleFaces B i j).leftPair.inclusion).f n t) at e
      rw [← e]
      exact rectangle_face_mem_rectangular i j n (rectangleFaces B i j).leftPair.inclusion
        (Or.inl fun w => w.property) t
    · rintro _ ⟨t, rfl⟩
      have h := HomologicalComplex.congr_hom
        (P202.SingularChains.chainMap_comp F₂ F₂ (rectangleFaces B i j).rightPair.inclusion
          (rectangleToTotal B i j)) n
      change g ((chainMap F₂ F₂ (rectangleFaces B i j).rightPair.inclusion).f n t) ∈
        rectangularChains B (i+j) n
      have e := ConcreteCategory.congr_hom h t
      change (chainMap F₂ F₂ ((rectangleFaces B i j).rightPair.inclusion ≫
        rectangleToTotal B i j)).f n t =
        g ((chainMap F₂ F₂ (rectangleFaces B i j).rightPair.inclusion).f n t) at e
      rw [← e]
      exact rectangle_face_mem_rectangular i j n (rectangleFaces B i j).rightPair.inclusion
        (Or.inr fun w => w.property) t
  exact hle hz


open HomologicalComplex
open P202Specs.SingularChains (complex ordinaryComplex ordinaryNonnegativeIso)
open P202Specs.RelativeCupProduct (TwoSubspaces sumProjection sumQuotient sumInclusion)

set_option backward.isDefEq.respectTransparency false in
private theorem sumProjection_cycle_boundary (Q : TwoSubspaces.{u}) (n : ℕ)
    (c : Chains F₂ Q.space (n+1))
    (z : (sumQuotient F₂ Q).cycles ((n+1 : ℕ) : ℤ))
    (h : (sumProjection F₂ Q).f ((n+1 : ℕ) : ℤ)
      ((ordinaryNonnegativeIso F₂ F₂ Q.space (n+1)).inv c) =
      (sumQuotient F₂ Q).iCycles ((n+1 : ℕ) : ℤ) z) :
    (complex F₂ F₂ Q.space).d (n+1) n c ∈ sumChains F₂ Q n := by
  let S := sumQuotient F₂ Q
  let π := sumProjection F₂ Q
  let c' := (ordinaryNonnegativeIso F₂ F₂ Q.space (n+1)).inv c
  let δ := (ordinaryComplex F₂ F₂ Q.space).d ((n+1 : ℕ) : ℤ) (n : ℤ)
  have hz := ConcreteCategory.congr_hom (S.iCycles_d ((n+1 : ℕ) : ℤ) (n : ℤ)) z
  change S.d ((n+1 : ℕ) : ℤ) (n : ℤ) (S.iCycles ((n+1 : ℕ) : ℤ) z) = 0 at hz
  have hδ := ConcreteCategory.congr_hom (π.comm ((n+1 : ℕ) : ℤ) (n : ℤ)) c'
  change S.d ((n+1 : ℕ) : ℤ) (n : ℤ) (π.f ((n+1 : ℕ) : ℤ) c') =
    π.f (n : ℤ) (δ c') at hδ
  change π.f ((n+1 : ℕ) : ℤ) c' = S.iCycles ((n+1 : ℕ) : ℤ) z at h
  rw [h, hz] at hδ
  have hk := ((ShortComplex.exact_cokernel (sumInclusion F₂ Q)).map
    (eval (ModuleCat.{u} F₂) (ComplexShape.down ℤ) (n : ℤ))).moduleCat_range_eq_ker
  change ((sumInclusion F₂ Q).f (n : ℤ)).hom.range = (π.f (n : ℤ)).hom.ker at hk
  have hmem : δ c' ∈ ((sumInclusion F₂ Q).f (n : ℤ)).hom.range := by
    rw [hk]
    exact hδ.symm
  obtain ⟨y,hy⟩ := hmem
  rw [← P202.RelativeCupProduct.sumInclusion_post_range]
  refine ⟨y, ?_⟩
  have hd := ConcreteCategory.congr_hom (P202.SingularChains.ordinary_boundary F₂ F₂ Q.space n) c
  change (ordinaryNonnegativeIso F₂ F₂ Q.space n).hom (δ c') =
    (complex F₂ F₂ Q.space).d (n+1) n c at hd
  change (ordinaryNonnegativeIso F₂ F₂ Q.space n).hom
    (((sumInclusion F₂ Q).f (n : ℤ)).hom y) = _
  rw [hy, hd]


open P202Specs.SingularChains (ordinaryFunctor)
open P202Specs.RelativeSingularChains (ordinary projection relativeMap projection_map)
open P202Specs.RelativeCupProduct (sumToUnion)
open private evaluate_cycles from MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.RelativeExternalProducts

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem relativeKronecker_eval_of_chain {X : TopCat.{u}} {P : Pair.{u}}
    (i : P.space ⟶ X) (n : ℕ) (a : (Cochains X).X (n : ℤ))
    {α : HCR F₂ P (n : ℤ)} (hα : RepresentsOn P i n a α)
    (z : (ordinary F₂ F₂ P).cycles (n : ℤ)) (c : Chains F₂ P.space n)
    (hc : (projection (ordinaryFunctor F₂ F₂) P).f (n : ℤ)
        ((ordinaryNonnegativeIso F₂ F₂ P.space n).inv c) =
      (ordinary F₂ F₂ P).iCycles (n : ℤ) z) :
    relativeKronecker F₂ P n α ((ordinary F₂ F₂ P).homologyπ (n : ℤ) z) =
      ordinaryCochainsEquiv F₂ F₂ X n a ((chainMap F₂ F₂ i).f n c) := by
  obtain ⟨w, hw, rfl⟩ := hα
  change P202Specs.UniversalCoefficients.evaluation F₂ F₂ (ordinary F₂ F₂ P) n
    ((P202Specs.UniversalCoefficients.dualChain F₂ F₂ (ordinary F₂ F₂ P)).homologyπ (n : ℤ) w)
    ((ordinary F₂ F₂ P).homologyπ (n : ℤ) z) = _
  rw [evaluate_cycles]
  change (show (ordinary F₂ F₂ P).X (n : ℤ) →ₗ[F₂] F₂ from
    ((relativeCochains F₂).obj (op P)).iCycles (n : ℤ) w)
      ((ordinary F₂ F₂ P).iCycles (n : ℤ) z) = _
  rw [← hc]
  have e := congrArg (fun v : (Cochains P.space).X (n : ℤ) =>
    ordinaryCochainsEquiv F₂ F₂ P.space n v c) hw
  change _ = ordinaryCochainsEquiv F₂ F₂ P.space n
    (((cochains F₂).map i.op).f (n : ℤ) a) c at e
  exact e.trans (congrArg (fun v : Cochain F₂ P.space n => v c)
    (P202.CupProduct.ordinaryCochainsEquiv_pullback F₂ i n a))


private theorem sumCycle_chain_lift (Q : TwoSubspaces.{u}) (n : ℕ)
    (z : (sumQuotient F₂ Q).cycles (n : ℤ)) :
    ∃ c : Chains F₂ Q.space n, (sumProjection F₂ Q).f (n : ℤ)
      ((ordinaryNonnegativeIso F₂ F₂ Q.space n).inv c) =
      (sumQuotient F₂ Q).iCycles (n : ℤ) z := by
  obtain ⟨v, hv⟩ := (ModuleCat.epi_iff_surjective ((sumProjection F₂ Q).f (n : ℤ))).mp
    inferInstance ((sumQuotient F₂ Q).iCycles (n : ℤ) z)
  let e := ordinaryNonnegativeIso F₂ F₂ Q.space n
  refine ⟨e.hom v, ?_⟩
  exact (congrArg (fun w => (sumProjection F₂ Q).f (n : ℤ) w)
    (ConcreteCategory.congr_hom e.hom_inv_id v)).trans hv

set_option backward.isDefEq.respectTransparency false in
private theorem rectangle_sumCycle_chain_boundary (B : BasedCW.{u}) (i j n : ℕ)
    (c : Chains F₂ (rectangleFaces B i j).space n)
    (z : (sumQuotient F₂ (rectangleFaces B i j)).cycles (n : ℤ))
    (h : (sumProjection F₂ (rectangleFaces B i j)).f (n : ℤ)
      ((ordinaryNonnegativeIso F₂ F₂ (rectangleFaces B i j).space n).inv c) =
      (sumQuotient F₂ (rectangleFaces B i j)).iCycles (n : ℤ) z) :
    (AmbientChains B).d n (n-1) ((chainMap F₂ F₂ (rectangleToTotal B i j)).f n c) ∈
      rectangularChains B (i+j) (n-1) := by
  cases n with
  | zero =>
    rw [(AmbientChains B).shape 0 (0-1) (by decide)]
    exact (rectangularChains B (i+j) 0).zero_mem
  | succ n =>
    change (AmbientChains B).d (n+1) n
      ((chainMap F₂ F₂ (rectangleToTotal B i j)).f (n+1) c) ∈ rectangularChains B (i+j) n
    have e := ConcreteCategory.congr_hom
      (P202.SingularChains.chainMap_boundary F₂ F₂ (rectangleToTotal B i j) n) c
    change (AmbientChains B).d (n+1) n ((chainMap F₂ F₂ (rectangleToTotal B i j)).f (n+1) c) =
      (chainMap F₂ F₂ (rectangleToTotal B i j)).f n
        ((complex F₂ F₂ (rectangleFaces B i j).space).d (n+1) n c) at e
    rw [e]
    exact rectangle_sumChains_mem_rectangular B i j n (sumProjection_cycle_boundary _ n c z h)


set_option backward.isDefEq.respectTransparency false in
private theorem rectangle_sumCycle_eval {B : BasedCW.{u}} (i j n : ℕ)
    (a : (Cochains (total B)).X (n : ℤ)) {γ : HCR F₂ (productLayer B (i+j)) (n : ℤ)}
    (hγ : RepresentsOn (productLayer B (i+j)) (productStageInclusion B (i+j+1)) (n : ℤ) a γ)
    (z : (sumQuotient F₂ (rectangleFaces B i j)).cycles (n : ℤ))
    (c : Chains F₂ (rectangleFaces B i j).space n)
    (hc : (sumProjection F₂ (rectangleFaces B i j)).f (n : ℤ)
      ((ordinaryNonnegativeIso F₂ F₂ (rectangleFaces B i j).space n).inv c) =
      (sumQuotient F₂ (rectangleFaces B i j)).iCycles (n : ℤ) z) :
    relativeKronecker F₂ (productLayer B (i+j)) n γ
      (homologyMap (sumToUnion F₂ (rectangleFaces B i j) ≫
        relativeMap (ordinaryFunctor F₂ F₂) (rectangleLayerMap B i j)) (n : ℤ)
        ((sumQuotient F₂ (rectangleFaces B i j)).homologyπ (n : ℤ) z)) =
      ordinaryCochainsEquiv F₂ F₂ (total B) n a ((chainMap F₂ F₂ (rectangleToTotal B i j)).f n c) := by
  let Q := rectangleFaces B i j
  let σ := rectangleLayerMap B i j
  let f := sumToUnion F₂ Q ≫ relativeMap (ordinaryFunctor F₂ F₂) σ
  let v := cyclesMap f (n : ℤ) z
  have hv := ConcreteCategory.congr_hom (homologyπ_naturality f (n : ℤ)) z
  change homologyMap f (n : ℤ) ((sumQuotient F₂ Q).homologyπ (n : ℤ) z) =
    (ordinary F₂ F₂ (productLayer B (i+j))).homologyπ (n : ℤ) v at hv
  change relativeKronecker F₂ (productLayer B (i+j)) n γ
    (homologyMap f (n : ℤ) ((sumQuotient F₂ Q).homologyπ (n : ℤ) z)) = _
  rw [hv]
  have hπ : sumProjection F₂ Q ≫ f =
      (ordinaryFunctor F₂ F₂).map σ.map ≫ projection (ordinaryFunctor F₂ F₂) (productLayer B (i+j)) := by
    dsimp only [f]
    rw [← Category.assoc]
    have hh : sumProjection F₂ Q ≫ sumToUnion F₂ Q =
      projection (ordinaryFunctor F₂ F₂) Q.unionPair := cokernel.π_desc _ _ _
    rw [hh, projection_map]
  have hcoord := ConcreteCategory.congr_hom (congr_hom hπ (n : ℤ))
    ((ordinaryNonnegativeIso F₂ F₂ Q.space n).inv c)
  change f.f (n : ℤ) ((sumProjection F₂ Q).f (n : ℤ)
      ((ordinaryNonnegativeIso F₂ F₂ Q.space n).inv c)) =
    (projection (ordinaryFunctor F₂ F₂) (productLayer B (i+j))).f (n : ℤ)
      (((ordinaryFunctor F₂ F₂).map σ.map).f (n : ℤ)
        ((ordinaryNonnegativeIso F₂ F₂ Q.space n).inv c)) at hcoord
  have hs := ConcreteCategory.congr_hom (cyclesMap_i f (n : ℤ)) z
  change (ordinary F₂ F₂ (productLayer B (i+j))).iCycles (n : ℤ) v =
    f.f (n : ℤ) ((sumQuotient F₂ Q).iCycles (n : ℤ) z) at hs
  have hn := ConcreteCategory.congr_hom (P202.CupProduct.ordinary_chainMap_degree F₂ σ.map n) c
  change ((ordinaryFunctor F₂ F₂).map σ.map).f (n : ℤ)
    ((ordinaryNonnegativeIso F₂ F₂ Q.space n).inv c) =
    (ordinaryNonnegativeIso F₂ F₂ (productLayer B (i+j)).space n).inv
      ((chainMap F₂ F₂ σ.map).f n c) at hn
  change (sumProjection F₂ Q).f (n : ℤ)
    ((ordinaryNonnegativeIso F₂ F₂ Q.space n).inv c) = (sumQuotient F₂ Q).iCycles _ z at hc
  rw [hc, ← hs, hn] at hcoord
  rw [relativeKronecker_eval_of_chain _ n a hγ v _ hcoord.symm]
  exact congrArg (ordinaryCochainsEquiv F₂ F₂ (total B) n a)
    (ConcreteCategory.congr_hom (congr_hom (P202.SingularChains.chainMap_comp F₂ F₂ σ.map
      (productStageInclusion B (i+j+1))) n) c).symm


open P202Specs.CupProduct (cup)

private theorem pullback_comp {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (n : ℕ) (x : Cochain F₂ Z n) :
    pullback F₂ f n (pullback F₂ g n x) = pullback F₂ (f ≫ g) n x := by
  apply LinearMap.ext
  intro c
  exact congrArg x (ConcreteCategory.congr_hom
    (congr_hom (P202.SingularChains.chainMap_comp F₂ F₂ f g) n) c).symm

set_option backward.isDefEq.respectTransparency false in
private theorem exteriorCup_rectangle (B : BasedCW.{u}) (i j a b : ℕ)
    (x : Cochain F₂ (pathSpace B) a) (y : Cochain F₂ (pathSpace B) b) :
    pullback F₂ (rectangleToTotal B i j) (a+b) (CochainProductSpecs.exteriorCupCochain B a b x y) =
      cup F₂ (rectangleFaces B i j).space a b
        (pullback F₂ (firstProjection (endpointLayer B i).space (endpointLayer B j).space) a
          (pullback F₂ (stageToTotal (endpoint B) (i+1)) a x))
        (pullback F₂ (secondProjection (endpointLayer B i).space (endpointLayer B j).space) b
          (pullback F₂ (stageToTotal (endpoint B) (j+1)) b y)) := by
  unfold CochainProductSpecs.exteriorCupCochain
  rw [P202.CupProduct.cup_natural]
  rw [pullback_comp (rectangleToTotal B i j), pullback_comp (rectangleToTotal B i j)]
  let U := (endpointLayer B i).space
  let V := (endpointLayer B j).space
  have hl := @pullback_comp (rectangleFaces B i j).space U (pathSpace B)
    (firstProjection U V) (stageToTotal (endpoint B) (i+1)) a x
  have hr := @pullback_comp (rectangleFaces B i j).space V (pathSpace B)
    (secondProjection U V) (stageToTotal (endpoint B) (j+1)) b y
  exact (congrArg₂ (fun f g => P202Specs.CupProduct.cup F₂ (rectangleFaces B i j).space a b f g) hl hr).symm

private theorem pullback_stage_zero_of_le {B : BasedCW.{u}} {i p a : ℕ} (h : i ≤ p)
    {x : Cochain F₂ (pathSpace B) a}
    (hx : pullback F₂ (stageToTotal (endpoint B) p) a x = 0) :
    pullback F₂ (stageToTotal (endpoint B) i) a x = 0 := by
  have e : stageInclusion (endpoint B) h ≫ stageToTotal (endpoint B) p =
      stageToTotal (endpoint B) i := rfl
  rw [← e, ← pullback_comp, hx, map_zero]

set_option backward.isDefEq.respectTransparency false in
private theorem exteriorCup_rectangle_off_filtration (B : BasedCW.{u}) (p s i j a b : ℕ)
    (hf : i+j = p+s) (hne : i ≠ p)
    (x : Cochain F₂ (pathSpace B) a) (y : Cochain F₂ (pathSpace B) b)
    (hx : pullback F₂ (stageToTotal (endpoint B) p) a x = 0)
    (hy : pullback F₂ (stageToTotal (endpoint B) s) b y = 0) :
    pullback F₂ (rectangleToTotal B i j) (a+b) (CochainProductSpecs.exteriorCupCochain B a b x y) = 0 := by
  rw [exteriorCup_rectangle]
  rcases (show i+1 ≤ p ∨ j+1 ≤ s by omega) with h | h
  · rw [pullback_stage_zero_of_le h hx, map_zero, map_zero, LinearMap.zero_apply]
  · rw [pullback_stage_zero_of_le h hy, map_zero, map_zero]


private theorem rectangle_eval_via_sum
    (vanishes : CochainProductSpecs.Expected.exteriorCupCochain_vanishes_on_rectangularChains.{u})
    {B : BasedCW.{u}} {r : AmbientChains B ⟶ AmbientChains B} (hr : RectangularInverse r)
    {P : ExteriorPairing B} (hP : ExteriorCochainFormula r P) (p s i j a b : ℕ)
    (hf : i+j = p+s)
    (x : (pathCochains B).X (a : ℤ)) (y : (pathCochains B).X (b : ℤ))
    (hx : x ∈ carrier ((skeletalFiltration (endpoint B)).piece p a))
    (hy : y ∈ carrier ((skeletalFiltration (endpoint B)).piece s b))
    {α : HCR F₂ (endpointLayer B p) (a : ℤ)} {β : HCR F₂ (endpointLayer B s) (b : ℤ)}
    (hα : RepresentsOn (endpointLayer B p) (stageToTotal (endpoint B) (p+1)) a x α)
    (hβ : RepresentsOn (endpointLayer B s) (stageToTotal (endpoint B) (s+1)) b y β)
    {γ : HCR F₂ (productLayer B (i+j)) ((a+b : ℕ) : ℤ)}
    (hγ : RepresentsOn (productLayer B (i+j)) (productStageInclusion B (i+j+1))
      ((a+b : ℕ) : ℤ) ((by norm_cast : (a : ℤ)+b = ((a+b : ℕ) : ℤ)) ▸ P.mul a b x y) γ)
    (z : (sumQuotient F₂ (rectangleFaces B i j)).cycles ((a+b : ℕ) : ℤ))
    (c : Chains F₂ (rectangleFaces B i j).space (a+b))
    (hc : (sumProjection F₂ (rectangleFaces B i j)).f ((a+b : ℕ) : ℤ)
      ((ordinaryNonnegativeIso F₂ F₂ (rectangleFaces B i j).space (a+b)).inv c) =
      (sumQuotient F₂ (rectangleFaces B i j)).iCycles ((a+b : ℕ) : ℤ) z) :
    relativeKronecker F₂ (productLayer B (i+j)) ((a+b : ℕ) : ℤ) γ
      (homologyMap (sumToUnion F₂ (rectangleFaces B i j) ≫
        relativeMap (ordinaryFunctor F₂ F₂) (rectangleLayerMap B i j)) ((a+b : ℕ) : ℤ)
        ((sumQuotient F₂ (rectangleFaces B i j)).homologyπ ((a+b : ℕ) : ℤ) z)) =
      pullback F₂ (rectangleToTotal B i j) (a+b)
        (CochainProductSpecs.exteriorCupCochain B a b (ordinaryCochainsEquiv F₂ F₂ (pathSpace B) a x)
          (ordinaryCochainsEquiv F₂ F₂ (pathSpace B) b y)) c := by
  rw [rectangle_sumCycle_eval i j (a+b) _ hγ z c hc]
  have hc' := rectangleToTotal_mem_rectangular B i j (a+b) c
  have hb := rectangle_sumCycle_chain_boundary B i j (a+b) c z hc
  rw [hf] at hc' hb
  exact layerProduct_eval_relative_chain vanishes hr hP p s a b x y hx hy hα hβ _ hc' hb


open Top03Specs.QuotientEZ (Comparison relativeTensor)
open Top03Specs.CohomologyCrossProduct (relativeTensorCochain tensorDual lowerCochain degreeIso tensorCochain)
open Top03Specs.RelativeEZ (relativeShuffle)
open P202Specs.RelativeCupProduct (sumCochains)
open P202.RelativeCupProduct (relativeValueLinear sumValueLinear cycleOfElement)
open P202Specs.UniversalCoefficients (dualChain evaluation)
open private aw_tensorCochain_value relativeTensorCochain_cocycle
  from MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.CohomologyCrossProduct
open private shuffle_class_cast relativeTensorCycle relativeCycleClass relativeCycleClass_surjective
  relativeTensorCycle_value_cast evaluate_relative_cycle tensorCochain_single tensorCochain_single_offDiagonal
  from MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.RelativeExternalProducts

set_option backward.isDefEq.respectTransparency false in
private theorem rectangle_aw_eval {B : BasedCW.{u}} (e : Comparison.{0,u} F₂)
    (p s a b : ℕ)
    (x : (pathCochains B).X (a : ℤ)) (y : (pathCochains B).X (b : ℤ))
    (α : ((relativeCochains F₂).obj (op (endpointLayer B p))).cycles (a : ℤ))
    (β : ((relativeCochains F₂).obj (op (endpointLayer B s))).cycles (b : ℤ))
    (hα : (cochainSequence F₂ F₂ (endpointLayer B p)).f.f (a : ℤ)
      (((relativeCochains F₂).obj (op (endpointLayer B p))).iCycles (a : ℤ) α) =
      ((cochains F₂).map (stageToTotal (endpoint B) (p+1)).op).f (a : ℤ) x)
    (hβ : (cochainSequence F₂ F₂ (endpointLayer B s)).f.f (b : ℤ)
      (((relativeCochains F₂).obj (op (endpointLayer B s))).iCycles (b : ℤ) β) =
      ((cochains F₂).map (stageToTotal (endpoint B) (s+1)).op).f (b : ℤ) y)
    (z : (sumQuotient F₂ (rectangleFaces B p s)).cycles ((a+b : ℕ) : ℤ))
    (c : Chains F₂ (rectangleFaces B p s).space (a+b))
    (hc : (sumProjection F₂ (rectangleFaces B p s)).f ((a+b : ℕ) : ℤ)
      ((ordinaryNonnegativeIso F₂ F₂ (rectangleFaces B p s).space (a+b)).inv c) =
      (sumQuotient F₂ (rectangleFaces B p s)).iCycles ((a+b : ℕ) : ℤ) z) :
    pullback F₂ (rectangleToTotal B p s) (a+b)
      (CochainProductSpecs.exteriorCupCochain B a b (ordinaryCochainsEquiv F₂ F₂ (pathSpace B) a x)
        (ordinaryCochainsEquiv F₂ F₂ (pathSpace B) b y)) c =
      (show (relativeTensor F₂ (endpointLayer B p) (endpointLayer B s)).X ((a+b : ℕ) : ℤ) →ₗ[F₂] F₂ from
        relativeTensorCochain F₂ (endpointLayer B p) (endpointLayer B s) a b
          (((relativeCochains F₂).obj (op (endpointLayer B p))).iCycles _ α)
          (((relativeCochains F₂).obj (op (endpointLayer B s))).iCycles _ β))
        ((e.aw (endpointLayer B p) (endpointLayer B s)).f ((a+b : ℕ) : ℤ)
          ((sumQuotient F₂ (rectangleFaces B p s)).iCycles ((a+b : ℕ) : ℤ) z)) := by
  let U := endpointLayer B p
  let V := endpointLayer B s
  let A := ((relativeCochains F₂).obj (op U)).iCycles (a : ℤ) α
  let D := ((relativeCochains F₂).obj (op V)).iCycles (b : ℤ) β
  have hl : relativeValueLinear F₂ U a A = pullback F₂ (stageToTotal (endpoint B) (p+1)) a
      (ordinaryCochainsEquiv F₂ F₂ (pathSpace B) a x) := by
    exact (congrArg (ordinaryCochainsEquiv F₂ F₂ U.space a) hα).trans
      (P202.CupProduct.ordinaryCochainsEquiv_pullback F₂ _ a x)
  have hr : relativeValueLinear F₂ V b D = pullback F₂ (stageToTotal (endpoint B) (s+1)) b
      (ordinaryCochainsEquiv F₂ F₂ (pathSpace B) b y) := by
    exact (congrArg (ordinaryCochainsEquiv F₂ F₂ V.space b) hβ).trans
      (P202.CupProduct.ordinaryCochainsEquiv_pullback F₂ _ b y)
  rw [exteriorCup_rectangle, ← hl, ← hr, ← aw_tensorCochain_value F₂ e U V a b A D]
  change (show (relativeTensor F₂ U V).X ((a+b : ℕ) : ℤ) →ₗ[F₂] F₂ from
    relativeTensorCochain F₂ U V a b A D)
    ((e.aw U V).f ((a+b : ℕ) : ℤ) ((sumProjection F₂ (rectangleFaces B p s)).f ((a+b : ℕ) : ℤ)
      ((ordinaryNonnegativeIso F₂ F₂ (rectangleFaces B p s).space (a+b)).inv c))) = _
  rw [hc]


open P202Specs.RelativeSingularChains (nonnegative)
open Top03Specs.HomologyCrossProduct (homologyCrossProduct)
open scoped TensorProduct

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem rectangle_tensor_eval {B : BasedCW.{u}}
    (vanishes : CochainProductSpecs.Expected.exteriorCupCochain_vanishes_on_rectangularChains.{u})
    {r : AmbientChains B ⟶ AmbientChains B} (hr : RectangularInverse r)
    {P : ExteriorPairing B} (hP : ExteriorCochainFormula r P) (p s a b : ℕ)
    (x : (pathCochains B).X (a : ℤ)) (y : (pathCochains B).X (b : ℤ))
    (hx : x ∈ carrier ((skeletalFiltration (endpoint B)).piece p a))
    (hy : y ∈ carrier ((skeletalFiltration (endpoint B)).piece s b))
    (α : ((relativeCochains F₂).obj (op (endpointLayer B p))).cycles (a : ℤ))
    (β : ((relativeCochains F₂).obj (op (endpointLayer B s))).cycles (b : ℤ))
    (hα : (cochainSequence F₂ F₂ (endpointLayer B p)).f.f (a : ℤ)
      (((relativeCochains F₂).obj (op (endpointLayer B p))).iCycles (a : ℤ) α) =
      ((cochains F₂).map (stageToTotal (endpoint B) (p+1)).op).f (a : ℤ) x)
    (hβ : (cochainSequence F₂ F₂ (endpointLayer B s)).f.f (b : ℤ)
      (((relativeCochains F₂).obj (op (endpointLayer B s))).iCycles (b : ℤ) β) =
      ((cochains F₂).map (stageToTotal (endpoint B) (s+1)).op).f (b : ℤ) y)
    {γ : HCR F₂ (productLayer B (p+s)) ((a+b : ℕ) : ℤ)}
    (hγ : RepresentsOn (productLayer B (p+s)) (productStageInclusion B (p+s+1))
      ((a+b : ℕ) : ℤ) ((by norm_cast : (a : ℤ)+b = ((a+b : ℕ) : ℤ)) ▸ P.mul a b x y) γ)
    (e : Comparison.{0,u} F₂)
    (t : (relativeTensor F₂ (endpointLayer B p) (endpointLayer B s)).cycles ((a+b : ℕ) : ℤ)) :
    relativeKronecker F₂ (productLayer B (p+s)) ((a+b : ℕ) : ℤ) γ
      (homologyMap (relativeShuffle F₂ e (endpointLayer B p) (endpointLayer B s) ≫
        relativeMap (ordinaryFunctor F₂ F₂) (rectangleLayerMap B p s)) ((a+b : ℕ) : ℤ)
        ((relativeTensor F₂ (endpointLayer B p) (endpointLayer B s)).homologyπ ((a+b : ℕ) : ℤ) t)) =
      (show (relativeTensor F₂ (endpointLayer B p) (endpointLayer B s)).X ((a+b : ℕ) : ℤ) →ₗ[F₂] F₂ from
        relativeTensorCochain F₂ (endpointLayer B p) (endpointLayer B s) a b
          (((relativeCochains F₂).obj (op (endpointLayer B p))).iCycles _ α)
          (((relativeCochains F₂).obj (op (endpointLayer B s))).iCycles _ β))
        ((relativeTensor F₂ (endpointLayer B p) (endpointLayer B s)).iCycles ((a+b : ℕ) : ℤ) t) := by
  let U := endpointLayer B p
  let V := endpointLayer B s
  let T := relativeTensor F₂ U V
  let n := ((a+b : ℕ) : ℤ)
  let z := cyclesMap (e.shuffle U V) n t
  obtain ⟨c,hc⟩ := sumCycle_chain_lift (rectangleFaces B p s) (a+b) z
  have hz := ConcreteCategory.congr_hom (homologyπ_naturality (e.shuffle U V) n) t
  change homologyMap (e.shuffle U V) n (T.homologyπ n t) =
    (sumQuotient F₂ (rectangleFaces B p s)).homologyπ n z at hz
  have hα' : RepresentsOn U (stageToTotal (endpoint B) (p+1)) a x
      (((relativeCochains F₂).obj (op U)).homologyπ (a : ℤ) α) := ⟨α,hα,rfl⟩
  have hβ' : RepresentsOn V (stageToTotal (endpoint B) (s+1)) b y
      (((relativeCochains F₂).obj (op V)).homologyπ (b : ℤ) β) := ⟨β,hβ,rfl⟩
  change relativeKronecker F₂ _ n γ
    (homologyMap ((e.shuffle U V ≫ sumToUnion F₂ (rectangleFaces B p s)) ≫
      relativeMap (ordinaryFunctor F₂ F₂) (rectangleLayerMap B p s)) n (T.homologyπ n t)) = _
  rw [Category.assoc, homologyMap_comp, ModuleCat.comp_apply, hz,
    rectangle_eval_via_sum vanishes hr hP p s p s a b rfl x y hx hy hα' hβ' hγ z c hc,
    rectangle_aw_eval e p s a b x y α β hα hβ z c hc]
  let θ := relativeTensorCochain F₂ U V a b (((relativeCochains F₂).obj (op U)).iCycles _ α)
    (((relativeCochains F₂).obj (op V)).iCycles _ β)
  let η := cycleOfElement F₂ (tensorDual F₂ U V) (a+b) θ (relativeTensorCochain_cocycle F₂ U V a b α β)
  let t' := cyclesMap (e.aw U V) n z
  have hcoord := ConcreteCategory.congr_hom (cyclesMap_i (e.aw U V) n) z
  change T.iCycles n t' = (e.aw U V).f n ((sumQuotient F₂ (rectangleFaces B p s)).iCycles n z) at hcoord
  have hclass := ConcreteCategory.congr_hom (homologyπ_naturality (e.aw U V) n) z
  change homologyMap (e.aw U V) n ((sumQuotient F₂ (rectangleFaces B p s)).homologyπ n z) =
    T.homologyπ n t' at hclass
  have heq : T.homologyπ n t' = T.homologyπ n t := by
    rw [← hclass, ← hz, ← ModuleCat.comp_apply, ← homologyMap_comp,
      (e.shuffle_aw U V).homologyMap_eq, homologyMap_id]
    rfl
  have hη := P202.RelativeCupProduct.iCycles_cycleOfElement F₂ (tensorDual F₂ U V) (a+b) θ
    (relativeTensorCochain_cocycle F₂ U V a b α β)
  change (dualChain F₂ F₂ T).iCycles n η = θ at hη
  have h1 := evaluate_cycles F₂ T n η t'
  have h2 := evaluate_cycles F₂ T n η t
  rw [hη] at h1 h2
  rw [← hcoord]
  exact h1.symm.trans ((congrArg (evaluation F₂ F₂ T n ((dualChain F₂ F₂ T).homologyπ n η)) heq).trans h2)


private theorem rectangleCross_cast {B : BasedCW.{u}} (i j c d n : ℕ) (h : c+d = n)
    (v : HR F₂ (endpointLayer B i) (c : ℤ)) (w : HR F₂ (endpointLayer B j) (d : ℤ)) :
    (h ▸ rectangleCross B i j c d v w) =
      (relativeHomologyFunctor F₂ (n : ℤ)).map (rectangleLayerMap B i j)
        (h ▸ homologyCrossProduct F₂ (endpointLayer B i) (endpointLayer B j) c d (v ⊗ₜ[F₂] w)) := by
  subst n
  rfl

private theorem representsOn_productLayer_cast (B : BasedCW.{u}) {m n : ℕ} (h : m = n)
    (k : ℤ) (a : (Cochains (total B)).X k) {γ : HCR F₂ (productLayer B n) k}
    (hγ : RepresentsOn (productLayer B n) (productStageInclusion B (n+1)) k a γ) :
    RepresentsOn (productLayer B m) (productStageInclusion B (m+1)) k a (h.symm ▸ γ) := by
  subst m
  exact hγ

private theorem relativeKronecker_cast {B : BasedCW.{u}} {l l' m n : ℕ}
    (hf : l = l') (hk : m = n)
    (γ : HCR F₂ (productLayer B l') (n : ℤ)) (v : HR F₂ (productLayer B l) (m : ℤ)) :
    relativeKronecker F₂ (productLayer B l) (m : ℤ) (hf.symm ▸ hk.symm ▸ γ) v =
      relativeKronecker F₂ (productLayer B l) (n : ℤ) (hf.symm ▸ γ) (hk ▸ v) := by
  subst l'
  subst n
  rfl

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem inducesLayerProduct_conditional
    (lift : CochainProductSpecs.Expected.representsOn_exists.{u})
    (vanishes : CochainProductSpecs.Expected.exteriorCupCochain_vanishes_on_rectangularChains.{u}) :
    LayerProductSpecs.Expected.inducesLayerProduct.{u} := by
  intro B r P hr hP p s a b x y hx hy α β hα hβ
  obtain ⟨γ,hγ,_⟩ := exists_layerProduct_representative lift P p s a b x y hx hy hα hβ
  obtain ⟨e⟩ := Top03.Products.quotientEZ_exists.{0,u} F₂
  let U := endpointLayer B p
  let V := endpointLayer B s
  let n := a+b
  obtain ⟨α₀,hα₀,rfl⟩ := hα
  obtain ⟨β₀,hβ₀,rfl⟩ := hβ
  have hα' : RepresentsOn U (stageToTotal (endpoint B) (p+1)) a x
      (((relativeCochains F₂).obj (op U)).homologyπ (a : ℤ) α₀) := ⟨α₀,hα₀,rfl⟩
  have hβ' : RepresentsOn V (stageToTotal (endpoint B) (s+1)) b y
      (((relativeCochains F₂).obj (op V)).homologyπ (b : ℤ) β₀) := ⟨β₀,hβ₀,rfl⟩
  have shuffle := shuffle_class_cast F₂ Top03.Products.homologyCrossProduct_represents e
  refine ⟨γ, hγ, ?_, ?_⟩
  · intro v w
    obtain ⟨v₀,rfl⟩ := relativeCycleClass_surjective F₂ U a v
    obtain ⟨w₀,rfl⟩ := relativeCycleClass_surjective F₂ V b w
    change relativeKronecker F₂ _ (n : ℤ) γ
      (homologyMap (relativeMap (ordinaryFunctor F₂ F₂) (rectangleLayerMap B p s)) (n : ℤ)
        (homologyCrossProduct F₂ U V a b (relativeCycleClass F₂ U a v₀ ⊗ₜ[F₂]
          relativeCycleClass F₂ V b w₀))) = _
    have hshuffle : homologyCrossProduct F₂ U V a b
        (relativeCycleClass F₂ U a v₀ ⊗ₜ[F₂] relativeCycleClass F₂ V b w₀) =
      homologyMap (relativeShuffle F₂ e U V) (n : ℤ)
        ((relativeTensor F₂ U V).homologyπ (n : ℤ) (relativeTensorCycle F₂ U V a b v₀ w₀)) :=
      shuffle U V a b n rfl v₀ w₀
    rw [hshuffle, ← ModuleCat.comp_apply, ← homologyMap_comp,
      rectangle_tensor_eval vanishes hr hP p s a b x y hx hy α₀ β₀ hα₀ hβ₀ hγ]
    have el := evaluate_relative_cycle F₂ U a α₀ v₀
    have er := evaluate_relative_cycle F₂ V b β₀ w₀
    change relativeKronecker F₂ (endpointLayer B p) (a : ℤ)
      (((relativeCochains F₂).obj (op (endpointLayer B p))).homologyπ (a : ℤ) α₀)
      (relativeCycleClass F₂ U a v₀) = _ at el
    change relativeKronecker F₂ (endpointLayer B s) (b : ℤ)
      (((relativeCochains F₂).obj (op (endpointLayer B s))).homologyπ (b : ℤ) β₀)
      (relativeCycleClass F₂ V b w₀) = _ at er
    rw [el, er]
    change tensorCochain F₂ (nonnegative F₂ F₂ U) (nonnegative F₂ F₂ V) a b n rfl _ _
      ((degreeIso F₂ (Top03Specs.TensorQuotient.relativeTotal F₂ U V) n).hom
        ((relativeTensor F₂ U V).iCycles (n : ℤ) (relativeTensorCycle F₂ U V a b v₀ w₀))) = _
    rw [relativeTensorCycle_value_cast F₂ U V a b n rfl v₀ w₀]
    exact tensorCochain_single F₂ _ _ a b _ _ _ _
  · intro i j c d hf hk hne v w
    rw [relativeKronecker_cast hf hk γ (rectangleCross B i j c d v w)]
    rw [rectangleCross_cast i j c d n hk]
    let U' := endpointLayer B i
    let V' := endpointLayer B j
    obtain ⟨v₀,rfl⟩ := relativeCycleClass_surjective F₂ U' c v
    obtain ⟨w₀,rfl⟩ := relativeCycleClass_surjective F₂ V' d w
    change relativeKronecker F₂ _ (n : ℤ) _ (homologyMap
      (relativeMap (ordinaryFunctor F₂ F₂) (rectangleLayerMap B i j)) (n : ℤ)
        (show HR F₂ (unionPair U' V') ((a+b : ℕ) : ℤ) from
          hk ▸ homologyCrossProduct F₂ U' V' c d (relativeCycleClass F₂ U' c v₀ ⊗ₜ[F₂]
            relativeCycleClass F₂ V' d w₀))) = 0
    rw [shuffle U' V' c d n hk v₀ w₀, ← ModuleCat.comp_apply, ← homologyMap_comp]
    by_cases hi : i = p
    · subst i
      have hj : j = s := by omega
      subst j
      have hc : c ≠ a := hne.resolve_left (fun h => h rfl)
      rw [rectangle_tensor_eval vanishes hr hP p s a b x y hx hy α₀ β₀ hα₀ hβ₀ hγ]
      change tensorCochain F₂ (nonnegative F₂ F₂ U) (nonnegative F₂ F₂ V) a b n rfl _ _
        ((degreeIso F₂ (Top03Specs.TensorQuotient.relativeTotal F₂ U V) n).hom
          ((relativeTensor F₂ U V).iCycles ((a+b : ℕ) : ℤ)
            (hk ▸ relativeTensorCycle F₂ U V c d v₀ w₀))) = 0
      rw [relativeTensorCycle_value_cast F₂ U V c d n hk v₀ w₀]
      exact tensorCochain_single_offDiagonal F₂ _ _ a b c d hk (fun h => hc (congrArg Prod.fst h)) _ _ _ _
    · let t : (relativeTensor F₂ U' V').cycles ((a+b : ℕ) : ℤ) := hk ▸ relativeTensorCycle F₂ U' V' c d v₀ w₀
      let z := cyclesMap (e.shuffle U' V') (n : ℤ) t
      obtain ⟨q,hq⟩ := sumCycle_chain_lift (rectangleFaces B i j) n z
      have hclass := ConcreteCategory.congr_hom (homologyπ_naturality (e.shuffle U' V') (n : ℤ)) t
      change homologyMap (e.shuffle U' V') (n : ℤ) ((relativeTensor F₂ U' V').homologyπ (n : ℤ) t) =
        (sumQuotient F₂ (rectangleFaces B i j)).homologyπ (n : ℤ) z at hclass
      have hγ' := representsOn_productLayer_cast B hf _ _ hγ
      change relativeKronecker F₂ _ (n : ℤ) _ (homologyMap
        ((e.shuffle U' V' ≫ sumToUnion F₂ (rectangleFaces B i j)) ≫
          relativeMap (ordinaryFunctor F₂ F₂) (rectangleLayerMap B i j)) (n : ℤ)
          ((relativeTensor F₂ U' V').homologyπ (n : ℤ) t)) = 0
      rw [Category.assoc, homologyMap_comp, ModuleCat.comp_apply, hclass,
        rectangle_eval_via_sum vanishes hr hP p s i j a b hf x y hx hy hα' hβ' hγ' z q hq,
        exteriorCup_rectangle_off_filtration B p s i j a b hf hi _ _
          (pullback_zero_of_filtration p a hx) (pullback_zero_of_filtration s b hy)]
      rfl

end JointGeometry.PathSerre.ExternalProduct

universe v8_closure_2ecaaddf0ff9a717_u0
theorem _root_.«JointGeometry».«PathSerre».«ExternalProduct».«inducesLayerProduct» : _root_.«JointGeometry».«PathSerre».«LayerProductSpecs».«Expected».«inducesLayerProduct».{v8_closure_2ecaaddf0ff9a717_u0} :=
  @_root_.«JointGeometry».«PathSerre».«ExternalProduct».«inducesLayerProduct_conditional».{v8_closure_2ecaaddf0ff9a717_u0} (@_root_.«JointGeometry».«PathSerre».«ExternalProduct».«representsOn_exists».{v8_closure_2ecaaddf0ff9a717_u0}) (@_root_.«JointGeometry».«PathSerre».«ExternalProduct».«exteriorCupCochain_vanishes_on_rectangularChains».{v8_closure_2ecaaddf0ff9a717_u0})
