import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Duality.CapProducts
import Mathlib.Algebra.Ring.NegOnePow

/-! Signed complementary grading and the ordinary integral cap cochain map. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open P202Specs.SingularChains P202Specs.CohomologyPairs

namespace Top03Specs.CapCochain

universe u

abbrev IntegralChains := ChainComplex (ModuleCat.{u} ℤ) ℤ
abbrev IntegralCochains := CochainComplex (ModuleCat.{u} ℤ) ℤ

/-- The degree `p` group is `C_{n-p}`, with differential `(-1)^(p+1) ∂`. -/
def regraded (n : ℤ) (C : IntegralChains.{u}) : IntegralCochains.{u} where
  X p := C.X (n-p)
  d p q := ((p+1 : ℤ).negOnePow : ℤ) • C.d (n-p) (n-q)
  shape p q h := by
    rw [C.shape (n-p) (n-q) (by
      change ¬ (n-q)+1 = n-p
      change ¬ p+1 = q at h
      omega), smul_zero]
  d_comp_d' p q r _ _ := by
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, C.d_comp_d, smul_zero, smul_zero]

/-- Regrading sends a chain map to its unchanged complementary components. -/
def regrading (n : ℤ) : IntegralChains.{u} ⥤ IntegralCochains.{u} where
  obj := regraded n
  map {C D} f :=
    { f := fun p => f.f (n-p)
      comm' := by
        intro p q _
        change f.f (n-p) ≫ (((p+1 : ℤ).negOnePow : ℤ) • D.d (n-p) (n-q)) =
          (((p+1 : ℤ).negOnePow : ℤ) • C.d (n-p) (n-q)) ≫ f.f (n-q)
        rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, f.comm] }
  map_id _ := Hom.ext rfl
  map_comp _ _ := Hom.ext rfl

instance (n : ℤ) : (regrading.{u} n).PreservesZeroMorphisms where
  map_zero _ _ := Hom.ext rfl

/-- Each evaluated sequence is the original sequence in the complementary degree. -/
def regrading_shortExact_type : Prop :=
  ∀ (n : ℤ) (S : ShortComplex IntegralChains.{u}),
    (∀ k, (S.map (eval (ModuleCat.{u} ℤ) (ComplexShape.down ℤ) k)).ShortExact) →
    ∀ p, ((S.map (regrading n)).map
      (eval (ModuleCat.{u} ℤ) (ComplexShape.up ℤ) p)).ShortExact

private def signIso (p : ℤ) (V : ModuleCat.{u} ℤ) : V ≅ V :=
  p.negOnePow • Iso.refl V

private def adjacentIso (n : ℤ) (C : IntegralChains.{u}) (p : ℤ) :
    (regraded n C).sc' (p-1) p (p+1) ≅ C.sc' (n-(p-1)) (n-p) (n-(p+1)) :=
  ShortComplex.isoMk
    (signIso (p-1+1) (C.X (n-(p-1)))) (Iso.refl _)
    (signIso (p+1) (C.X (n-(p+1)))).symm
    (by
      change (((p-1+1 : ℤ).negOnePow : ℤ) • 𝟙 _) ≫ C.d (n-(p-1)) (n-p) =
        (((p-1+1 : ℤ).negOnePow : ℤ) • C.d (n-(p-1)) (n-p)) ≫ 𝟙 _
      rw [Preadditive.zsmul_comp, Category.id_comp, Category.comp_id])
    (by
      change 𝟙 _ ≫ C.d (n-p) (n-(p+1)) =
        (((p+1 : ℤ).negOnePow : ℤ) • C.d (n-p) (n-(p+1))) ≫
          ((((p+1 : ℤ).negOnePow⁻¹ : ℤˣ) : ℤ) • 𝟙 _)
      rw [Category.id_comp, Preadditive.comp_zsmul, Preadditive.zsmul_comp,
        Category.comp_id, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul])

/-- The three-term homology complexes are isomorphic by the identity at their
middle object and invertible scalings at their outer objects. -/
def homologyShortComplexIso (n : ℤ) (C : IntegralChains.{u}) (p : ℤ) :
    (regraded n C).sc p ≅ C.sc (n-p) :=
  (regraded n C).isoSc' (p-1) p (p+1)
    ((ComplexShape.up ℤ).prev_eq' (show p-1+1=p by omega))
    ((ComplexShape.up ℤ).next_eq' (show p+1=p+1 by rfl)) ≪≫
  adjacentIso n C p ≪≫
  (C.isoSc' (n-(p-1)) (n-p) (n-(p+1))
    ((ComplexShape.down ℤ).prev_eq' (show n-p+1=n-(p-1) by omega))
    ((ComplexShape.down ℤ).next_eq' (show n-(p+1)+1=n-p by omega))).symm

/-- Cohomology in degree (p) identifies with ordinary homology in degree (n-p). -/
def regradedHomologyIso (n : ℤ) (C : IntegralChains.{u}) (p : ℤ) :
    (regraded n C).homology p ≅ C.homology (n-p) :=
  ShortComplex.homologyMapIso (homologyShortComplexIso n C p)

/-- The comparison takes the class of a regraded cycle to the class of
the same representative chain. -/
def regradedHomologyIso_represents_type : Prop :=
  ∀ (n : ℤ) (C : IntegralChains.{u}) (p : ℤ) (a : (regraded n C).cycles p),
    ∃ b : C.cycles (n-p),
      C.iCycles (n-p) b = (regraded n C).iCycles p a ∧
      (regradedHomologyIso n C p).hom ((regraded n C).homologyπ p a) = C.homologyπ (n-p) b

abbrev ChainsOf (X : TopCat.{u}) : IntegralChains.{u} := ordinaryComplex ℤ ℤ X
abbrev CochainsOf (X : TopCat.{u}) : IntegralCochains.{u} := ordinaryCochains ℤ ℤ X

/-- Cap with a fixed chain on the full cochain module of each degree.
Negative cochain degrees have zero components. -/
def capComponent (X : TopCat.{u}) (n : ℤ) (z : (ChainsOf X).X n) (p : ℤ) :
    (CochainsOf X).X p ⟶ (regraded n (ChainsOf X)).X p :=
  match p with
  | .ofNat k => ModuleCat.ofHom
      (LinearMap.applyₗ (R := ℤ) z ∘ₗ P202Specs.CapProducts.cap ℤ X k n ∘ₗ
        (ordinaryCochainsEquiv ℤ ℤ X k).toLinearMap)
  | .negSucc _ => 0

/-- The components satisfy the cochain-map equation whenever the chain is a cycle. -/
def capComponent_comm_type : Prop :=
  ∀ (X : TopCat.{u}) (n : ℤ) (z : (ChainsOf X).cycles n) (p q : ℤ),
    (ComplexShape.up ℤ).Rel p q →
    capComponent X n ((ChainsOf X).iCycles n z) p ≫ (regraded n (ChainsOf X)).d p q =
      (CochainsOf X).d p q ≫ capComponent X n ((ChainsOf X).iCycles n z) q

/-- The map specified by its cap components. The component equation is proved
in the implementation, so the first branch applies for every cycle. -/
def capCochainMap (X : TopCat.{u}) (n : ℤ) (z : (ChainsOf X).cycles n) :
    CochainsOf X ⟶ regraded n (ChainsOf X) := by
  classical
  let f := capComponent X n ((ChainsOf X).iCycles n z)
  exact if hf : ∀ p q, (ComplexShape.up ℤ).Rel p q →
      f p ≫ (regraded n (ChainsOf X)).d p q = (CochainsOf X).d p q ≫ f q then
    { f := f, comm' := hf }
  else 0

def capCochainMap_f_type : Prop :=
  ∀ (X : TopCat.{u}) (n : ℤ) (z : (ChainsOf X).cycles n) (p : ℤ),
    (capCochainMap X n z).f p = capComponent X n ((ChainsOf X).iCycles n z) p

def cochains_negative_type : Prop :=
  ∀ (X : TopCat.{u}) (p : ℤ), p < 0 → IsZero ((CochainsOf X).X p)

def capCochainMap_zero_above_type : Prop :=
  ∀ (X : TopCat.{u}) (n : ℤ) (z : (ChainsOf X).cycles n) (p : ℤ),
    n < p → (capCochainMap X n z).f p = 0

/-- The map on ordinary cohomology with target ordinary homology. -/
def capHomologyMap (X : TopCat.{u}) (n : ℤ) (z : (ChainsOf X).cycles n) (p : ℤ) :
    (CochainsOf X).homology p ⟶ (ChainsOf X).homology (n-p) :=
  homologyMap (capCochainMap X n z) p ≫ (regradedHomologyIso n (ChainsOf X) p).hom

/-- In every nonnegative cochain degree the cohomology map sends a class to
the class of the actual front-back cap of its cocycle with the given cycle. -/
def capHomologyMap_represents_type : Prop :=
  ∀ (X : TopCat.{u}) (n : ℤ) (z : (ChainsOf X).cycles n) (p : ℕ)
    (a : (CochainsOf X).cycles (p : ℤ)),
    ∃ b : (ChainsOf X).cycles (n-(p : ℤ)),
      (ChainsOf X).iCycles (n-(p : ℤ)) b =
        P202Specs.CapProducts.cap ℤ X p n
          (P202Specs.CupProduct.cocycleValue ℤ X p a) ((ChainsOf X).iCycles n z) ∧
      capHomologyMap X n z p ((CochainsOf X).homologyπ p a) =
        (ChainsOf X).homologyπ (n-(p : ℤ)) b

def regraded_type := ℤ → IntegralChains.{u} → IntegralCochains.{u}

def regrading_type := ℤ → (IntegralChains.{u} ⥤ IntegralCochains.{u})

def regradedHomologyIso_type :=
  ∀ (n : ℤ) (C : IntegralChains.{u}) (p : ℤ),
    (regraded n C).homology p ≅ C.homology (n-p)

def capCochainMap_type :=
  ∀ (X : TopCat.{u}) (n : ℤ), (ChainsOf X).cycles n → (CochainsOf X ⟶ regraded n (ChainsOf X))

def capHomologyMap_type :=
  ∀ (X : TopCat.{u}) (n : ℤ) (_ : (ChainsOf X).cycles n) (p : ℤ),
    (CochainsOf X).homology p ⟶ (ChainsOf X).homology (n-p)

end Top03Specs.CapCochain
