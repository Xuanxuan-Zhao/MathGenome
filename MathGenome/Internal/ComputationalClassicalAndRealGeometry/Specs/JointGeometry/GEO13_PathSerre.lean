import Mathlib.Algebra.Field.ZMod
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PathLayers
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_FilteredPages

/-! The mod-two cohomological spectral sequence of the based path fibration. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open AdvancedHomologicalAlgebra
open AdvancedHomologicalAlgebra.FiniteFiltrationConvergence
open AdvancedHomologicalAlgebra.MultiplicativePages (carrier reindex)
open scoped TensorProduct

universe u

namespace JointGeometry.PathSerre.Specs

open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.EMSpaces.Specs (F₂ HasHomotopyGroups)
open JointGeometry.Homology.Specs
open JointGeometry.PathLayers.Specs
open JointGeometry.FilteredPages.Specs (FilteredPairing PagePairing object)
open P202Specs.ChainLES (DegreewiseShortExact)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev Cochains (X : TopCat.{u}) := (cochains F₂).obj (op X)

variable {B : BasedCW.{u}} {X : TopCat.{u}}

/-- Restriction of the actual singular cochains to the inverse image of the
`(p-1)`-skeleton. For nonpositive p the target is the empty stage. -/
abbrev cochainRestriction (f : X ⟶ B.space) (p : ℤ) :
    Cochains X ⟶ Cochains (stage f p.toNat) :=
  (cochains F₂).map (stageToTotal f p.toNat).op

/-- The skeletal filtration on cochains, specified by the kernel of restriction. -/
def IsSkeletal (f : X ⟶ B.space) (F : Filtration (Cochains X)) : Prop :=
  ∀ p k, F.piece p k = kernelSubobject ((cochainRestriction f p).f k)

abbrev pathCochains (B : BasedCW.{u}) := Cochains (pathSpace B)

/-- The E₁ identification is induced by restricting a relative cochain to
the next skeleton. The inclusions on both sides have the same absolute
restriction on this skeleton. -/
structure LayerComparison (f : X ⟶ B.space) (F : Filtration (Cochains X)) where
  iso : ∀ p : ℕ, F.graded p ≅ (relativeCochains F₂).obj (op (layer f p))
  restriction : ∀ p : ℕ,
    F.projection p ≫ (iso p).hom ≫
      (P202Specs.CohomologyPairs.cochainSequence F₂ F₂ (layer f p)).f =
    F.inclusion p ≫ cochainRestriction f ((p + 1 : ℕ) : ℤ)

variable {F : Filtration (pathCochains B)}

/-- First-quadrant support of the actual pages starting at E₁. -/
def FirstQuadrant (D : F03Specs.PageData F) : Prop :=
  ∀ r p k : ℤ, 1 ≤ r → (p < 0 ∨ k < p) → IsZero (object D r p k)

/-- The ordinary cup products on the base and the loop fiber identify the
product on the second page with the graded tensor product over F₂. -/
structure SecondPage (D : F03Specs.PageData F) (P : FilteredPairing F F F)
    (M : PagePairing P D D D) where
  iso : ∀ p q : ℕ, (HC F₂ B.space p ⊗[F₂] HC F₂ (fiber B) q) ≃ₗ[F₂]
    object D 2 p ((p + q : ℕ) : ℤ)
  product : ∀ (p q s t : ℕ) (a : HC F₂ B.space p) (b : HC F₂ (fiber B) q)
      (c : HC F₂ B.space s) (d : HC F₂ (fiber B) t),
    reindex (object D 2) (by norm_cast : (p : ℤ) + s = ((p+s : ℕ) : ℤ))
      (by push_cast; omega : ((p+q : ℕ) : ℤ) + ((s+t : ℕ) : ℤ) =
        (((p+s)+(q+t) : ℕ) : ℤ))
      (M.mul 2 (by omega) p ((p+q : ℕ) : ℤ) s ((s+t : ℕ) : ℤ)
        (iso p q (a ⊗ₜ[F₂] b)) (iso s t (c ⊗ₜ[F₂] d))) =
    iso (p+s) (q+t) (cup F₂ B.space p s a c ⊗ₜ[F₂] cup F₂ (fiber B) q t b d)

/-- The tensor identification uses the geometric cell coordinates. A closed
base cochain in step p supplies its cellular coefficient on every p-disk.
Multiplying those coefficients by the chosen fiber class gives the E₁ cycle
whose class is the prescribed simple tensor in E₂. -/
def SecondPageNormalized (D : F03Specs.PageData F) (C : PageCohomology.Data F D)
    (L : LayerComparison (endpoint B) F)
    (P : FilteredPairing F F F) (M : PagePairing P D D D) (E : SecondPage D P M) : Prop :=
  ∃ (G : Filtration (Cochains B.space)) (L₀ : LayerComparison (𝟙 B.space) G)
    (g : ∀ p : ℕ, HR F₂ (disk p) p)
    (l : ∀ (p : ℕ) (i : Cell B p), diskProduct B p ⟶ layer (endpoint B) p),
    IsSkeletal (𝟙 B.space) G ∧
    (∀ p, g p ≠ 0) ∧
    (∀ p i, IsDiskLift B p i (l p i)) ∧
    ∀ (p q : ℕ) (a : (G.step p).cycles (p : ℤ)) (b : HC F₂ (fiber B) q),
      let totalDegree := ((p + q : ℕ) : ℤ)
      let S := PageCohomology.shortComplex F D 1 (by omega)
        ((p : ℤ) - 1) (totalDegree - 1)
      let baseClass := (HomologicalComplex.homologyMap (G.inclusion p) p)
        ((G.step p).homologyπ p a)
      let baseLayer := (HomologicalComplex.homologyMap (G.projection p ≫ (L₀.iso p).hom) p)
        ((G.step p).homologyπ p a)
      ∃ z : S.cycles,
        (C.nextIso 1 (by omega) ((p : ℤ) - 1) (totalDegree - 1)).inv (S.homologyπ z) =
          reindex (object D 2) (by omega) (by omega) (E.iso p q (baseClass ⊗ₜ[F₂] b)) ∧
        ∀ (i : Cell B p) (w : H F₂ (fiber B) q),
          let x := reindex (object D 1) (by omega) (by omega) (S.iCycles z)
          let x₁ := ((C.firstIso p totalDegree) ≪≫
            (HomologicalComplex.homologyFunctor _ _ totalDegree).mapIso (L.iso p)).hom x
          layerEval (layer (endpoint B) p) totalDegree x₁
              (cellProbe B p q (g p) (l p i) w) =
            layerEval (layer (𝟙 B.space) p) p baseLayer
              ((relativeHomologyFunctor F₂ p).map (characteristic B p i) (g p)) *
                fiberEval B q b w

/-- The same product passes to cohomology at each successive page. -/
structure SuccessiveProducts (D : F03Specs.PageData F) (C : PageCohomology.Data F D)
    (P : FilteredPairing F F F) (M : PagePairing P D D D) : Prop where
  compatible : ∀ (r : ℤ) (hr : 1 ≤ r) (p k s l : ℤ)
    (x : (PageCohomology.shortComplex F D r (by omega) p k).cycles)
    (y : (PageCohomology.shortComplex F D r (by omega) s l).cycles),
    let h := (show 0 ≤ r by omega)
    let S := PageCohomology.shortComplex F D r h (p+s+r) (k+l+1)
    let T := PageCohomology.shortComplex F D r h p k
    let U := PageCohomology.shortComplex F D r h s l
    ∃ z : S.cycles,
      HEq (S.iCycles z) (M.mul r h (p+r) (k+1) (s+r) (l+1) (T.iCycles x) (U.iCycles y)) ∧
      (C.nextIso r h (p+s+r) (k+l+1)).inv (S.homologyπ z) =
        reindex (object D (r+1)) (by omega) (by omega)
          (M.mul (r+1) (by omega) (p+r) (k+1) (s+r) (l+1)
            ((C.nextIso r h p k).inv (T.homologyπ x))
            ((C.nextIso r h s l).inv (U.homologyπ y)))

/-- The cochain pairing induces the ordinary cup product on total cohomology. -/
def InducesCup (P : FilteredPairing F F F) : Prop :=
  ∀ (k l : ℕ) (x : (pathCochains B).cycles (k : ℤ))
      (y : (pathCochains B).cycles (l : ℤ)),
    ∃ z : (pathCochains B).cycles ((k+l : ℕ) : ℤ),
      HEq ((pathCochains B).iCycles _ z)
        (P.mul k l ((pathCochains B).iCycles _ x) ((pathCochains B).iCycles _ y)) ∧
      (pathCochains B).homologyπ _ z =
        cup F₂ (pathSpace B) k l ((pathCochains B).homologyπ _ x)
          ((pathCochains B).homologyπ _ y)

/-- From page two onward the product is associative and graded commutative.
Over F₂ the commutativity sign is trivial. -/
def PageAlgebra (D : F03Specs.PageData F) (P : FilteredPairing F F F)
    (M : PagePairing P D D D) : Prop :=
  ∀ (r : ℤ) (hr : 2 ≤ r),
    (∀ p k s l t j (x : object D r p k) (y : object D r s l) (z : object D r t j),
      HEq (M.mul r (by omega) (p+s) (k+l) t j (M.mul r (by omega) p k s l x y) z)
        (M.mul r (by omega) p k (s+t) (l+j) x (M.mul r (by omega) s l t j y z))) ∧
    (∀ p k s l (x : object D r p k) (y : object D r s l),
      HEq (M.mul r (by omega) p k s l x y) (M.mul r (by omega) s l p k y x))

abbrev pointSpace := TopCat.of (ULift.{u} PUnit.{1})

def collapse (X : TopCat.{u}) : X ⟶ pointSpace.{u} :=
  TopCat.ofHom ⟨fun _ => ⟨PUnit.unit⟩, continuous_const⟩

/-- Convergence identifies the actual eventual pages with the associated graded
of the kernel-of-restriction filtration on total cohomology. The stable
bidegree (0,0) comes from the point and all others vanish. -/
structure Abutment (D : F03Specs.PageData F) : Prop where
  imageFiltration : ∀ p k, cohomologyPiece F p k = kernelSubobject
    (restrictTotal (endpoint B) k p.toNat)
  stabilization : ∀ k : ℤ, ∃ R : ℤ, 1 ≤ R ∧ ∀ r, R ≤ r → ∀ p,
    Nonempty (LimitIso F D r p k) ∧ ∀ hr, D.differential r hr p k = 0
  point : ∀ k : ℤ, IsIso ((cohomologyFunctor F₂ k).map (collapse (pathSpace B)).op)
  unitPiece : Nonempty (gradedCohomology F 0 0 ≅ ModuleCat.of F₂ (ULift.{u} F₂))
  zeroPieces : ∀ p k, (p ≠ 0 ∨ k ≠ 0) → IsZero (gradedCohomology F p k)

namespace Expected

/-- The actual skeletal cochain filtration with the canonical successive pages,
first differential, convergence and the multiplicative tensor description of E₂. -/
def spectralSequence : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (B : BasedCW.{u}), HasHomotopyGroups (n + 1) B →
    (∀ q : ℕ, FiniteDimensional F₂ (HC F₂ (fiber B) q)) →
    ∃ (F : Filtration (pathCochains B)) (D : F03Specs.PageData F)
      (C : PageCohomology.Data F D) (L : LayerComparison (endpoint B) F)
      (h : ∀ p : ℕ, DegreewiseShortExact (tripleCochains (endpoint B) p))
      (P : FilteredPairing F F F) (M : PagePairing P D D D),
      IsSkeletal (endpoint B) F ∧
      (∀ (p q : ℕ) (x : object D 1 p ((p+q : ℕ) : ℤ)),
        let i := fun (p : ℕ) (k : ℤ) =>
          (C.firstIso p k) ≪≫ (HomologicalComplex.homologyFunctor _ _ k).mapIso (L.iso p)
        (i (p+1) (((p+1)+q : ℕ) : ℤ)).hom
          (reindex (object D 1) (by norm_cast) (by push_cast; omega)
            (D.differential 1 (by omega) p ((p+q : ℕ) : ℤ) x)) =
          layerCoboundary (endpoint B) p q (h p) ((i p ((p+q : ℕ) : ℤ)).hom x)) ∧
      FirstQuadrant D ∧ (∃ E : SecondPage D P M, SecondPageNormalized D C L P M E) ∧
      SuccessiveProducts D C P M ∧ InducesCup P ∧ PageAlgebra D P M ∧ Abutment D

end Expected
end JointGeometry.PathSerre.Specs
