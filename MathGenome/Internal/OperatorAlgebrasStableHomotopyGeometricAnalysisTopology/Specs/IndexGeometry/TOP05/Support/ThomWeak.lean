import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomFunctor

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointTopology.Bundles.Grass Topology
open scoped unitInterval
namespace IndexGeometry.TOP05.ThomWeakSpec
open ThomFunctorSpec BottSpaceSpec ThomLevels

def invariance : Prop := ∀ {B : BU} (M : Realization B), M.Invariance

/-- Applies also to a homotopy as a single compact probe. The deformation
fixes the basepoint and only removes parameters from the support. -/
def compactComparison : Prop :=
  ∀ {B : BU} (P : Base B) (A : Utower) (r : ℕ),
    ∃ H : C(I × level P A r, level P A r),
      (∀ z, H (0,z) = z) ∧ (∀ t, H (t,(level P A r).point) = (level P A r).point) ∧
      (∀ t x y h, ∃ y' h', H (t,mk P A r x y h) = mk P A r x y' h') ∧
      ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] (g : C(X,level P A r)),
        ∃ K : Set P.X, IsCompact K ∧
          (∀ z, H (1,g z) = (level P A r).point ∨
            ∃ x ∈ K, ∃ y h, H (1,g z) = mk P A r x y h) ∧
          ∃ n, ∀ m, n ≤ m → ∃ l : C(K,Plane ℂ m ⊤), ∀ x, B.tower.inc m (l x) = P.f x.val

/-- Transfer from a closed filtration (e.g. finite mapping telescopes)
to a sequence compared by stagewise equivalences in the stable category. -/
def cylinderReduction : Prop :=
  ∀ {B : BU} (M : Realization B) [Preadditive H]
    (D : TelescopeSpec.J.{0} ⥤ ConvenientSpectrum.{0})
    (c : Cocone D) (P : TelescopeSpec.J.{0} → Base B) (Q : Base B)
    (j : ∀ i, Over (P i) Q) (s : ∀ i, Over (P i) (P (TelescopeSpec.next i)))
    (e : ∀ i, D.obj i ≅ (M.obj (P i)).E) (z : c.pt ≅ (M.obj Q).E),
    (∀ i, D.map (TelescopeSpec.step i) ≫ (e _).hom = (e i).hom ≫ M.map (s i)) →
    (∀ i, c.ι.app i ≫ z.hom = (e i).hom ≫ M.map (j i)) →
    (∀ i x, (j _).g ((s i).g x) = (j i).g x) →
    (∀ i, IsClosedEmbedding (j i).g) →
    (∀ x, ∃ i, x ∈ Set.range (j i).g) →
    (∀ U : Set Q.X, (∀ i, IsClosed ((j i).g ⁻¹' U)) → IsClosed U) →
    ∀ (F : TelescopeSpec.J.{0} ⥤ H) (a : ∀ i, F.obj i ≅ L.obj (D.obj i)),
      (∀ i, F.map (TelescopeSpec.step i) ≫ (a _).hom =
        (a i).hom ≫ L.map (D.map (TelescopeSpec.step i))) →
      ∃ d : Cocone F, TelescopeSpec.Tel F d ∧ ∃ t : d.pt ≅ M.T Q,
        ∀ i, d.ι.app i ≫ t.hom = (a i).hom ≫ L.map (c.ι.app i) ≫ L.map z.hom

open JointTopology.Homotopy
open TelescopeSpec (step)

/-- In the mapping telescope application P consists of finite telescopes,
R of the original terms, and k includes the last term. The comparison of
successive terms only needs to commute up to homotopy over BU. -/
def weakUnion : Prop := ∀ {B : BU} (M : Realization B) [Preadditive H]
    (P R : TelescopeSpec.J.{0} → Base B) (Q W : Base B)
    (j : ∀ i, ThomFunctorSpec.Over (P i) Q)
    (s : ∀ i, ThomFunctorSpec.Over (P i) (P (TelescopeSpec.next i)))
    (r : ∀ i, ThomFunctorSpec.Over (R i) (R (TelescopeSpec.next i)))
    (k : ∀ i, ThomFunctorSpec.Over (R i) (P i)) (w : ThomFunctorSpec.Over Q W)
    (_comm : ∀ i x, (j _).g ((s i).g x) = (j i).g x)
    (_closed : ∀ i, IsClosedEmbedding (j i).g)
    (_cover : ∀ x, ∃ i, x ∈ Set.range (j i).g)
    (_final : ∀ U : Set Q.X, (∀ i, IsClosed ((j i).g ⁻¹' U)) → IsClosed U)
    (_hk : ∀ i, HPi.Spec.weakEquivalence (k i).g)
    (_hw : HPi.Spec.weakEquivalence w.g)
    (_ht : ∀ i, ∃ h : ((r i).thenMap (k _)).g.Homotopy ((k i).thenMap (s i)).g,
      ∀ t x, (P (TelescopeSpec.next i)).f (h (t,x)) = (R i).f x),
    ∃ (F : TelescopeSpec.J.{0} ⥤ H) (c : Cocone F)
      (a : ∀ i, F.obj i ≅ M.T (R i)) (z : c.pt ≅ M.T W),
      TelescopeSpec.Tel F c ∧
      (∀ i, F.map (step i) ≫ (a _).hom = (a i).hom ≫ M.arrow (r i)) ∧
      ∀ i, c.ι.app i ≫ z.hom = (a i).hom ≫ M.arrow (((k i).thenMap (j i)).thenMap w)

end IndexGeometry.TOP05.ThomWeakSpec
