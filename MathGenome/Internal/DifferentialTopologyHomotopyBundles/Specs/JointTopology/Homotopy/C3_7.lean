import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCellularCover
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HSingLocalCover
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Cellular

noncomputable section
open CategoryTheory P202.Cellular P202Specs.Topology
open P202Specs.RelativeSingularChains (relativeHomologyFunctor projection)
open P202Specs.SingularChains (chainFunctor)
open Top03Specs.LocalSystem (transport fiber)
open JointTopology.LocalSystems hiding transport
open JointTopology.CellQuotients JointTopology.CellChains JointTopology.CellComparison
open Classical
open scoped TensorProduct DirectSum
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace JointTopology.Homotopy.C3_7
open HCover.Spec HCellularCover
universe u v w
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [CWStructure X] [CWStructure Y] {A : Subcomplex X} {B : Subcomplex Y}
  {x : X} {y : Y} [CWStructure (Total x)] [CWStructure (Total y)]
  (D : Lifted A x) (L : integral.{v,u} X)

abbrev C (n : ℕ) := group D.sub ℤ ℤ n

def equivariant (n : ℕ) : Submodule ℤ (C D n →ₗ[ℤ] fiber L x) where
  carrier := {f | ∀ g c, f (leftC D.act g n c) = (transport L (pathClass g)).symm (f c)}
  zero_mem' := fun _ _ => (map_zero _).symm
  add_mem' := by
    intro f k hf hk g c
    simp only [LinearMap.add_apply, hf g c, hk g c, map_add]
  smul_mem' := by
    intro r f hf g c
    change r • f (leftC D.act g n c) = (transport L (pathClass g)).symm (r • f c)
    rw [hf g c, map_zsmul]

def balance (n : ℕ) : Submodule ℤ (fiber L x ⊗[ℤ] C D n) :=
  Submodule.span ℤ {z | ∃ (g : Pi1 X x) (m : fiber L x) (c : C D n),
    m ⊗ₜ[ℤ] (show C D n from leftC D.act g n c) - (transport L (pathClass g) m) ⊗ₜ[ℤ] c = z}

abbrev T (n : ℕ) := (fiber L x ⊗[ℤ] C D n) ⧸ balance D L n
abbrev pureCell (n : ℕ) (m : fiber L x) (c : C D n) : T D L n :=
  (balance D L n).mkQ (m ⊗ₜ[ℤ] c)

abbrev proj (n : ℕ) := (projection (chainFunctor ℤ ℤ) (total D.sub)).f n

/-- The two comparisons, including their values on the cover before passage to homology. -/
structure Model where
  p : Comparison D.act
  M : Top03Specs.UniversalCoverChainModel.Models.{u,v} x
  R : HSingLocalCover.Relative (P := total A) M L
  cell : ChainComplex (ModuleCat.{max u v} ℤ) ℕ
  dual : CochainComplex (ModuleCat.{max u v} ℤ) ℕ
  sing : ChainComplex (ModuleCat.{max u v} ℤ) ℕ
  co : CochainComplex (ModuleCat.{max u v} ℤ) ℕ
  t : ∀ n, cell.X n ≃ₗ[ℤ] T D L n
  h : ∀ n, dual.X n ≃ₗ[ℤ] ↥(equivariant D L n)
  s : ∀ n, sing.X n ≃ₗ[ℤ] RelativeChain (total A) L n
  z : ∀ n, co.X n ≃ₗ[ℤ] RelativeCochain (total A) L n
  dt : ∀ n m c, t n (cell.d (n+1) n ((t (n+1)).symm (pureCell D L (n+1) m c))) =
    pureCell D L n m (CellChains.boundary D.sub ℤ ℤ n c)
  dh : ∀ n f c, (h (n+1) (dual.d n (n+1) f)).val c =
    (h n f).val (CellChains.boundary D.sub ℤ ℤ n c)
  ds : ∀ n c, s n (sing.d (n+1) n c) = relativeBoundary (total A) L n (s (n+1) c)
  dz : ∀ n f, z (n+1) (co.d n (n+1) f) = relativeCoboundary (total A) L n (z n f)
  tensor : HomotopyEquiv cell sing
  hom : HomotopyEquiv co dual
  eval : ∀ n f c a, p.e.hom.f n c = proj D n a →
    (h n (hom.hom.f n f)).val c = (R.cochains n (z n f)).val a
  pushPure : ∀ n m c a, p.e.hom.f n c = proj D n a →
    s n (tensor.hom.f n ((t n).symm (pureCell D L n m c))) =
      R.chains n (HSingLocalCover.dotTensor (P := total A) M L m a)

def comparison : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CWStructure X] [ConnectedSpace X]
    (A : Subcomplex X) (x : X) (L : integral.{v,u} X),
    (∃ _ : CWStructure (Total x), Nonempty (Lifted A x)) ∧
    ∀ [CWStructure (Total x)] (D : Lifted A x), ∃ W : Model D L,
      ∀ n, IsIso (HomologicalComplex.homologyMap W.tensor.hom n) ∧
        IsIso (HomologicalComplex.homologyMap W.hom.hom n)

def incidence : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CWStructure X] {A : Subcomplex X}
    {x : X} [CWStructure (Total x)] (D : Lifted A x)
    (L : integral.{v,u} X) (o : ∀ n, Orientation.{u} n),
    ∃ b : ∀ n, Module.Basis (Index D.sub n) ℤ (C D n),
    (∀ n c, b n c = (relativeHomologyFunctor ℤ ℤ (n : ℤ)).map
      (diskMap D.sub n c) (o n 1)) ∧
    ∀ n (c : Index D.sub (n+1)),
      let d := CellChains.boundary D.sub ℤ ℤ n (b (n+1) c)
      let ref := fun i => b n (D.label n (((D.label n).symm i).1,1))
      let loop := fun i => pathClass ((D.label n).symm i).2
      (∀ f : equivariant D L n, f.val d =
        ((b n).repr d).sum fun i k => k • (transport L (loop i)).symm (f.val (ref i))) ∧
      ∀ m, pureCell D L n m d = ((b n).repr d).sum fun i k =>
        k • pureCell D L n (transport L (loop i) m) (ref i)

open P202Specs.Topology.SubgroupCover (mkClass)
def naturality : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [CWStructure X] [CWStructure Y] [ConnectedSpace X] [ConnectedSpace Y]
    {A : Subcomplex X} {B : Subcomplex Y} {x : X} {y : Y}
    [CWStructure (Total x)] [CWStructure (Total y)]
    {D : Lifted A x} {E : Lifted B y} {L : integral.{v,u} X} {K : integral.{v,u} Y}
    (W : Model D L) (U : Model E K) (f : CellularMap X Y)
    (hf : Set.MapsTo f.map A.carrier B.carrier),
    let F := onTotal A B f hf
    ∃ (a : CellularMap (Total x) (Total y)) (ha : Set.MapsTo a.map D.sub.carrier E.sub.carrier)
      (p : PathClass y (f.map x)),
      (∀ q, π y (a.map q) = f.map (π x q)) ∧
      a.map (mkClass ⊥ (Path.Homotopic.Quotient.refl x)) = mkClass ⊥ p ∧
      (∀ η : L ⟶ pullback F.map K, ∃ (g : W.cell ⟶ U.cell) (k : W.sing ⟶ U.sing),
        (∀ n m c, U.t n (g.f n ((W.t n).symm (pureCell D L n m c))) =
          pureCell E K n ((transport K p).symm (η.app ⟨x⟩ m)) (layerPush D.sub E.sub a ha n c)) ∧
        (∀ n c, U.s n (k.f n c) = relativePush F η n (W.s n c)) ∧
        Nonempty (_root_.Homotopy (W.tensor.hom ≫ k) (g ≫ U.tensor.hom))) ∧
      ∀ η : pullback F.map K ⟶ L, ∃ (g : U.dual ⟶ W.dual) (k : U.co ⟶ W.co),
        (∀ n z c, (W.h n (g.f n z)).val c =
          η.app ⟨x⟩ (transport K p ((U.h n z).val (layerPush D.sub E.sub a ha n c)))) ∧
        (∀ n z, W.z n (k.f n z) = relativePull F η n (U.z n z)) ∧
        Nonempty (_root_.Homotopy (U.hom.hom ≫ g) (k ≫ W.hom.hom))

/-- Arbitrarily many components, including the empty family. -/
def components : Prop :=
  ∀ {ι : Type w} {X : ι → Type u} [∀ i, TopologicalSpace (X i)]
    [∀ i, CWStructure (X i)] {A : ∀ i, Subcomplex (X i)} {x : ∀ i, X i}
    [∀ i, CWStructure (Total (x i))] {D : ∀ i, Lifted (A i) (x i)}
    {L : ∀ i, integral.{v,u} (X i)} (W : ∀ i, Model (D i) (L i)) (n : ℕ),
    let H := fun i => ↥((W i).cell.homology n)
    let S := fun i => ↥((W i).sing.homology n)
    (∃ e : (⨁ i, H i) ≃+ (⨁ i, S i), ∀ i c, e (DirectSum.of H i c) =
      DirectSum.of S i (HomologicalComplex.homologyMap (W i).tensor.hom n c)) ∧
    ∃ e : (∀ i, (W i).co.homology n) ≃+ (∀ i, (W i).dual.homology n),
      ∀ z i, e z i = HomologicalComplex.homologyMap (W i).hom.hom n (z i)
end JointTopology.Homotopy.C3_7
