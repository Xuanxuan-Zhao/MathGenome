import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HLayerMap
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HFiberSystem
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCellApprox
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C3_7
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.LocalHomology

noncomputable section
open CategoryTheory HomologicalComplex P202.Cellular Opposite
open P202Specs.RelativeSingularChains (Pair)
open JointTopology.LocalSystems JointTopology.LocalHomology JointTopology.Compare
open JointTopology.CellChains
universe u v
namespace JointTopology.Homotopy.HFilteredNatural
open HCG HCG.Spec HReplacements.Spec C4_2.Spec HLayerMap HFiberSystem.Spec
open HCover.Spec HCellularCover C3_7
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open JointTopology.CellComparison P202Specs.Topology
open P202Specs.Topology.SubgroupCover (mkClass)

section
variable {E B T Y : Type u} [TopologicalSpace E] [TopologicalSpace B]
  [TopologicalSpace T] [TopologicalSpace Y] (s : C(E,B)) (t : C(T,Y))

def HA (U : Moves s) (A : Type v) [AddCommGroup A] (q : ℕ) :=
  Action (fun b => (H A q).obj (TopCat.of (hofib s b)))
    (fun g => (H A q).map (TopCat.ofHom (U g)))
def DA (U : Moves s) (A : Type v) [AddCommGroup A] (q : ℕ) :=
  Action (fun b => (D A q).obj (op (TopCat.of (hofib s b))))
    (fun g => (D A q).map (TopCat.ofHom (U g.symm)).op)

def fiberType : Prop :=
  ∀ {E B T Y : Type u} [TopologicalSpace E] [TopologicalSpace B]
    [TopologicalSpace T] [TopologicalSpace Y] (s : C(E,B)) (t : C(T,Y))
    (e : C(E,T)) (b c : C(B,Y)) (w : ∀ x, t (e x) = b (s x)) (J : b.Homotopy c)
    (U : Moves s) (V : Moves t), Correct s U → Correct t V →
    ∀ (A : Type v) [AddCommGroup A] (q : ℕ)
      (h : HA s U A q) (k : HA t V A q) (d : DA s U A q) (l : DA t V A q),
    ∃ (F : ∀ x, C(hofib s x,hofib t (b x)))
      (a : system h ⟶ pullback (TopCat.ofHom b) (system k))
      (z : pullback (TopCat.ofHom b) (system l) ⟶ system d),
      (∀ x y, F x y = image s t e b w y) ∧
      ∀ x, a.app ⟨x⟩ = (H A q).map (TopCat.ofHom (F x)) ∧
        z.app ⟨x⟩ = (D A q).map (TopCat.ofHom (F x)).op ∧
        (a ≫ (homotopyIso (f := TopCat.ofHom b) (g := TopCat.ofHom c) J (system k)).hom).app ⟨x⟩ =
          (H A q).map (TopCat.ofHom ((V (J.evalAt x)).comp (F x))) ∧
        ((homotopyIso (f := TopCat.ofHom b) (g := TopCat.ofHom c) J (system l)).inv ≫ z).app ⟨x⟩ =
          (D A q).map (TopCat.ofHom ((V (J.evalAt x)).comp (F x))).op

def filteredType : Prop :=
  ∀ {E B T Y : Type u} [TopologicalSpace E] [TopologicalSpace B]
    [TopologicalSpace T] [TopologicalSpace Y] [Generated T] [Generated Y]
    [CWStructure B] [CWStructure Y] (s : C(E,B)) (t : C(T,Y))
    (e : C(E,T)) (b : C(B,Y)) (w : ∀ x, t (e x) = b (s x)),
    (∃ c : CellularMap B Y, b.Homotopic c.map) ∧
    ∀ (c : CellularMap B Y) (J : b.Homotopy c.map),
    ∃ F G : C(mappingPath s,mappingPath t),
      Over s t b F ∧ Over s t c.map G ∧ F.Homotopic G ∧
      (∀ n, Set.MapsTo G (pathProj s ⁻¹' skeletonLT B n) (pathProj t ⁻¹' skeletonLT Y n)) ∧
      ∀ x (y : hofib s x), F (forgetK y).val = (forgetK (image s t e b w y)).val ∧
        G (forgetK y).val = (forgetK (move t (J.evalAt x) (image s t e b w y))).val
end

section
variable (r : pairsType.{0,v,u}) {P Q R : Pair.{u}} {L : integral.{v,u} P.space}
  {K : integral.{v,u} Q.space} {N : integral.{v,u} R.space} (n : ℕ)
  {X Y Z : ModuleCat.{max u v} ℤ}

def pushH (i : X ≅ (chains r P L).homology n) (j : Y ≅ (chains r Q K).homology n)
    (f : P ⟶ Q) (a : L ⟶ pullback f.map K) :=
  i.hom ≫ homologyMap (cov r f a) n ≫ j.inv

def pullH (i : (cochains r P L).homology n ≅ X) (j : (cochains r Q K).homology n ≅ Y)
    (f : P ⟶ Q) (a : pullback f.map K ⟶ L) :=
  j.inv ≫ homologyMap (contra r f a) n ≫ i.hom

def lawsType : Prop :=
  ∀ (r : pairsType.{0,v,u}) {P Q R : Pair.{u}} {L : integral.{v,u} P.space}
    {K : integral.{v,u} Q.space} {N : integral.{v,u} R.space} (n : ℕ)
    {X Y Z : ModuleCat.{max u v} ℤ} (f : P ⟶ Q) (g : Q ⟶ R),
  (∀ (i : X ≅ (chains r P L).homology n) (j : Y ≅ (chains r Q K).homology n)
     (k : Z ≅ (chains r R N).homology n) (a : L ⟶ pullback f.map K) (b : K ⟶ pullback g.map N),
    pushH r n i j f a ≫ pushH r n j k g b = pushH r n i k (f ≫ g)
      (a ≫ Functor.whiskerLeft (FundamentalGroupoid.map f.map.hom) b ≫ (compIso f.map g.map N).hom)) ∧
  (∀ (i : (cochains r P L).homology n ≅ X) (j : (cochains r Q K).homology n ≅ Y)
     (k : (cochains r R N).homology n ≅ Z) (a : pullback f.map K ⟶ L) (b : pullback g.map N ⟶ K),
    pullH r n j k g b ≫ pullH r n i j f a = pullH r n i k (f ≫ g)
      ((compIso f.map g.map N).inv ≫ Functor.whiskerLeft (FundamentalGroupoid.map f.map.hom) b ≫ a))

def prismType : Prop :=
  ∀ (r : pairsType.{0,v,u}) {P Q : Pair.{u}} {L : integral.{v,u} P.space}
    {K : integral.{v,u} Q.space} (n : ℕ) {X Y : ModuleCat.{max u v} ℤ}
    (f g : P ⟶ Q) (J : f.map.hom.Homotopy g.map.hom),
    (∀ t (x : P.subspace), J (t,x.val) ∈ Q.subspace) →
  (∀ (i : X ≅ (chains r P L).homology n) (j : Y ≅ (chains r Q K).homology n)
     (a : L ⟶ pullback f.map K),
    pushH r n i j g (a ≫ (homotopyIso J K).hom) = pushH r n i j f a) ∧
  (∀ (i : (cochains r P L).homology n ≅ X) (j : (cochains r Q K).homology n ≅ Y)
     (a : pullback f.map K ⟶ L),
    pullH r n i j g ((homotopyIso J K).inv ≫ a) = pullH r n i j f a)
end

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [CWStructure X] [CWStructure Y] {A : Subcomplex X} {B : Subcomplex Y}
  {x : X} {y : Y} [CWStructure (Total x)] [CWStructure (Total y)]
  {S : Lifted A x} {T : Lifted B y} {L : integral.{v,u} X} {K : integral.{v,u} Y}
  (r : pairsType.{0,v,u}) (W : Model S L)

structure Chart where
  s : W.sing ≅ chains r (total A) L
  z : W.co ≅ cochains r (total A) L
  readS : ∀ n c, s.hom.f n c = W.s n c
  readZ : ∀ n c, z.hom.f n c = W.z n c

def forward (I : Chart r W) (n : ℕ) : W.cell.homology n ≅ (chains r (total A) L).homology n :=
  W.tensor.toHomologyIso n ≪≫ (homologyFunctor _ _ n).mapIso I.s

def backward (I : Chart r W) (n : ℕ) : (cochains r (total A) L).homology n ≅ W.dual.homology n :=
  (homologyFunctor _ _ n).mapIso I.z.symm ≪≫ W.hom.toHomologyIso n

def chartType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CWStructure X] {A : Subcomplex X}
    {x : X} [CWStructure (Total x)] {S : Lifted A x} {L : integral.{v,u} X}
    (r : pairsType.{0,v,u}) (W : Model S L), Nonempty (Chart r W)

/-- Applied separately to each component, with any fixed choices of the two models.
The original map f need only be continuous. -/
def agreementType : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [CWStructure X] [CWStructure Y] [ConnectedSpace X] [ConnectedSpace Y]
    {A : Subcomplex X} {B : Subcomplex Y} {x : X} {y : Y}
    [CWStructure (Total x)] [CWStructure (Total y)]
    {S : Lifted A x} {T : Lifted B y} {L : integral.{v,u} X} {K : integral.{v,u} Y}
    (r : pairsType.{0,v,u}) (W : Model S L) (U : Model T K)
    (I : Chart r W) (O : Chart r U)
    (f : total A ⟶ total B) (c : CellularMap X Y) (hc : Set.MapsTo c.map A.carrier B.carrier)
    (J : f.map.hom.Homotopy c.map), (∀ t (z : A.carrier), J (t,z.val) ∈ B.carrier) →
    let F := onTotal A B c hc
    let e := homotopyIso (f := f.map) (g := F.map) J K
    ∃ (a : CellularMap (Total x) (Total y)) (ha : Set.MapsTo a.map S.sub.carrier T.sub.carrier)
      (p : PathClass y (c.map x)),
      (∀ q, π y (a.map q) = c.map (π x q)) ∧
      a.map (mkClass ⊥ (Path.Homotopic.Quotient.refl x)) = mkClass ⊥ p ∧
      (∀ η : L ⟶ pullback f.map K, ∃ g : W.cell ⟶ U.cell,
        (∀ n m z, U.t n (g.f n ((W.t n).symm (pureCell S L n m z))) =
          pureCell T K n ((Top03Specs.LocalSystem.transport K p).symm ((η ≫ e.hom).app ⟨x⟩ m))
            (layerPush S.sub T.sub a ha n z)) ∧
        ∀ n, homologyMap g n = pushH r n (forward r W I n) (forward r U O n) f η) ∧
      ∀ η : pullback f.map K ⟶ L, ∃ g : U.dual ⟶ W.dual,
        (∀ n z d, (W.h n (g.f n z)).val d =
          (e.inv ≫ η).app ⟨x⟩ (Top03Specs.LocalSystem.transport K p
            ((U.h n z).val (layerPush S.sub T.sub a ha n d)))) ∧
        ∀ n, homologyMap g n = pullH r n (backward r W I n) (backward r U O n) f η
end JointTopology.Homotopy.HFilteredNatural
