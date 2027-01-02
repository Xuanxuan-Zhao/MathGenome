import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SeamComparisons

namespace IndexGeometry.TOP08.SeamCapDefectSpec
open SeamTopSpec SimpleMaps KernelSpec Preferred KernelGeneratorsSpec TubeSpec
open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open NormalSpec NormalMapSpec CoreSpec TubeSpec.Conclusion
open P202.Cellular DeckSpec JointTopology.Homotopy P202Specs.Topology
open KTheoryFoundations.EquivariantPrismChainsSpec HRel.Spec C1_2.Spec
open KTheoryFoundations.RelativeObstructionStages
open P202Specs.RelativeSingularChains P202Specs.SingularChains CategoryTheory
open DualCells KernelDualitySpec
open scoped Classical
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

open scoped MonoidAlgebra

def AbsoluteTable {W Y : TopCat.{0}} [CWStructure W] [CWStructure Y]
    {b : Y} {F : C(W,Y)} {O : Subcomplex W} {ω : Orientations} {u : Choices F b O}
    [CWStructure (DeckSpec.Space F b)] {M : Frame F b O ω u}
    {B Z : Chains (Pi1 Y b)} {n : ℕ} (r : Enumeration M B)
    (w : ZChain (DeckSpec.Space F b) n) (p : SmoothPDSpec.Dual n B Z)
    (L₀ : ∀ j : ℤ, Z.V j →ₗ[ℤ[Pi1 Y b]] B.V j) : Prop :=
  ∀ i j : ℕ, j ≤ 1 → ∀ (e : i+j=n) t l',
    L₀ j (Pi.single (p.index i j (by omega) t) 1) l' =
      w.sum fun z g => g • (DeckSpec.bar
        (readFace (X := W) (Y := Y) r i (front e z) t) *
        readFace (X := W) (Y := Y) r j (back e z) l')

def existsAbsoluteTable : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [CWStructure Y] [ConnectedSpace Y]
    [Finite (Σ n, Cell Y n)] {X : TopCat.{0}} {ξ : Oriented X} {k m : ℕ},
    2 ≤ k → 0 < m →
    ∀ (A Q : Subcomplex Y) (z : FundamentalClass A.carrier (2*k+1)),
    SmoothPDSpec.simplePair A _ z → Disjoint Q.carrier A.carrier →
    Q.carrier ⊆ skeleton Y 0 →
    ∀ (P : Representative (2*k+1) ξ) (a : Fin m → Tube P.M (k+1) (k+1))
      (v : Fin m → Y), Function.Injective v → Q.carrier = Set.range v →
    Function.Injective (fun u : Fin m × Face (k+1) (k+1) => attach (a u.1) u.2) →
    ∀ (g h : C(P.M,Y)), (∀ i x, g (attach (a i) x) = v i) →
    PDSpec.pairDegreeOne (X := space P.M) (Y := TopCat.of Y) (TopCat.ofHom g) P.z z →
    ∀ J : g.Homotopy h, (∀ t i x, J (t,attach (a i) x) = g (attach (a i) x)) →
    (∀ t x, x ∈ bd P.M → J (t,x) ∈ A.carrier) →
    ∀ T : SimpleSpec.SmoothPair P.M (bd P.M), letI := T.cw
    Finite (Σ n, Cell P.M n) →
    ∀ (U S V : Subcomplex P.M), U.carrier = unionTubes a → S.carrier = seam a →
    V.carrier = exterior a →
    ∀ (b : Y) (ω : Orientations) (s B R L D : Arrow (Pi1 Y b))
      (γ : Bases P.M b s) (δ : Bases P.M b B) (ρ : Bases P.M b R)
      (ε : Bases P.M b L) (σ : Bases P.M b D)
      (q : Diagram s B R) (l : Diagram L R D),
    Restriction ω h S Q γ → ExteriorMap ω h V ∅ ∅ δ →
    ExteriorMap ω h V S.carrier Q.carrier ρ → Restriction ω h T.sub A ε →
    ExteriorMap ω h V (S.carrier ∪ T.sub.carrier) (Q.carrier ∪ A.carrier) σ →
    TubeSpec.Conclusion.Compatible q γ δ ρ → TubeSpec.Conclusion.Compatible l ε ρ σ →
    ∀ (r : Seq s.ker B.ker R.ker) (j : Seq L.ker R.ker D.ker),
    Induced q r → Induced l j → torsion j.quot 0 →
    (∀ i : ℤ, i ≤ k → Subsingleton (homology D.ker i)) →
    (∀ i : ℤ, i < k → Subsingleton (homology B.ker i)) →
    ∀ (c : Product s.ker k m) (idx : Fin m ≃ Fin (s.dst.r 0)),
    Geometric a S ω h γ c v idx →
  letI := subcomplexCWStructure V
  let n := 2*k+1
  let F := h.comp (TubeSpec.Conclusion.inclusion V)
  ∀ (O K : Subcomplex V), O.carrier = ∅ →
    K.carrier = (TubeSpec.Conclusion.inclusion V) ⁻¹' (S.carrier ∪ T.sub.carrier) →
    ∀ (x : PDSpec.cycles (X := TopCat.of V) K.carrier n)
      (w : ZChain (DeckSpec.Space F b) n) (u : Choices F b O) (v₀ : Choices F b K)
      (cw : CWStructure (DeckSpec.Space F b)) (M : Frame F b O ω u)
      (C : Frame F b K ω v₀) (r₀ : Enumeration M B.src) (d : Enumeration C D.src)
      (Z : Chains (Pi1 Y b)) (p : SmoothPDSpec.Dual n B.src Z) (cap : SimpleMaps.Map Z D.src),
      CutExteriorClassSpec.Restricts P U V K x →
      SmoothPDSpec.push (⟨projection F b, continuous_fst.comp continuous_subtype_val⟩ :
        C(DeckSpec.Space F b,V)) n w = x.val →
      (∀ i j z, δ.1 i j z = ((characteristic V i (r₀.index i j).val z).val,
        ((u i (r₀.index i j)).val z).val.2)) →
      (∀ i j z, σ.1 i j z = ((characteristic V i (d.index i j).val z).val,
        ((v₀ i (d.index i j)).val z).val.2)) →
      torsion cap 0 →
      (∀ i j (e : i+j=n) t l',
        cap.app j (Pi.single (p.index i j (by omega) t) 1) l' =
          w.sum fun z g => g • (DeckSpec.bar
            (readFace (X := TopCat.of V) (Y := TopCat.of Y) r₀ i (front e z) t) *
            readFace (X := TopCat.of V) (Y := TopCat.of Y) d j (back e z) l')) →
      ∃ (L₀ : ∀ j : ℤ, Z.V j →ₗ[ℤ[Pi1 Y b]] B.src.V j),
        AbsoluteTable (W := TopCat.of V) (Y := TopCat.of Y) r₀ w p L₀

open SeamComparisonsSpec

-- Adapted unpacked with the exterior witnesses fixed by the prefix.
def statement : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [CWStructure Y] [ConnectedSpace Y]
    [Finite (Σ n, Cell Y n)] {X : TopCat.{0}} {ξ : Oriented X} {k m : ℕ},
    2 ≤ k → 0 < m →
    ∀ (A Q : Subcomplex Y) (z : FundamentalClass A.carrier (2*k+1)),
    SmoothPDSpec.simplePair A _ z → Disjoint Q.carrier A.carrier →
    Q.carrier ⊆ skeleton Y 0 →
    ∀ (P : Representative (2*k+1) ξ) (a : Fin m → Tube P.M (k+1) (k+1))
      (v : Fin m → Y), Function.Injective v → Q.carrier = Set.range v →
    Function.Injective (fun u : Fin m × Face (k+1) (k+1) => attach (a u.1) u.2) →
    ∀ (g h : C(P.M,Y)), (∀ i x, g (attach (a i) x) = v i) →
    PDSpec.pairDegreeOne (X := space P.M) (Y := TopCat.of Y) (TopCat.ofHom g) P.z z →
    ∀ J : g.Homotopy h, (∀ t i x, J (t,attach (a i) x) = g (attach (a i) x)) →
    (∀ t x, x ∈ bd P.M → J (t,x) ∈ A.carrier) →
    ∀ T : SimpleSpec.SmoothPair P.M (bd P.M), letI := T.cw
    Finite (Σ n, Cell P.M n) →
    ∀ (U S V : Subcomplex P.M), U.carrier = unionTubes a → S.carrier = seam a →
    V.carrier = exterior a →
    ∀ (b : Y) (ω : Orientations) (s B R L D : Arrow (Pi1 Y b))
      (γ : Bases P.M b s) (δ : Bases P.M b B) (ρ : Bases P.M b R)
      (ε : Bases P.M b L) (σ : Bases P.M b D)
      (q : Diagram s B R) (l : Diagram L R D),
    Restriction ω h S Q γ → ExteriorMap ω h V ∅ ∅ δ →
    ExteriorMap ω h V S.carrier Q.carrier ρ → Restriction ω h T.sub A ε →
    ExteriorMap ω h V (S.carrier ∪ T.sub.carrier) (Q.carrier ∪ A.carrier) σ →
    TubeSpec.Conclusion.Compatible q γ δ ρ → TubeSpec.Conclusion.Compatible l ε ρ σ →
    ∀ (r : Seq s.ker B.ker R.ker) (j : Seq L.ker R.ker D.ker),
    Induced q r → Induced l j → torsion j.quot 0 →
    (∀ i : ℤ, i ≤ k → Subsingleton (homology D.ker i)) →
    (∀ i : ℤ, i < k → Subsingleton (homology B.ker i)) →
    ∀ (c : Product s.ker k m) (idx : Fin m ≃ Fin (s.dst.r 0)),
    Geometric a S ω h γ c v idx →
  letI := subcomplexCWStructure V
  let n := 2*k+1
  let F := h.comp (TubeSpec.Conclusion.inclusion V)
  ∀ (O K : Subcomplex V), O.carrier = ∅ →
    K.carrier = (TubeSpec.Conclusion.inclusion V) ⁻¹' (S.carrier ∪ T.sub.carrier) →
    ∀ (x : PDSpec.cycles (X := TopCat.of V) K.carrier n)
      (w : ZChain (DeckSpec.Space F b) n) (u : Choices F b O) (v₀ : Choices F b K)
      (cw : CWStructure (DeckSpec.Space F b)) (M : Frame F b O ω u)
      (C : Frame F b K ω v₀) (r₀ : Enumeration M B.src) (d : Enumeration C D.src)
      (Z : Chains (Pi1 Y b)) (p : SmoothPDSpec.Dual n B.src Z) (cap : SimpleMaps.Map Z D.src),
      CutExteriorClassSpec.Restricts P U V K x →
      SmoothPDSpec.push (⟨projection F b, continuous_fst.comp continuous_subtype_val⟩ :
        C(DeckSpec.Space F b,V)) n w = x.val →
      (∀ i j z, δ.1 i j z = ((characteristic V i (r₀.index i j).val z).val,
        ((u i (r₀.index i j)).val z).val.2)) →
      (∀ i j z, σ.1 i j z = ((characteristic V i (d.index i j).val z).val,
        ((v₀ i (d.index i j)).val z).val.2)) →
      torsion cap 0 →
      (∀ i j (e : i+j=n) t l',
        cap.app j (Pi.single (p.index i j (by omega) t) 1) l' =
          w.sum fun z g => g • (DeckSpec.bar
            (readFace (X := TopCat.of V) (Y := TopCat.of Y) r₀ i (front e z) t) *
            readFace (X := TopCat.of V) (Y := TopCat.of Y) d j (back e z) l')) →
      (let I := ContinuousMap.id Y
       Stalk s.dst 0 ∧
       ∃ (E J' : Subcomplex Y), E.carrier = ∅ ∧ J'.carrier = Q.carrier ∪ A.carrier ∧
       ∃ (y : Choices I b E) (t : Choices I b A) (z' : Choices I b J')
         (_ : CWStructure (IdSpace b)) (U' : Frame I b E ω y)
         (T' : Frame I b A ω t) (Z' : Frame I b J' ω z')
         (H : Chains (Pi1 Y b)) (e : Enumeration U' B.dst)
         (j' : Enumeration T' H) (k' : Enumeration Z' D.dst)
         (f : SimpleMaps.Map B.dst H) (π : Seq s.dst H D.dst) (η : Disks Y b H),
         disks id e δ.2 ∧ disks id j' η ∧ disks id k' σ.2 ∧
         Sublist π γ.2 η σ.2 ∧ rows r₀ e F B.chain ∧ rows d k' F D.chain ∧
         rows e j' I f ∧ rows j' k' I π.quot ∧ Blocks q l f π ∧
         (∀ n x, read d n x = l.src.quot.app n (q.src.quot.app n (read r₀ n x))) ∧
         (∀ n x, read j' n x = f.app n (read e n x)) ∧
         (∀ n x, read k' n x = π.quot.app n (read j' n x)) ∧
         ∃ rS, Marked a S ω h γ c v idx rS ∧ Support S V T.sub A Q h q l γ v idx rS (read r₀) (read e)) →
      ∀ (L₀ : ∀ j : ℤ, Z.V j →ₗ[ℤ[Pi1 Y b]] B.src.V j),
        AbsoluteTable (W := TopCat.of V) (Y := TopCat.of Y) r₀ w p L₀ →
        ∃ t : Fin m → s.src.V (2*k : ℕ),
          (∀ i, c.fund i = s.model.e (2*k : ℕ) (0,t i)) ∧
          ∀ (Z' C' : Chains (Pi1 Y b)) (p' : SmoothPDSpec.Dual n B.dst Z')
            (u' : SimpleMaps.Map Z' Z), Pull p p' B.chain u' → ∀ e : CoFiber u' C',
          ∃ δ' : Fin m → ℤ, ∀ X y, C'.d 0 (e.e 0 (X,y)) = 0 → ∀ i,
            ((-1 : ℤ)^((δ' i)%2).toNat) •
              ((q.dst.e 0).symm (B.chain.app 0
                (L₀ 0 (Z.d 0 X) - B.src.d 0 (L₀ 1 X)))).1 (idx i) =
            ((-1 : ℤ)^(((k : ℤ) - ((k : ℤ)+1)/2)%2).toNat) •
              ∑ j, X (p.index (2*k : ℕ) 1 (by omega) j) *
                DeckSpec.bar (q.src.e (2*k : ℕ) (t i,0) j)

end IndexGeometry.TOP08.SeamCapDefectSpec
