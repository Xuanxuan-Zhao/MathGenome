import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SeamVertex

noncomputable section
namespace IndexGeometry.TOP08.SeamComparisonsSpec
open SeamTopSpec SimpleMaps KernelSpec Preferred KernelGeneratorsSpec TubeSpec
open scoped MonoidAlgebra
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open NormalSpec NormalMapSpec CoreSpec TubeSpec.Conclusion
open P202.Cellular DeckSpec JointTopology.Homotopy P202Specs.Topology
open KTheoryFoundations.EquivariantPrismChainsSpec HRel.Spec C1_2.Spec
open KTheoryFoundations.RelativeObstructionStages

open DualCells
open KernelDualitySpec (readFace)
open scoped Classical
variable {k m : ℕ} {Y : Type} [TopologicalSpace Y] {b : Y}

section Coordinates
variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    [CWStructure X] [CWStructure Z] {p : C(X,Y)} {t : C(Z,Y)}
    {O : Subcomplex X} {K : Subcomplex Z} {ω : Orientations}
    {u : Choices p b O} {v : Choices t b K}
    [CWStructure (DeckSpec.Space p b)] [CWStructure (DeckSpec.Space t b)]
    {P : Frame p b O ω u} {Q : Frame t b K ω v}
    {M N : Chains (Pi1 Y b)}

def rows (r : Enumeration P M) (d : Enumeration Q N) (g : C(X,Z))
    (f : SimpleMaps.Map M N) : Prop :=
  ∃ a : ∀ n, Rows b O n →ₗ[ℤ[Pi1 Y b]] Rows b K n, inducedRows P Q g a ∧
    ∀ (n : ℕ) i j, f.app n (Pi.single i 1) j =
      a n (Finsupp.single (r.index n i) 1) (d.index n j)

def disks {W : Type} (i : X → W) (r : Enumeration P M) (δ : Disks W b M) : Prop :=
  ∀ n j z, δ n j z = (i (characteristic X n (r.index n j).val z),
    ((u n (r.index n j)).val z).val.2)

def read (r : Enumeration P M) (n : ℕ) (x : S (DeckSpec.Space p b) n) : M.V n :=
  readFace (X := TopCat.of X) (Y := TopCat.of Y) r n x
end Coordinates

def post {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] (f : C(X,Z))
    {n : ℕ} (x : S X n) : S Z n :=
  (TopCat.toSSet.map (TopCat.ofHom f)).app (Opposite.op (SimplexCategory.mk n)) x

abbrev Reading (X : Type) [TopologicalSpace X] {G : Type} [Group G] (M : Chains G) :=
  ∀ n : ℕ, S X n → M.V n

section Tracks
variable {X : Type} [TopologicalSpace X] (p : C(X,Y)) {M : Chains (Pi1 Y b)}

def lift : C(DeckSpec.Space p b,IdSpace b) :=
  LocalSpec.Framed.liftMap b (ContinuousMap.id Y) p

def HomotopyOn (u v : Reading (DeckSpec.Space p b) M)
    (N : ∀ n : ℕ, S (DeckSpec.Space p b) n → M.V (n+1)) : Prop :=
  (∀ n x y g, (∀ r, DualCells.eval y r = DeckSpec.move g (DualCells.eval x r)) →
    N n y = LocalSpec.unitG b g • N n x) ∧
  (∀ x, u 0 x - v 0 x = M.d 0 (N 0 x)) ∧
  ∀ (n : ℕ) x, u (n+1) x - v (n+1) x =
    M.d (n+1) (N (n+1) x) + ∑ i : Fin (n+2), (-1 : ℤ)^i.val •
      N n (P202Specs.SingularChains.face i x)
end Tracks

variable [CWStructure Y] {s B R L D : Arrow (Pi1 Y b)}
def Marked {M : Manifold} [CWStructure M] {Y : Type} [TopologicalSpace Y]
    [CWStructure Y] {b : Y} {s : Arrow (Pi1 Y b)}
    (a : Fin m → Tube M (k+1) (k+1)) (S : Subcomplex M) (ω : Orientations)
    (h : C(M,Y)) (γ : Bases M b s) (c : Product s.ker k m)
    (v : Fin m → Y) (idx : Fin m ≃ Fin (s.dst.r 0))
    (rS : Reading (DeckSpec.Space (h.comp (inclusion S)) b) s.src) : Prop :=
  letI := subcomplexCWStructure S
  let p := h.comp (TubeSpec.Conclusion.inclusion S)
  let O := P202.Topology.emptySubcomplex S
  let H := CoreSpec.Sphere (k+1)
  let W := DeckSpec.Space p b
  ∃ (u : Choices p b O) (_ : CWStructure W)
    (P : Frame p b O ω u) (r : Enumeration P s.src),
    (∀ n j z, γ.1 n j z = ((characteristic S n (r.index n j).val z).val,
      ((u n (r.index n j)).val z).val.2)) ∧
    (∃ N, HomotopyOn p rS (read r) N) ∧
    let read := fun (n : ℕ) (z : ZChain W n) (j : Fin (s.src.r n)) =>
      z.sum fun t g => g • readFace (X := TopCat.of S) (Y := TopCat.of Y) r n t j
    ∀ i, ∃ (w : HCover.Spec.Total b) (L : C(H × H,W))
      (o : H) (gm gl : ZChain H k) (z : ZChain (H × H) (2*k)),
      (∀ t, γ.2 0 (idx i) t = (v i,w)) ∧
      (∀ t, ((L t).val.1.val,(L t).val.2) = (attach (a i) (t.1,rim t.2),w)) ∧
      Generator gm ∧ Generator gl ∧ Generator z ∧
      let mer : C(H,H × H) := ⟨fun x => (o,x), continuous_const.prodMk continuous_id⟩
      let lon : C(H,H × H) := ⟨fun x => (x,o), continuous_id.prodMk continuous_const⟩
      c.middle (Pi.single (Fin.castAdd m i) 1) =
        s.model.e k (0,read k (SmoothPDSpec.push (L.comp mer) k gm)) ∧
      c.middle (Pi.single (Fin.natAdd m i) 1) =
        s.model.e k (0,read k (SmoothPDSpec.push (L.comp lon) k gl)) ∧
      c.fund i = s.model.e (2*k) (0, reindex s.src (by omega : ((2*k : ℕ) : ℤ) = 2*k)
        (read (2*k) (SmoothPDSpec.push L (2*k) z)))

def Blocks {G : Type} [Group G] {s B R L D : Arrow G} {H : Chains G}
    (q : Diagram s B R) (l : Diagram L R D) (f : SimpleMaps.Map B.dst H)
    (π : Seq s.dst H D.dst) : Prop :=
  (∀ i x y z, f.app i (q.dst.e i (x,l.dst.e i (y,z))) = π.e i (x,z)) ∧
  ∀ i x, π.quot.app i (f.app i (B.chain.app i x)) =
    D.chain.app i (l.src.quot.app i (q.src.quot.app i x))

variable {M : Manifold} [CWStructure M]

def Support (S V old : Subcomplex M) (A Q : Subcomplex Y) (h : C(M,Y))
    (q : Diagram s B R) (l : Diagram L R D) (γ : Bases M b s)
    (v : Fin m → Y) (idx : Fin m ≃ Fin (s.dst.r 0))
    (rS : Reading (DeckSpec.Space (h.comp (inclusion S)) b) s.src)
    (rV : Reading (DeckSpec.Space (h.comp (inclusion V)) b) B.src)
    (rY : Reading (IdSpace b) B.dst) : Prop :=
  let F := h.comp (inclusion V)
  let W := DeckSpec.Space F b
  let over := fun (E : Set M) => {x : W | x.val.1.val ∈ E}
  (∀ (n : ℕ) (x : DualCells.S W n), inside (over S.carrier) x →
    ∃ y, (∀ t, ((DualCells.eval y t).val.1.val,(DualCells.eval y t).val.2) =
      ((DualCells.eval x t).val.1.val,(DualCells.eval x t).val.2)) ∧
      rV n x = q.src.e n (rS n y,0)) ∧
  (∀ n x, inside (over old.carrier) x →
    ∃ y, rV n x = q.src.e n (0,l.src.e n (y,0))) ∧
  (∀ n x, inside (projection (ContinuousMap.id Y) b ⁻¹' A.carrier) x →
    ∃ y, rY n x = q.dst.e n (0,l.dst.e n (y,0))) ∧
  (∀ n x, inside (projection (ContinuousMap.id Y) b ⁻¹' Q.carrier) x →
    ∃ y, rY n x = q.dst.e n (y,0)) ∧
  (∀ i, ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
    ∀ (w : IdSpace b), (∀ t, γ.2 0 (idx i) t = w.val) → w.val.1 = v i →
      ∀ g x, (∀ t, DualCells.eval x t = DeckSpec.move g w) →
        rY 0 x = LocalSpec.unitG b g • q.dst.e 0 (e • Pi.single (idx i) 1,0)) ∧
  ∃ N, HomotopyOn F (fun n x => B.chain.app n (rV n x))
      (fun n x => rY n (post (lift F) x)) N ∧
    (∀ n x, inside (over S.carrier) x → N n x = 0) ∧
    ∀ n x, inside (over old.carrier) x →
      ∃ y, N n x = q.dst.e (n+1) (0,l.dst.e (n+1) (y,0))

def Adapted (a : Fin m → Tube M (k+1) (k+1)) (S V old : Subcomplex M)
    (A Q : Subcomplex Y) (ω : Orientations) (h : C(M,Y))
    (γ : Bases M b s) (δ : Bases M b B) (ρ : Bases M b R)
    (ε : Bases M b L) (σ : Bases M b D)
    (q : Diagram s B R) (l : Diagram L R D)
    (c : SeamTopSpec.Product s.ker k m) (v : Fin m → Y) (idx : Fin m ≃ Fin (s.dst.r 0)) : Prop :=
  letI := subcomplexCWStructure V
  let F := h.comp (inclusion V)
  let I := ContinuousMap.id Y
  Compatible q γ δ ρ ∧ Compatible l ε ρ σ ∧ Stalk s.dst 0 ∧
  ∃ (O K : Subcomplex V) (E J : Subcomplex Y),
    O.carrier = ∅ ∧ K.carrier = (inclusion V) ⁻¹' (S.carrier ∪ old.carrier) ∧
    E.carrier = ∅ ∧ J.carrier = Q.carrier ∪ A.carrier ∧
    ∃ (u : Choices F b O) (w : Choices F b K) (y : Choices I b E)
      (t : Choices I b A) (z : Choices I b J)
      (_ : CWStructure (DeckSpec.Space F b)) (_ : CWStructure (IdSpace b))
      (P : Frame F b O ω u) (C : Frame F b K ω w) (U : Frame I b E ω y)
      (T : Frame I b A ω t) (Z : Frame I b J ω z)
      (H : Chains (Pi1 Y b)) (r₀ : Enumeration P B.src) (d : Enumeration C D.src)
      (e : Enumeration U B.dst) (j : Enumeration T H) (k' : Enumeration Z D.dst)
      (f : SimpleMaps.Map B.dst H) (π : Seq s.dst H D.dst) (η : Disks Y b H),
      disks Subtype.val r₀ δ.1 ∧ disks Subtype.val d σ.1 ∧
      disks id e δ.2 ∧ disks id j η ∧ disks id k' σ.2 ∧
      Sublist π γ.2 η σ.2 ∧ rows r₀ e F B.chain ∧ rows d k' F D.chain ∧
      rows e j I f ∧ rows j k' I π.quot ∧ Blocks q l f π ∧
      (∀ n x, read d n x = l.src.quot.app n (q.src.quot.app n (read r₀ n x))) ∧
      (∀ n x, read j n x = f.app n (read e n x)) ∧
      (∀ n x, read k' n x = π.quot.app n (read j n x)) ∧
      ∃ rS, Marked a S ω h γ c v idx rS ∧ Support S V old A Q h q l γ v idx rS (read r₀) (read e)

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
    ∀ (c : SeamTopSpec.Product s.ker k m) (idx : Fin m ≃ Fin (s.dst.r 0)),
      Geometric a S ω h γ c v idx →
      Adapted a S V T.sub A Q ω h γ δ ρ ε σ q l c v idx

end IndexGeometry.TOP08.SeamComparisonsSpec
