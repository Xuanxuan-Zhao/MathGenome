import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SeamMiddle

noncomputable section
namespace IndexGeometry.TOP08.SeamBoundarySpec
open SeamTopSpec SimpleMaps KernelSpec Preferred KernelGeneratorsSpec TubeSpec
open scoped MonoidAlgebra
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open NormalSpec NormalMapSpec CoreSpec TubeSpec.Conclusion
open P202.Cellular DeckSpec JointTopology.Homotopy P202Specs.Topology
open KTheoryFoundations.EquivariantPrismChainsSpec HRel.Spec C1_2.Spec
open KTheoryFoundations.RelativeObstructionStages
open P202Specs.RelativeSingularChains P202Specs.SingularChains CategoryTheory
open DualCells SimpleMaps.Transport
open KernelDualitySpec (readFace)
open scoped Classical
section
variable {X Z Y : Type} [TopologicalSpace X] [TopologicalSpace Z] [TopologicalSpace Y]
  {G : Type} [Group G] {n : ℕ}

abbrev Test (X : Type) [TopologicalSpace X] (G : Type) [Group G] (n : ℕ) :=
  DualCells.S X n → ℤ[G]

def pull (f : C(X,Z)) (t : Test Z G n) : Test X G n :=
  fun s => t ((TopCat.toSSet.map (TopCat.ofHom f)).app _ s)

def cob (t : Test X G n) : Test X G (n+1) :=
  fun s => ∑ i : Fin (n+2), (-1 : ℤ)^i.val • t (face i s)

def integral (t : Test X G n) (g : ZChain X n) :=
  g.sum fun s a => a • t s

def generates (g : ZChain X n) : Prop :=
  let d := ((complex ℤ ℤ (TopCat.of X)).d n (n-1)).hom
  d g = 0 ∧ ∀ x : ZChain X n, d x = 0 → ∃! j : ℤ, ∃ w : ZChain X (n+1),
    x - j • g = P202Specs.SingularChains.boundary ℤ ℤ (TopCat.of X) n w

def equivariant {F : C(X,Y)} {b : Y} (t : Test (DeckSpec.Space F b) (Pi1 Y b) n) : Prop :=
  ∀ x y g, (∀ r, DualCells.eval y r = DeckSpec.move g (DualCells.eval x r)) →
    t y = LocalSpec.unitG b g * t x

def axes (u : X) (gm gl : ZChain X n) (t : Test (X × X) G n) (a b : ℤ[G]) : Prop :=
  cob t = 0 ∧
  integral (pull ⟨fun x => (u,x), continuous_const.prodMk continuous_id⟩ t) gm = a ∧
  integral (pull ⟨fun x => (x,u), continuous_id.prodMk continuous_const⟩ t) gl = b
end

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
    ∀ (c : SeamTopSpec.Product s.ker k m) (idx : Fin m ≃ Fin (s.dst.r 0))
      (a' : Switch c.T B.ker D.ker k),
      Geometric a S ω h γ c v idx →
      CapData P U S V T.sub ω h δ σ q l c idx a' →
      a'.adjoint (SimpleMaps.comp (inc r) c.inTop) →
  letI := subcomplexCWStructure V
  let n := 2*k+1
  let F := h.comp (TubeSpec.Conclusion.inclusion V)
  ∀ (O K : Subcomplex V), O.carrier = ∅ →
    K.carrier = (TubeSpec.Conclusion.inclusion V) ⁻¹' (S.carrier ∪ T.sub.carrier) →
    ∀ (x : PDSpec.cycles (X := TopCat.of V) K.carrier n)
      (w : ZChain (DeckSpec.Space F b) n) (u : Choices F b O) (v : Choices F b K)
      (_ : CWStructure (DeckSpec.Space F b)) (M : Frame F b O ω u)
      (C : Frame F b K ω v) (r0 : Enumeration M B.src) (d : Enumeration C D.src)
      (Z : Chains (Pi1 Y b)) (p : SmoothPDSpec.Dual n B.src Z) (cap : SimpleMaps.Map Z D.src),
      CutExteriorClassSpec.Restricts P U V K x →
      SmoothPDSpec.push (⟨projection F b, continuous_fst.comp continuous_subtype_val⟩ :
        C(DeckSpec.Space F b,V)) n w = x.val →
      (∀ i j z, δ.1 i j z = ((characteristic V i (r0.index i j).val z).val,
        ((u i (r0.index i j)).val z).val.2)) →
      (∀ i j z, σ.1 i j z = ((characteristic V i (d.index i j).val z).val,
        ((v i (d.index i j)).val z).val.2)) →
      torsion cap 0 →
      (∀ i j (e : i+j=n) t l',
        cap.app j (Pi.single (p.index i j (by omega) t) 1) l' =
          w.sum fun z g => g • (DeckSpec.bar
            (readFace (X := TopCat.of V) (Y := TopCat.of Y) r0 i (front e z) t) *
            readFace (X := TopCat.of V) (Y := TopCat.of Y) d j (back e z) l')) →
      CapBoundary q l c idx a' p cap →
      (∃ (I : CellularMap (DeckSpec.Space F b) (DeckSpec.Space F b))
        (hI : Set.MapsTo I.map M.B.carrier C.B.carrier),
        (∀ x, I.map x = x) ∧ Realizes r0 d (SimpleMaps.comp l.src.quot q.src.quot) I hI) →
      (∀ u, ((q.src.e k).symm (B.src.d k
        (q.src.e ((k : ℤ)+1) (0,l.src.e ((k : ℤ)+1) (u,0))))).1 = 0) →
      ∀ f : s.src.V k →ₗ[ℤ[Pi1 Y b]] (Fin (m+m) → ℤ[Pi1 Y b]),
      (∀ w, f (s.src.d k w) = 0) →
      (∀ y, f (((s.model.e k).symm (c.middle y)).2) = y) →
      let H := CoreSpec.Sphere (k+1)
      let W := DeckSpec.Space F b
      let Xj := fun j => ((s.model.e k).symm (c.middle (Pi.single j 1))).2
      ∃ (lift : Fin m → C(H × H,W)) (u0 : Fin m → H)
        (gm gl : Fin m → ZChain H k) (t : Fin (m+m) → Test W (Pi1 Y b) k),
        (∀ i z, (lift i z).val.1.val = attach (a i) (z.1,rim z.2)) ∧
        (∀ i, generates (gm i) ∧ generates (gl i)) ∧
        (∀ j, equivariant (t j) ∧
          (∀ z, cob (t j) z =
            let y := l.src.e ((k : ℤ)+1) (0,readFace (X := TopCat.of V) (Y := TopCat.of Y) d (k+1) z)
            let x := q.src.e ((k : ℤ)+1) (0,y)
            f (((q.src.e k).symm (B.src.d k x)).1) j) ∧
          (∃ (n : ℕ) (hn : n+1=k) (o : Test W (Pi1 Y b) n), equivariant o ∧
            ∀ z, (∀ r, (DualCells.eval z r).val.1.val ∈ T.sub.carrier) →
              t j z = (Eq.mp (congrArg (Test W (Pi1 Y b)) hn) (cob o)) z) ∧
          ∀ i, axes (u0 i) (gm i) (gl i) (pull (lift i) (t j))
            (if j = Fin.castAdd m i then 1 else 0) (if j = Fin.natAdd m i then 1 else 0)) ∧
        ∀ y : Z.V ((k : ℤ)+1), Z.d k y = 0 →
          let e := p.index k ((k : ℤ)+1) (by omega)
          let test : Test W (Pi1 Y b) k := fun z =>
            evalAt e (readFace (X := TopCat.of V) (Y := TopCat.of Y) r0 k z) y
          let value := fun j => evalAt e (q.src.e k (Xj j,0)) y
          ∀ i, axes (u0 i) (gm i) (gl i) (pull (lift i) test)
            (value (Fin.castAdd m i)) (value (Fin.natAdd m i))

end IndexGeometry.TOP08.SeamBoundarySpec
