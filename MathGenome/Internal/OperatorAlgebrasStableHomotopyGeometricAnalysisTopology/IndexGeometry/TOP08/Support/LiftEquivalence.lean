import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.LiftEquivalence
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LiftRealization
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.TOP08.SimpleMaps
universe u
namespace LiftArgument
section
variable {G : Type u} [Group G] {A B C D : Chains G} {f g k : Map A B}

private lemma join (p : Homotopic f g) (q : Homotopic g k) : Homotopic f k := by
  obtain ⟨h,hh⟩ := p
  obtain ⟨s,hs⟩ := q
  refine ⟨fun i => h i + s i, ?_⟩
  intro i x
  rw [hs,hh,LinearMap.add_apply,LinearMap.add_apply,map_add]
  abel

private lemma rev (p : Homotopic f g) : Homotopic g f := by
  obtain ⟨h,hh⟩ := p
  refine ⟨fun i => -h i, ?_⟩
  intro i x
  rw [hh,LinearMap.neg_apply,LinearMap.neg_apply,map_neg]
  abel

private lemma post (a : Map B C) (p : Homotopic f g) :
    Homotopic (comp a f) (comp a g) := by
  obtain ⟨h,hh⟩ := p
  refine ⟨fun i => (a.app (i+1)).comp (h i), ?_⟩
  intro i x
  simp only [comp, LinearMap.comp_apply, hh, map_add, a.comm]

private lemma pre (p : Homotopic f g) (a : Map C A) :
    Homotopic (comp f a) (comp g a) := by
  obtain ⟨h,hh⟩ := p
  refine ⟨fun i => (h i).comp (a.app i), ?_⟩
  intro i x
  simp only [comp, LinearMap.comp_apply, hh, a.comm]

private lemma transfer (p : Homotopic f g) (h : Equivalence g) : Equivalence f := by
  obtain ⟨a,l,r⟩ := h
  exact ⟨a,join (post a p) l,join (pre p a) r⟩

private lemma assoc (x : Map A B) (y : Map B C) (z : Map C D) :
    comp (comp z y) x = comp z (comp y x) := rfl

private lemma unitL (x : Map A B) : comp (identity B) x = x := rfl
private lemma unitR (x : Map A B) : comp x (identity A) = x := rfl

-- For A → B → C → D, the two composites give a left and a right inverse of y.
lemma lastEquiv (x : Map A B) (y : Map B C) (z : Map C D)
    (p : Equivalence (comp y x)) (q : Equivalence (comp z y)) : Equivalence z := by
  obtain ⟨s,_,hs⟩ := p
  obtain ⟨t,ht,ht'⟩ := q
  rw [assoc] at hs ht'
  rw [← assoc] at ht
  have h := rev (post (comp t z) hs)
  rw [unitR, ← assoc (comp x s) y] at h
  have h' := pre ht (comp x s)
  rw [unitL] at h'
  refine ⟨comp y t, ?_, ?_⟩
  · rw [assoc]
    exact join (post y (join h h')) hs
  · exact ht'
end

open P202.Cellular P202.Topology P202Specs.Topology P202.Topology.MappingCylinder
open JointTopology.Homotopy DeckSpec SubgroupCover GeometryRows Transport
open KTheoryFoundations.EquivariantPrismChainsSpec (DiskOrientation)
open CylinderTracks
open private liftMap from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CylinderTracks
set_option backward.isDefEq.respectTransparency false

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [CWStructure X] [CWStructure Y] {b : Z} {A : Subcomplex X}
  {ω : ∀ n, DiskOrientation.{u} n} {U V : Chains (Pi1 Z b)}

lemma emptyLift {p : C(X,Z)} [CWStructure (DeckSpec.Space p b)] {l : Choices p b A}
    (P : Frame p b A ω l) (h : A.carrier = ∅) : P.B.carrier = ∅ := by
  rw [P.carrier,h,Set.preimage_empty]

set_option maxHeartbeats 1500000 in
lemma nearId (f : C(X,X)) (hf : IsCellular f) (H : f.Homotopic (ContinuousMap.id X))
    (p : C(X,Z)) (ha : A.carrier = ∅)
    (hp : P202Specs.Topology.Covering (endpoint (⊥ : Subgroup (Pi1 Z b))))
    [src : CWStructure (DeckSpec.Space (p.comp f) b)] [CWStructure (DeckSpec.Space p b)]
    {l : Choices (p.comp f) b A} {s : Choices p b A}
    {P : Frame (p.comp f) b A ω l} {Q : Frame p b A ω s}
    (e : Enumeration P U) (d : Enumeration Q V)
    {a : Map U V} {F : CellularMap (DeckSpec.Space (p.comp f) b) (DeckSpec.Space p b)}
    {h : Set.MapsTo F.map P.B.carrier Q.B.carrier}
    (real : Realizes e d a F h) (val : ∀ z, (F.map z).val = (f z.val.1,z.val.2)) :
    Equivalence a := by
  obtain ⟨H⟩ := H
  obtain ⟨L,R,hL,hR,K,h0,h1,_,he⟩ := DeckChains.homotopyLift f (ContinuousMap.id X)
    hf (fun _ _ hx => hx) p b A A H hp (by simp [ha]) ω l s P Q
  have eq : L = F := by
    have hm : L.map = F.map := ContinuousMap.ext fun z =>
      Subtype.ext ((h0 z).trans (val z).symm)
    cases L
    cases F
    congr
  subst L
  let T : Over (p.comp f) p b b (MonoidHom.id _) :=
    ⟨R.map,h1,by
      intro g x
      have hh := he g 1 x
      rw [P.acts,K.homotopy.apply_one,K.homotopy.apply_one,Q.acts] at hh
      exact hh⟩
  obtain ⟨c,hc,i,w,hw⟩ := overMonomial e d T hp
  have rc : Realizes e d c R hR := hc
  exact transfer (realizeHomotopy e d real rc K he) (monoEquiv c i w hw)
end LiftArgument

open P202.Cellular P202.Topology P202Specs.Topology P202.Topology.MappingCylinder
open JointTopology.Homotopy DeckSpec GeometryRows Transport LiftArgument
open CylinderTracks
open private liftMap from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CylinderTracks

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
theorem liftEquivalenceProof : LiftEquivalence.{u} := by
  intro X Y _ _ _ _ _ _ _ _ f hf b C D a ha
  have hon : IsCellularOn f.invFun (emptySubcomplex Y) := by
    intro n x hx
    simpa using hx.1
  obtain ⟨g,hg,⟨H⟩⟩ := cellularApproximation (emptySubcomplex Y) f.invFun hon
  have h : f.invFun.Homotopic g := ⟨H.toHomotopy⟩
  have left : (g.comp f.toFun).Homotopic (ContinuousMap.id X) :=
    (ContinuousMap.Homotopic.comp h.symm (.refl _)).trans f.left_inv
  have right : (f.toFun.comp g).Homotopic (ContinuousMap.id Y) :=
    (ContinuousMap.Homotopic.comp (.refl _) h.symm).trans f.right_inv
  obtain ⟨A,B,hA,hB,ω,l,k,cP,cQ,P,Q,e,d,m,⟨⟨F,hF,vF,hm⟩,_⟩,entries⟩ := ha
  have ra := realizeEntries e d a m F hF hm entries
  have hp := ((Covering.cw Y).2.2.2 b).2.1.1
  obtain ⟨cR,r,⟨R⟩⟩ := frameExists (f.toFun.comp g) b B hp ω
  obtain ⟨U,⟨j⟩⟩ := enumerate R
  obtain ⟨cS,s,⟨S⟩⟩ := frameExists ((f.toFun.comp g).comp f.toFun) b A hp ω
  obtain ⟨V,⟨i⟩⟩ := enumerate S
  let G := liftMap R P g (fun _ => rfl) (fun _ _ hx => Cells.cellular_skeletonLT g hg hx)
  let J := liftMap S R f.toFun (fun _ => rfl)
    (fun _ _ hx => Cells.cellular_skeletonLT f.toFun hf hx)
  have hG : Set.MapsTo G.map R.B.carrier P.B.carrier := by
    rw [emptyLift R hB]
    exact Set.mapsTo_empty _ _
  have hJ : Set.MapsTo J.map S.B.carrier R.B.carrier := by
    rw [emptyLift S hA]
    exact Set.mapsTo_empty _ _
  obtain ⟨y,ry⟩ := realize j e G hG (fun _ _ => rfl)
  obtain ⟨x,rx⟩ := realize i j J hJ (fun _ _ => rfl)
  apply lastEquiv x y a
  · exact nearId (src := cS) (g.comp f.toFun) (fun n => (hg n).comp (hf n)) left f.toFun hA hp
      i e (realizeComp i j e rx ry) (fun _ => rfl)
  · exact nearId (src := cR) (f.toFun.comp g) (fun n => (hf n).comp (hg n)) right (ContinuousMap.id Y)
      hB hp j d (realizeComp j e d ry ra) (fun z => vF (G.map z))

end IndexGeometry.TOP08.SimpleMaps
