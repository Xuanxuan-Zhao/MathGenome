import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.OddMovieInvariance
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.OddMovieFamily
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.OddMovieExtension
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.OddMovieTrack
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.DoubleTrace
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCover

noncomputable section
namespace IndexGeometry.TOP08.OddMovieInvariance
open Geometry Quadratic FramedSumSpec DoubleTraceSpec P202Specs.Topology
open IntersectionSpec (down)
open OddMovieTrackSpec (Face Hit Joined)
open JointTopology.Homotopy.HCover.Spec
open scoped Classical
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {X : TopCat.{0}} {A : NormalSpec.Oriented X} {m : ℕ}
  {R : NormalMapSpec.Representative m A} {b : R.M}
  {P P' : Space} {S : Sphere P} {S' : Sphere P'}
  {h : P.dim + P.dim = R.M.dim} {h' : P'.dim + P'.dim = R.M.dim}
  {a : Sheet S R b h} {a' : Sheet S' R b h'} {D : Data}
  {φ : Pi1 D.M D.b →* Pi1 R.M b}

variable {σ : ℤ}

/-- Use the order chosen by the sheet count on this face. Simple transitivity
identifies its labels with the images of any valid trace labels. -/
theorem Face.transport (F : Face D φ a σ)
    (l : D.P × D.P → Pi1 D.M D.b) (hl : ∀ p ∈ ends D, label D p (l p))
    {d} (hd : DoubleCount a d) :
    ∃ s : Finset (P × P),
      (∀ p ∈ s, F.j p ∈ ends D) ∧
      (∀ p, Hit a p → (p ∈ s ↔ p.swap ∉ s)) ∧
      (∑ q ∈ s.map F.j, project D.P.dim (MonoidAlgebra.single (φ (l q)) (weight D q))) =
        project D.P.dim (σ • d) := by
  obtain ⟨s,g,hs,hg,rfl⟩ := hd
  have hit (p) (hp : p ∈ s) : Hit a p := (hs p).mp (.inl hp)
  refine ⟨s,fun p hp => (F.hit p).mpr (hit p hp),?_,?_⟩
  · intro p hp
    exact ⟨fun h => (hg p h).1,fun h => ((hs p).mpr hp).resolve_right h⟩
  rw [Finset.sum_map,Finset.smul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hh := hit p hp
  have eq := (JointTopology.Homotopy.HCover.simplyTransitive
    (a.lift p.2) (a.lift p.1) hh.2.symm).unique
    (F.deck p hh _ (hl _ ((F.hit p).mpr hh))) (hg p hp).2
  rw [eq,F.sign_eq p hh,MonoidAlgebra.smul_single']

/-- The two disjoint faces give one representative of every unordered
boundary double. After changing labels the boundary total is -[d] + [e]. -/
theorem of_trace (hd : Generic D) (he : DoubleTraceSpec.Extends D)
    (F : Face D φ a (-1)) (G : Face D φ a' 1)
    (sep : ∀ p q, F.j p ≠ G.j q)
    (cover : ∀ z ∈ ends D, z ∈ Set.range F.j ∨ z ∈ Set.range G.j)
    {d e} (ha : DoubleCount a d) (hb : DoubleCount a' e) :
    project D.P.dim d = project D.P.dim e := by
  have existsLabel : ∀ p ∈ ends D, ∃ g, label D p g := by
    intro p hp
    apply ExistsUnique.exists
    apply JointTopology.Homotopy.HCover.simplyTransitive
    change down (D.lift _) = down (D.lift _)
    rw [D.covers,D.covers,D.edge,D.edge,hp.2]
  choose! l hl using existsLabel
  obtain ⟨s,hs,os,es⟩ := Face.transport F l hl ha
  obtain ⟨t,ht,ot,et⟩ := Face.transport G l hl hb
  let r := s.map F.j ∪ t.map G.j
  have left (p) : F.j p ∈ r ↔ p ∈ s := by
    simp [r,Finset.mem_map,
      fun q => (sep p q).symm]
  have right (q) : G.j q ∈ r ↔ q ∈ t := by
    simp [r,Finset.mem_map,
      fun p => sep p q]
  have rep : Represents D r l := by
    constructor
    · intro z hz
      suffices hz' : z ∈ ends D from ⟨hz',hl z hz'⟩
      rcases Finset.mem_union.mp hz with h1|h2
      · obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp h1
        exact hs p hp
      · obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp h2
        exact ht q hq
    · intro z hz
      rcases cover z hz with ⟨p,rfl⟩|⟨q,rfl⟩
      · rw [← F.swap,left,left]
        exact os p ((F.hit p).mp hz)
      · rw [← G.swap,right,right]
        exact ot q ((G.hit q).mp hz)
  have dis : Disjoint (s.map F.j) (t.map G.j) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨p,_,rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨q,_,eq⟩ := Finset.mem_map.mp hz'
    exact sep p q eq.symm
  have zero := congrArg (DoubleTrace.changeLabels D.P.dim φ)
    (((DoubleTrace.boundary D hd).2 r l rep).2 he)
  simp only [total,r,Finset.sum_union dis,map_add,map_sum,DoubleTrace.changeLabels_term,
    es,et,neg_smul,one_smul,map_neg,map_zero] at zero
  exact (neg_add_eq_zero.mp zero)

theorem compare_joined {k : ℕ} (track : Joined k a a') {d e}
    (ha : DoubleCount a d) (hb : DoubleCount a' e) :
    project k d = project k e := by
  obtain ⟨T,ψ,F,G,rfl,hg,he,sep,cover⟩ := track
  exact of_trace hg he F G sep cover ha hb

/-- Two extending framed sheets with homotopic lifted cores have the same
odd quadratic class, for independent choices of parameters and orders. -/
theorem equalCounts : OddMovieInvarianceSpec.statement := by
  intro k hk ho X cx A R cr b P P' dp dp' S S' h h' a a' same d e hd he
  obtain ⟨dim,j,rad,sj,si,H,K,f,rim,adm,gen,proj⟩ :=
    OddMovieFamily.genericFamily k hk ho R b dp dp' a a' same
  obtain ⟨L,inj,cont,ends⟩ :=
    OddMovieExtension.extendSpatial k hk ho R b dp dp' a a' dim j rad sj si H K rim
  have track := OddMovieTrack.track k hk ho R b dp dp' a a' dim j rad sj si H K rim
    f adm gen proj L inj cont ends
  exact compare_joined track hd he

end IndexGeometry.TOP08.OddMovieInvariance
