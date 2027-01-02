import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellularApproximation
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCWStep
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result4_7
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.KernelGenerators
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.NormalPi
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.TOP08.BelowMiddle
open NormalMapSpec NormalSpec PDSpec NormalPiSpec BelowMiddleSpec
open P202.Cellular P202Specs.Topology P202.Topology.MappingCylinder
open JointTopology.Homotopy HRel.Spec C1_4.Spec DeckSpec
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
open private loops from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HRelWeak
open private bottomHomeo weakOf piComp pathOf from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.KernelGenerators
open private reduce localPath from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.NormalPiJoin

lemma oneConnected {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
    [PathConnectedSpace U] [PathConnectedSpace V] (f : C(U,V)) (u : U)
    (h : Function.Bijective (inducedAt f u)) :
    relativeConnected 1 (Set.range (bottom f)) := by
  let a := KernelGeneratorsSpec.base f u
  let := pathOf (retractEquivalence f)
  let := (bottomHomeo f).pathConnectedSpace
  have hb : Function.Bijective (inducedAt (bottom f) u) := by
    apply ((loops _ (weakOf (retractEquivalence f)) (bottom f u)).of_comp_iff'
      (inducedAt (bottom f) u)).mp
    change Function.Bijective ((inducedAt (retract f) (bottom f u)).comp (inducedAt (bottom f) u))
    rw [← piComp]
    exact h
  have hi : Function.Bijective (incl a).induced := by
    let e := (bottomHomeo f).toHomotopyEquiv
    let i := (incl a).map
    apply ((loops _ (weakOf e) u).of_comp_iff (inducedAt i (e u))).mp
    change Function.Bijective ((inducedAt i (e u)).comp (inducedAt e.toFun u))
    rw [← piComp]
    exact hb
  have hs : Function.Surjective (higherInduced 0 (incl a)) := by
    intro b
    obtain ⟨g,hg⟩ := hi.surjective (higherPiOneEquiv _ b)
    obtain ⟨c,rfl⟩ := (higherPiOneEquiv a).surjective g
    exact ⟨c,(higherPiOneEquiv _).injective
      ((P202.Topology.higherPiOneNaturality _ _ _ _ (incl a) c).trans hg)⟩
  have zero (b : relativePi 0 _ a) : b = constantClass 0 _ a := by
    have hr : b ∈ Set.range (C1_2.inc 0 _ a) := by
      apply (HPairLow.exact_relative _ C1_2.incFormula b).mpr
      obtain ⟨y,hy⟩ := ZerothHomotopy.mk_surjective (endpoint b)
      rw [← hy]
      exact ZerothHomotopy.sound (PathConnectedSpace.somePath _ _)
    obtain ⟨c,rfl⟩ := hr
    exact ((C1_4.exactGroups _ _ a 0).2.1 _ C1_2.incFormula c).mp (hs c)
  let : Subsingleton (relativePi 0 _ a) := ⟨fun b c => (zero b).trans (zero c).symm⟩
  refine ⟨fun _ => ⟨a,PathConnectedSpace.joined _ _⟩,?_⟩
  intro j hj b
  obtain rfl : j = 0 := by omega
  exact (C1_3.changePoint (n := 0) (PathConnectedSpace.somePath b a)).injective.subsingleton

variable {X : TopCat.{0}} {Y : Set X} {n : ℕ} {z : H Y n} {ξ : Oriented X} {x : X}

def Stage (B : Based z ξ x) (k : ℕ) : Prop :=
  Function.Bijective (inducedAt B.L.R.f B.m) ∧
    relativeConnected k (Set.range (bottom B.L.R.f))

abbrev Bord (L K : Level z ξ) :=
  Nonempty (Gluing (stationaryModels n ξ).piece L.R K.R)

theorem start [CWStructure X] [ConnectedSpace X] (hn : 5 ≤ n)
    (fin : Finite (Σ k, Cell X k)) (caps : bothCaps.{0,0} Y z)
    (L : Level z ξ) (x : X) :
    ∃ B : Based z ξ x, Bord L B.L ∧ Stage B 1 := by
  classical
  let := (Covering.cw X).2.1
  obtain ⟨B,hB⟩ := reduce Support.NormalPiHandle.realizeMove hn caps x L
  have hp := NormalPi.finiteCW X fin x
  obtain ⟨C',hr,hs⟩ := NormalPi.makeSurjective NormalPi.addLoop hn hp B
  have hc := NormalPi.source C'
  obtain ⟨s,hf,he⟩ := NormalPi.kernel (induced C') hs
  have eq : {a | a ∈ hf.toFinset.toList} = s := by ext; simp
  obtain ⟨D,hD,hb⟩ := NormalPi.killFinite NormalPi.killLoop hn C' hs hf.toFinset.toList
    (by rw [eq,he])
  have hi : Function.Bijective (inducedAt D.L.R.f D.m) :=
    ((changeBasepoint D.d).bijective.of_comp_iff' _).mp hb
  let := D.conn
  let := localPath D.L.R.M
  let := pathConnectedSpace_iff_connectedSpace.mpr D.conn
  exact ⟨D,NormalPi.stationaryBordism hB hr hD,hi,oneConnected _ _ hi⟩

open Surgery NormalPiHandleSpec in
/-- A prescribed disk is carried to the core through a homotopy of pairs,
in all dimensions needed for the induction. -/
theorem realizeDisk (L : Level z ξ) {p : ℕ} (hp : p+1 ≤ n/2)
    (c : CoreSpec.ClassData L.R (p+1)) :
    ∃ (K : Level z ξ) (h : Move p L K)
      (F : C(unitInterval × S p,L.R.M)) (G : C(unitInterval × CoreSpec.Disk (p+1),X)),
      (∀ x, F (0,x) = c.e x) ∧ (∀ x, F (1,x) = core h.a x) ∧
      (∀ x, G (0,x) = c.g x) ∧
      (∀ x, G (1,x) = h.ext.g (disk x,center h.r)) ∧
      ∀ t x, G (t,CoreSpec.rim x) = L.R.f (F (t,x)) := by
  obtain ⟨frames,tubes⟩ := RelativeCore.realization L.R (p+1)
    (by omega) (by omega) 1 (fun _ => c)
  obtain ⟨k,⟨D⟩⟩ := frames 0
  have e := tubes (fun _ => k) (fun _ => D)
  generalize hm : n - (p+1-1) = m at e
  cases m with
  | zero => omega
  | succ r =>
    obtain ⟨a,_,_,_,_,_,hs⟩ := e
    obtain ⟨d⟩ := hs 0
    exact Support.NormalPiHandle.move_of_extension L (by omega) c (a:=a 0) (D₀:=D)
      (by rw [L.R.dim]; omega) d Surgery.Normal.framedNormalSurgery

def Improvement (z : H Y n) (ξ : Oriented X) (x : X) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k+1 ≤ n/2 → ∀ B : Based z ξ x, Stage B k →
    ∃ D : Based z ξ x, Bord B.L D.L ∧ Stage D (k+1)

theorem iterate (step : Improvement z ξ x) (B : Based z ξ x) (hb : Stage B 1)
    (k : ℕ) (hk : 1 ≤ k) (bound : k ≤ n/2) :
    ∃ D : Based z ξ x, Bord B.L D.L ∧ Stage D k := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨B,⟨.product _⟩,hb⟩
  | succ k hk ih =>
    obtain ⟨C',⟨w⟩,hc⟩ := ih (by omega)
    obtain ⟨D,⟨v⟩,hd⟩ := step k hk bound C' hc
    exact ⟨D,⟨.glue w v⟩,hd⟩

theorem ofImprovement [CWStructure X] [ConnectedSpace X] (hn : 5 ≤ n)
    (fin : Finite (Σ k, Cell X k)) (caps : bothCaps.{0,0} Y z)
    (R : NormalMapSpec.PairMap Y n z) (x : X) (step : Improvement z R.ξ x) : conclusion R := by
  obtain ⟨B,⟨w⟩,hb⟩ := start hn fin caps (⟨R.rep,R.degree⟩ : Level z R.ξ) x
  obtain ⟨D,⟨v⟩,hd⟩ := iterate step B hb (n/2) (by omega) le_rfl
  exact ⟨D.L,⟨.glue w v⟩,hd.2⟩

end IndexGeometry.TOP08.BelowMiddle

namespace IndexGeometry.TOP08.BelowMiddle
open NormalPiSpec NormalSpec PDSpec P202.Cellular KernelGeneratorsSpec
open JointTopology.Homotopy HRel.Spec C1_2.Spec P202Specs.Topology
open scoped MonoidAlgebra
open private model finiteModel compactModel continuous_coordinates bijective_coordinates
  from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.NormalPiSource
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

lemma manifoldFinite (M : GEO12.Manifold) (hc : CompactSpace M) : finiteType M := by
  obtain ⟨V,K,h,_⟩ := Triangulations.compact M hc
  have : CompactSpace ↥(Structures.realization K) := h.symm.compactSpace
  have := finiteModel K
  have := compactModel (model K)
  let e := (Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (bijective_coordinates K)) (continuous_coordinates K)).trans h
  obtain ⟨C,φ,_⟩ := P202.Topology.simplicialRealizationCW (model K)
  let : CWStructure (model K).Realization := C
  refine ⟨_,_,C,?_,⟨e.symm.toHomotopyEquiv⟩⟩
  apply Finite.of_injective (fun a : Σ i, Cell (model K).Realization i => (φ a.1 a.2).val)
  rintro ⟨i,a⟩ ⟨j,b⟩ eq
  change (φ i a).val = (φ j b).val at eq
  have hdim := (φ i a).property
  rw [eq,(φ j b).property] at hdim
  obtain rfl : i = j := Nat.succ.inj hdim.symm
  exact congrArg (Sigma.mk i) ((φ i).injective (Subtype.ext eq))

lemma finiteOrbitTest {G A D : Type} [Group G] [Group A] [AddCommGroup D]
    [Module ℤ[G] D] [Module.Finite ℤ[G] D] (e : A ≃ D)
    (he : ∀ a b, e (a*b) = e a + e b) :
    ∃ s : Finset A, ∀ H : Subgroup A, (∀ a ∈ s, a ∈ H) →
      (∀ g : G, ∀ a ∈ H, e.symm (MonoidAlgebra.single g (1 : ℤ) • e a) ∈ H) →
      H = ⊤ := by
  classical
  obtain ⟨s,hs⟩ := Module.Finite.fg_top (R := ℤ[G]) (M := D)
  refine ⟨s.image e.symm,?_⟩
  intro H hS hG
  let f : D →+ Additive A := {
    toFun := fun d => Additive.ofMul (e.symm d)
    map_zero' := by
      change e.symm 0 = 1
      apply e.injective
      rw [Equiv.apply_symm_apply, eq_comm]
      simpa using (he 1 1)
    map_add' := by
      intro a b
      change e.symm (a+b) = e.symm a * e.symm b
      apply e.injective
      simp only [he,Equiv.apply_symm_apply] }
  let U := H.toAddSubgroup.comap f
  let T : Submodule ℤ[G] D := {
    U with
    smul_mem' := by
      intro r d hd
      induction r using MonoidAlgebra.induction_on with
      | of g =>
        have h := hG g (e.symm d) hd
        rw [Equiv.apply_symm_apply] at h
        exact h
      | add a b ha hb => rw [add_smul]; exact U.add_mem ha hb
      | smul r a ha => rw [smul_assoc]; exact U.zsmul_mem ha r }
  have ht : (⊤ : Submodule ℤ[G] D) ≤ T := by
    rw [← hs]
    exact Submodule.span_le.mpr fun d hd => hS _ (Finset.mem_image_of_mem _ hd)
  apply top_unique
  intro a _
  have ha : e.symm (e a) ∈ H := ht (Submodule.mem_top (x := e a))
  simpa using ha

end IndexGeometry.TOP08.BelowMiddle

namespace IndexGeometry.TOP08.BelowMiddle
open NormalPiSpec NormalSpec PDSpec P202.Cellular KernelGeneratorsSpec
open JointTopology.Homotopy HRel.Spec C1_2.Spec P202Specs.Topology
open P202.Topology.MappingCylinder DeckSpec
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

variable {X : TopCat.{0}} {Y : Set X} {n : ℕ} {z : H Y n} {ξ : Oriented X} {x : X}

abbrev Cubes (B : Based z ξ x) (k : ℕ) :=
  relativeCube k _ (KernelGeneratorsSpec.base B.L.R.f B.m)

abbrev Classes (B : Based z ξ x) (k : ℕ) :=
  relativePi k _ (KernelGeneratorsSpec.base B.L.R.f B.m)

lemma translate (B : Based z ξ x) {k : ℕ} (p : Path B.m B.m) (b : Cubes B k) :
    ∃ a : Cubes B k, along (f := B.L.R.f) p a b := by
  let d := p.map (bottom_closedEmbedding B.L.R.f).isEmbedding.toHomeomorph.continuous
  let h := C1_3.move d.symm b
  refine ⟨C1_3.push d.symm b,h.toHomotopy.symm,?_⟩
  intro t
  have ht := h.trace (unitInterval.symm t)
  exact ⟨fun u hu => (ht.1 u hu).trans (by simp [d]),ht.2⟩

/-- A finite list suffices to test vanishing in any subgroup invariant
under moving the marked face. This includes the case of relative π₂. -/
theorem finiteTest [CWStructure X] [ConnectedSpace X] (fin : Finite (Σ k, Cell X k))
    (B : Based z ξ x) (k : ℕ) (hb : Stage B (k+1)) :
    ∃ (L : Group (Classes B (k+1))) (s : Finset (Classes B (k+1))), letI := L
      laws L ∧ ∀ H : Subgroup (Classes B (k+1)), (∀ a ∈ s, a ∈ H) →
        (∀ (p : Path B.m B.m) (a b : Cubes B (k+1)),
          along (f := B.L.R.f) p a b → cls b ∈ H → cls a ∈ H) → H = ⊤ := by
  have := B.conn
  have hf : finiteType X := ⟨X,_,_,fin,⟨ContinuousMap.HomotopyEquiv.refl X⟩⟩
  obtain ⟨U,V,tU,tV,cU,cV,fU,fV,h,j,g,hg,hom,hj,C,D,K,u,hu,hu',hv,hK,
    e,L,hl,he,ha⟩ := KernelGenerators.generators B.L.R.f B.m k
      (manifoldFinite _ B.L.R.compact) hf hb.1 hb.2
  let := L
  obtain ⟨s,hs⟩ := finiteOrbitTest (G := Pi1 V (j (B.L.R.f B.m))) e he
  refine ⟨L,s,hl,?_⟩
  intro H hS hmove
  apply hs H hS
  intro r b hmem
  obtain ⟨r',rfl⟩ := hj.surjective r
  obtain ⟨w,rfl⟩ := hb.1.surjective r'
  obtain ⟨p,rfl⟩ := P202.Topology.loopClass_surjective w
  obtain ⟨b',rfl⟩ := Quotient.mk_surjective b
  obtain ⟨a,h⟩ := translate B p b'
  rw [← ha p a b' h,Equiv.symm_apply_apply]
  exact hmove p a b' h hmem


def Stable {B : Based z ξ x} {k : ℕ} [Group (Classes B (k+1))]
    (H : Subgroup (Classes B (k+1))) : Prop :=
  ∀ (p : Path B.m B.m) (a b : Cubes B (k+1)),
    along (f := B.L.R.f) p a b → cls b ∈ H → cls a ∈ H

lemma stableBot (B : Based z ξ x) (k : ℕ) [L : Group (Classes B (k+1))]
    (hL : laws L) : Stable (B := B) (k := k) ⊥ := by
  intro p a b ab hb
  let d : Path (KernelGeneratorsSpec.base B.L.R.f B.m) (KernelGeneratorsSpec.base B.L.R.f B.m) := p.map (bottom_closedEmbedding B.L.R.f).isEmbedding.toHomeomorph.continuous
  let E := C1_3.changePoint (n := k+1) d
  have rel : C1_3.Spec.Relative d E := fun _ _ H => C1_3.moved H
  have mul := ((C1_3.compatibility _ _ _ _ d).2.2 k E rel).2 L L hL hL
  have one : E 1 = 1 := by
    have h := mul 1 1
    rw [one_mul] at h
    exact (mul_left_cancel ((mul_one (E 1)).trans h)).symm
  obtain ⟨H,h⟩ := ab
  have he : E (cls a) = cls b := rel a b ⟨H,h⟩
  exact E.injective (he.trans ((show cls b = 1 from hb).trans one.symm))

/-- The comparison needed for a single surgery in degree k+2. -/
def KillOne (z : H Y n) (ξ : Oriented X) (x : X) : Prop :=
  ∀ k : ℕ, k+2 ≤ n/2 → ∀ B : Based z ξ x, Stage B (k+1) →
    ∀ L : Group (Classes B (k+1)), letI := L
    laws L → ∀ a : Classes B (k+1),
    ∃ D : Based z ξ x, Bord B.L D.L ∧ Stage D (k+1) ∧
      ∃ N : Group (Classes D (k+1)), letI := N
      laws N ∧ ∃ f : Classes B (k+1) →* Classes D (k+1),
        Function.Surjective f ∧ f a = 1 ∧
        ∀ H : Subgroup (Classes D (k+1)), Stable H → Stable (H.comap f)

theorem killList (step : KillOne z ξ x) (k : ℕ) (hk : k+2 ≤ n/2)
    (B : Based z ξ x) (hb : Stage B (k+1)) [L : Group (Classes B (k+1))]
    (hL : laws L) (s : List (Classes B (k+1))) :
    ∃ D : Based z ξ x, Bord B.L D.L ∧ Stage D (k+1) ∧
      ∃ N : Group (Classes D (k+1)), letI := N
      laws N ∧ ∃ f : Classes B (k+1) →* Classes D (k+1),
        Function.Surjective f ∧ (∀ a ∈ s, f a = 1) ∧ Stable f.ker := by
  generalize hlen : s.length = l
  induction l generalizing B with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp hlen
    refine ⟨B,⟨.product _⟩,hb,L,hL,MonoidHom.id _,Function.surjective_id,by simp,?_⟩
    rw [(MonoidHom.ker_eq_bot_iff (MonoidHom.id _)).mpr Function.injective_id]
    exact stableBot B k hL
  | succ l ih =>
    cases s with
    | nil => simp at hlen
    | cons a s =>
      obtain ⟨C',⟨u⟩,hc,M,hm,f,hf,fa,st⟩ := step k hk B hb L hL a
      let := M
      obtain ⟨D,⟨v⟩,hd,N,hn,g,hg,gs,sg⟩ :=
        ih C' hc hm (s.map f) (by simpa using hlen)
      let := N
      refine ⟨D,⟨.glue u v⟩,hd,N,hn,g.comp f,hg.comp hf,?_,st g.ker sg⟩
      intro b h
      rcases List.mem_cons.mp h with rfl|h
      · simp [fa]
      · exact gs _ (List.mem_map_of_mem h)


open private bottomHomeo from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.KernelGenerators
open private localPath from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.NormalPiJoin

theorem improve [CWStructure X] [ConnectedSpace X] (fin : Finite (Σ k, Cell X k))
    (step : KillOne z ξ x) : Improvement z ξ x := by
  intro k hk hbound B hb
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨L,s,hL,test⟩ := finiteTest fin B k hb
    let := L
    obtain ⟨D,w,hd,N,_,f,hf,hs,hst⟩ := killList step k hbound B hb hL s.toList
    let := N
    have eq := test f.ker (fun a ha => hs a (Finset.mem_toList.mpr ha)) hst
    have tr (a : Classes D (k+1)) : a = 1 := by
      obtain ⟨b,rfl⟩ := hf a
      exact (show b ∈ f.ker by rw [eq]; trivial)
    let : Subsingleton (Classes D (k+1)) := ⟨fun a b => (tr a).trans (tr b).symm⟩
    let := localPath D.L.R.M
    let := pathConnectedSpace_iff_connectedSpace.mpr D.conn
    let := (bottomHomeo D.L.R.f).pathConnectedSpace
    refine ⟨D,w,hd.1,hd.2.1,?_⟩
    intro j hj a
    by_cases hj' : j+1 ≤ k+1
    · exact hd.2.2 j hj' a
    obtain rfl : j = k+1 := by omega
    exact (C1_3.changePoint (n := k+1) (PathConnectedSpace.somePath a
      (KernelGeneratorsSpec.base D.L.R.f D.m))).injective.subsingleton

open NormalMapSpec BelowMiddleSpec
def SurgeryStep : Prop :=
  ∀ {X : TopCat.{0}} [CWStructure X] [ConnectedSpace X] {Y : Set X} {n : ℕ}
    {z : H Y n} {ξ : Oriented X} {x : X}, 5 ≤ n → Finite (Σ k, Cell X k) → KillOne z ξ x

theorem closedOfStep (step : SurgeryStep) : BelowMiddleSpec.closed := by
  intro T _ _ m c hm h R
  obtain ⟨t⟩ := (inferInstance : Nonempty T)
  exact ofImprovement hm h.1 h.2 R t (improve h.1 (step hm h.1))

theorem relativeOfStep (step : SurgeryStep) : BelowMiddleSpec.relative := by
  intro T _ _ A m c hm h R
  obtain ⟨t⟩ := (inferInstance : Nonempty T)
  exact ofImprovement hm h.1 h.2.1 R t (improve h.1 (step hm h.1))

end IndexGeometry.TOP08.BelowMiddle

namespace IndexGeometry.TOP08.BelowMiddle
open NormalPiSpec NormalSpec PDSpec JointTopology.Homotopy HMarkedDisk.Spec
open P202.Topology.MappingCylinder Surgery NormalPiHandleSpec
open private bottomHomeo from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.KernelGenerators
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {X : TopCat.{0}} {Y : Set X} {n : ℕ} {z : H Y n} {ξ : Oriented X} {x : X}

theorem realizeCube (B : Based z ξ x) {p : ℕ} (hp : p+1 ≤ n/2)
    (a : Cubes B p) :
    ∃ (d : HMarkedDisk.Spec.Chart p) (_ : good d) (K : Level z ξ) (h : Move p B.L K)
      (F : C(unitInterval × S p,B.L.R.M)) (G : C(unitInterval × CoreSpec.Disk (p+1),X)),
      (∀ s, bottom B.L.R.f (F (0,s)) = HMarkedDisk.Spec.forget d a (CoreSpec.rim s)) ∧
      (∀ s, F (1,s) = core h.a s) ∧
      (∀ u, G (0,u) = retract B.L.R.f (HMarkedDisk.Spec.forget d a u)) ∧
      (∀ u, G (1,u) = h.ext.g (disk u,center h.r)) ∧
      ∀ t s, G (t,CoreSpec.rim s) = B.L.R.f (F (t,s)) := by
  obtain ⟨d,hd⟩ := HMarkedDisk.charts p
  have hm := ((HMarkedDisk.comparison p d hd _ _ _).1 a).2
  let f := B.L.R.f
  let r : C(S p,Set.range (bottom f)) :=
    ⟨fun s => ⟨HMarkedDisk.Spec.forget d a (CoreSpec.rim s),hm (show CoreSpec.rim s ∈ HMarkedDisk.Spec.rim p from s.property)⟩,
      ((HMarkedDisk.Spec.forget d a).continuous.comp
        (show Continuous (CoreSpec.rim (q := p+1)) from
          continuous_subtype_val.subtype_mk _)).subtype_mk _⟩
  let e := bottomHomeo f
  let l : C(S p,B.L.R.M) := ⟨e.symm ∘ r,e.symm.continuous.comp r.continuous⟩
  have eq (s : S p) : bottom f (l s) = HMarkedDisk.Spec.forget d a (CoreSpec.rim s) :=
    congrArg Subtype.val (e.apply_symm_apply (r s))
  let c : CoreSpec.ClassData B.L.R (p+1) :=
    ⟨l,(retract f).comp (HMarkedDisk.Spec.forget d a),fun s => congrArg (retract f) (eq s).symm⟩
  obtain ⟨K,h,F,G,h₀,h₁,h₂,h₃,h₄⟩ := realizeDisk B.L hp c
  exact ⟨d,hd,K,h,F,G,fun s => (congrArg (bottom f) (h₀ s)).trans (eq s),h₁,h₂,h₃,h₄⟩

end IndexGeometry.TOP08.BelowMiddle

namespace IndexGeometry.TOP08.BelowMiddle
open P202.Cellular P202.Cellular.DiskAttachment P202.Topology.DiskAttachmentProof
open Topology Set
open scoped unitInterval
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {U : Type} [TopologicalSpace U] {n : ℕ} (a : C(Sphere n,U))
local notation "W" => P202.Cellular.DiskAttachment.Space a

private lemma outside (x : U) : inclusion a x ∉ diskOpen a := by
  rintro ⟨p,hp⟩
  cases (quotientMap_eq_interior_iff a (.inl x) p).mp hp.symm

/-- Radial compression in the punctured open cell descends through the attaching
relation since the radial homotopy fixes the entire rim. -/
lemma puncture [T2Space W] (p : OpenDisk n) :
    ∃ R : C({y : W // y ≠ P202.Topology.DiskAttachmentProof.interiorMap a p} × I,W),
      (∀ y, R (y,0) = y.val) ∧ (∀ y, R (y,1) ∈ range (inclusion a)) ∧
      ∀ y t, y.val ∈ range (inclusion a) → R (y,t) = y.val := by
  obtain ⟨D,d0,dr,d1⟩ := P202.Topology.CellularApproximation.puncturedDiskDeformation n p
  let S : Set W := {y | y ≠ P202.Topology.DiskAttachmentProof.interiorMap a p}
  have ho : IsOpen S := isClosed_singleton.isOpen_compl
  let Q : C(↥(quotientMap a ⁻¹' S),S) := ⟨S.restrictPreimage (quotientMap a),continuous_quotient_mk'.restrictPreimage⟩
  have hQ : IsQuotientMap Q := isQuotientMap_quotient_mk'.restrictPreimage_isOpen ho
  have ne (u : Disk n) (hu : P202.Cellular.DiskAttachment.characteristic a u ∈ S) : u.val ≠ p.val := by
    intro h
    exact hu (congrArg (P202.Cellular.DiskAttachment.characteristic a) (Subtype.ext h))
  let L : C(U,C(I,W)) := ⟨fun x => ContinuousMap.const _ (inclusion a x),
    (ContinuousMap.continuous_const').comp (inclusion a).continuous⟩
  let R := ((P202.Cellular.DiskAttachment.characteristic a).comp D).curry
  let T := P202.Topology.subtypeSumHomeomorph
    (fun u : U ⊕ Disk n => quotientMap a u ∈ S)
  let F : C(↥(quotientMap a ⁻¹' S),C(I,W)) :=
    ⟨Sum.elim (fun x => L x.val) (fun u => R ⟨u.val,ne u.val u.property⟩) ∘ T,
      (continuous_sum_dom.mpr ⟨L.continuous.comp continuous_subtype_val,
        R.continuous.comp (continuous_subtype_val.subtype_mk _)⟩).comp T.continuous⟩
  have fac : Function.FactorsThrough F Q := by
    have aux : ∀ u v, setoid a u v → ∀ hu hv, F ⟨u,hu⟩ = F ⟨v,hv⟩ := by
      intro u v h
      induction h with
      | rel u v h =>
        cases h with
        | glue s =>
          intro hu hv
          apply ContinuousMap.ext
          intro t
          change inclusion a (a s) = P202.Cellular.DiskAttachment.characteristic a (D (⟨boundaryInclusion n s,ne _ hv⟩,t))
          have er := dr ⟨boundaryInclusion n s,ne _ hv⟩ t (mem_sphere_zero_iff_norm.mp s.property)
          exact (glue a s).trans (congrArg (P202.Cellular.DiskAttachment.characteristic a) er.symm)
      | refl => intros; rfl
      | symm _ _ _ ih => exact fun hu hv => (ih hv hu).symm
      | trans u v w h _ ih jh =>
        intro hu hw
        have e : quotientMap a u = quotientMap a v := Quotient.sound h
        have hv : quotientMap a v ∈ S := e ▸ (show quotientMap a u ∈ S from hu)
        exact (ih hu hv).trans (jh hv hw)
    exact fun u v h => aux _ _ (Quotient.exact (congrArg Subtype.val h)) _ _
  let G := hQ.lift F fac
  have eq (u) : G (Q u) = F u := DFunLike.congr_fun (hQ.lift_comp F fac) u
  refine ⟨G.uncurry,?_,?_,?_⟩
  · intro y
    obtain ⟨⟨u,hu⟩,rfl⟩ := hQ.surjective y
    change G (Q ⟨u,hu⟩) 0 = (Q ⟨u,hu⟩).val
    rw [eq]
    cases u with
    | inl => rfl
    | inr u => exact congrArg (P202.Cellular.DiskAttachment.characteristic a) (d0 ⟨u,ne u hu⟩)
  · intro y
    obtain ⟨⟨u,hu⟩,rfl⟩ := hQ.surjective y
    change G (Q ⟨u,hu⟩) 1 ∈ range (inclusion a)
    rw [eq]
    cases u with
    | inl x => exact ⟨x,rfl⟩
    | inr u =>
      let v := (⟨u,ne u hu⟩ : {u : Disk n // u.val ≠ p.val})
      let s : Sphere n := ⟨(D (v,1)).val,mem_sphere_zero_iff_norm.mpr (d1 v)⟩
      exact ⟨a s,glue a s⟩
  · rintro ⟨_,hy⟩ t ⟨x,rfl⟩
    change G (Q ⟨.inl x,hy⟩) t = _
    rw [eq]
    rfl

open JointTopology.Homotopy HRel.Spec HMarkedDisk.Spec

open private nullDisk from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCWStep

theorem cellConnected [T2Space W] {k : ℕ} (hk : k < n) :
    relativeConnected k (range (inclusion a)) := by
  have compress {m : ℕ} (hm : m < n) (f : C(Disk m,W)) :
      ∃ g : C(Disk m,W), range g ⊆ range (inclusion a) ∧
        Nonempty (f.HomotopyRel g (f ⁻¹' range (inclusion a))) := by
    obtain ⟨g,H,p,h0,h1,fix,miss⟩ := P202.Topology.avoidHigherCell m n hm
      (diskOpen a) (diskOpen_isOpen a)
      (Homeomorph.unitBall.trans (diskOpenHomeomorph a)) f
    obtain ⟨v,hv⟩ := p.property
    obtain ⟨R,r0,r1,rf⟩ := puncture a v
    let l : C(Disk m,{y : W // y ≠ P202.Topology.DiskAttachmentProof.interiorMap a v}) :=
      ⟨_,g.continuous.subtype_mk (fun u => by rw [hv]; exact miss u)⟩
    let T := R.comp (l.prodMap (ContinuousMap.id I))
    let j : C(Disk m,W) := ⟨fun u => T (u,1),T.continuous.comp
      (continuous_id.prodMk continuous_const)⟩
    have fixed (u) (hu : f u ∈ range (inclusion a)) (t : I) : H (u,t) = f u := by
      apply fix
      obtain ⟨x,hx⟩ := hu
      rw [← hx]
      exact outside a x
    let A := f ⁻¹' range (inclusion a)
    let P : f.HomotopyRel g A :=
      ⟨⟨⟨fun u => H u.swap,H.continuous.comp continuous_swap⟩,h0,h1⟩,
        fun t u hu => fixed u hu t⟩
    let Q : g.HomotopyRel j A :=
      ⟨⟨⟨fun u => T u.swap,T.continuous.comp continuous_swap⟩,fun u => r0 (l u),fun _ => rfl⟩,
        fun t u hu => rf (l u) t (by
          change g u ∈ range (inclusion a)
          rw [← h1 u,fixed u hu]
          exact hu)⟩
    exact ⟨j,by rintro _ ⟨u,rfl⟩; exact r1 (l u),⟨P.trans Q⟩⟩
  constructor
  · intro y
    let u : Disk 0 := ⟨0,Metric.mem_closedBall_self zero_le_one⟩
    obtain ⟨g,hg,⟨H⟩⟩ := compress (m := 0) (by omega) (ContinuousMap.const _ y)
    exact ⟨⟨g u,hg (mem_range_self u)⟩,⟨H.toHomotopy.evalAt u⟩⟩
  intro i hi x
  obtain ⟨d,hd⟩ := HMarkedDisk.charts i
  have zero (b : relativePi i _ x) : b = constantClass i _ x := by
    induction b using Quotient.inductionOn with
    | _ b =>
      let f := HMarkedDisk.Spec.forget d b
      obtain ⟨g,hg,⟨H⟩⟩ := compress (m := i+1) (by omega) f
      apply nullDisk hd b g (fun u => hg (mem_range_self u))
      exact ⟨⟨H.toHomotopy,fun t u hu => H.eq_fst t
        (show u ∈ f ⁻¹' range (inclusion a) from
          ((HMarkedDisk.comparison i d hd _ _ x).1 b).2 hu)⟩⟩
  exact ⟨fun b c => (zero b).trans (zero c).symm⟩

end IndexGeometry.TOP08.BelowMiddle

namespace IndexGeometry.TOP08.BelowMiddle
open Set Topology Surgery Surgery.Effects
open P202.Cellular.DiskAttachment
open private cellMap from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result2_5
variable {M : Geometry.Space} {p r : ℕ} (A : Datum M p r)

lemma cellLegs : IsClosedEmbedding (base A) ∧ IsClosedEmbedding (cellMap A) := by
  have emb : IsClosedEmbedding (core A) :=
    (attach A).continuous.isClosedEmbedding (fun _ _ e =>
      congrArg Prod.fst (A.embedding.injective e))
  exact Rounding.closed_legs emb (Rounding.edge_closed p)

lemma cellHausdorff : T2Space (Cell A) := by
  obtain ⟨hl,hr⟩ := cellLegs A
  apply t2_iff_isClosed_diagonal.mpr
  let Δ := fun y : Cell A => (y,y)
  have closed {Z : Type} [TopologicalSpace Z] [T2Space Z] {f : Z → Cell A}
      (h : IsClosedEmbedding f) : IsClosed (Δ '' range f) := by
    have eq : Δ '' range f = Prod.map f f '' diagonal Z := by
      ext z
      constructor
      · rintro ⟨_,⟨u,rfl⟩,rfl⟩
        exact ⟨(u,u),rfl,rfl⟩
      · rintro ⟨⟨u,v⟩,(e : u = v),rfl⟩
        subst v
        exact ⟨f u,mem_range_self _,rfl⟩
    rw [eq]
    exact (h.prodMap h).isClosedMap _ isClosed_diagonal
  have cover : range (base A) ∪ range (cellMap A) = univ := by
    apply eq_univ_of_forall
    intro z
    induction z using Quot.inductionOn with
    | _ w =>
      cases w with
      | inl x => exact Or.inl ⟨x,rfl⟩
      | inr y => exact Or.inr ⟨y,rfl⟩
  have h := (closed hl).union (closed hr)
  rw [← image_union,cover,image_univ] at h
  have eq : diagonal (Cell A) = range Δ := by
    ext ⟨x,y⟩
    change x = y ↔ ∃ z, (z,z) = (x,y)
    simp
  exact eq.symm ▸ h

theorem attachmentConnected :
    JointTopology.Homotopy.HRel.Spec.relativeConnected p (range (inclusion (attach A))) := by
  have := cellHausdorff A
  have := (compareCell A).isEmbedding.t2Space
  exact cellConnected _ (Nat.lt_succ_self p)

end IndexGeometry.TOP08.BelowMiddle

namespace IndexGeometry.TOP08.BelowMiddle
open Set Topology Surgery Surgery.Effects JointTopology.Homotopy HRel.Spec
open P202.Cellular.DiskAttachment
open private weakOf from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.KernelGenerators
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

lemma transfer {Z U V : Type} [TopologicalSpace Z] [TopologicalSpace U] [TopologicalSpace V]
    {i : Z → U} {j : Z → V} (hi : IsEmbedding i) (hj : IsEmbedding j)
    (e : ContinuousMap.HomotopyEquiv U V) (h : ∀ z, e (i z) = j z)
    {k : ℕ} (hc : relativeConnected k (range i)) : relativeConnected k (range j) := by
  have maps : MapsTo e.toFun (range i) (range j) := by
    rintro _ ⟨z,rfl⟩
    exact ⟨z,(h z).symm⟩
  let a := hi.toHomeomorph.symm.trans hj.toHomeomorph
  have eq : HRelWeak.Spec.restriction e.toFun maps = a.toHomotopyEquiv.toFun := by
    apply ContinuousMap.ext
    rintro ⟨_,z,rfl⟩
    apply Subtype.ext
    change e (i z) = j (hi.toHomeomorph.symm (hi.toHomeomorph z))
    rw [Homeomorph.symm_apply_apply,h]
  constructor
  · intro y
    obtain ⟨u,hu⟩ := hc.1 (e.invFun y)
    obtain ⟨H⟩ := e.right_inv
    exact ⟨⟨e u,maps u.property⟩,Joined.trans ⟨(H.evalAt y).symm⟩ (hu.map e.continuous)⟩
  intro m hm
  rintro ⟨_,z,rfl⟩
  let u : range i := ⟨i z,mem_range_self z⟩
  have := hc.2 m hm u
  exact (HRelWeak.comparison e.toFun maps (weakOf e) (eq.symm ▸ weakOf a.toHomotopyEquiv)
    u ⟨j z,mem_range_self z⟩ (h z) m).surjective.subsingleton

variable {M : Geometry.Space} {p r : ℕ} (A : Datum M p r)

theorem incomingConnected : relativeConnected p (range (incoming A)) := by
  have hi : IsEmbedding (inclusion (attach A)) :=
    (compareCell A).symm.isEmbedding.comp (cellLegs A).1.isEmbedding
  exact transfer hi (Rounding.incoming_closed A).isEmbedding (compareTrace A)
    (fun _ => rfl) (attachmentConnected A)

theorem outgoingConnected {G : Germs A} (P : Presentation A G)
    (h : Surgery.Normal.Indices A P) : relativeConnected r (range (outgoingMap A)) := by
  obtain ⟨B,e,_,he,_⟩ := h.2
  have eq : range (outgoingMap A) = range (fun z => outgoingMap A (P.level.symm z)) := by
    rw [← Function.comp_def,range_comp,P.level.symm.surjective.range_eq,image_univ]
  rw [eq]
  apply transfer (Rounding.incoming_closed B).isEmbedding
    ((Rounding.outgoing_closed A).isEmbedding.comp P.level.symm.isEmbedding)
    e.toHomotopyEquiv _ (incomingConnected B)
  intro z
  simpa using he (P.level.symm z)

end IndexGeometry.TOP08.BelowMiddle

namespace IndexGeometry.TOP08.BelowMiddle
open JointTopology.Homotopy HRel.Spec C1_2.Spec C1_4.Spec P202Specs.Topology Function
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {U V : Type} [TopologicalSpace U] [TopologicalSpace V] {A : Set U} {B : Set V}

abbrev pointed (f : C(U,V)) (x : U) : PointedMap U V x (f x) := ⟨f,rfl⟩

/-- The two four-lemma comparisons use different ranges on the subspace.
The ambient map will be a map between cylinders over the same target. -/
theorem relativeComparison (F : C(U,V)) (h : Set.MapsTo F A B)
    (hw : HPi.Spec.weakEquivalence F) (x : A) (n : ℕ) :
    let i := pointed (HRelWeak.Spec.restriction F h) x
    let g := HRel.Spec.induced (n+1) F h (x := x) (y := i.map x) rfl
    (Surjective (higherInduced n i) → Surjective g) ∧
    (Surjective (higherInduced (n+1) i) → Injective (higherInduced n i) → Injective g) := by
  intro i g
  let y := i.map x
  let u := pointed F x.val
  obtain ⟨L,hL,oL,_,_,_,_,_,_,bL⟩ := C1_2.groups U A x n
  obtain ⟨N,hN,oN,_,_,_,_,_,_,bN⟩ := C1_2.groups V B y n
  let := L
  let := N
  obtain ⟨j,hj⟩ := (C1_2.inclusion U A x).2 n L hL
  obtain ⟨l,hl⟩ := (C1_2.inclusion V B y).2 n N hN
  obtain ⟨_,_,_,_,_,nat,mul⟩ := C1_2.naturality U V A B x y F h rfl
  let f := MonoidHom.mk' g (mul n L N hL hN)
  let b := MonoidHom.mk' (boundary (x := x) n) bL
  let c := MonoidHom.mk' (boundary (x := y) n) bN
  have sq : c.comp f = (higherInduced n i).comp b := by
    ext1 a
    obtain ⟨a,rfl⟩ := Quotient.exists_rep a
    rfl
  have left : l.comp (higherInduced (n+1) u) = f.comp j :=
    MonoidHom.ext fun a => (nat _ j l hj hl a).symm
  have inc := (C1_4.naturalIncl U V A B x y u i (fun _ => rfl)).1
  constructor
  · intro hs
    exact MonoidHom.surjective_of_surjective_of_surjective_of_injective
      j b (higherInduced n (incl x)) l c (higherInduced n (incl y))
      (higherInduced (n+1) u) f (higherInduced n i) (higherInduced n u)
      left sq (MonoidHom.ext fun a => (inc _ a).symm)
      (fun a => (C1_4.atSubspace a).symm)
      (fun a => ((C1_4.exactGroups V B y n).2.2 l hl a).symm)
      (fun a => (C1_4.atSubspace a).symm)
      (hw.2 _ x.val).surjective hs (hw.2 _ x.val).injective
  · intro hs hi
    refine MonoidHom.injective_of_surjective_of_injective_of_injective
      (higherInduced (n+1) (incl x)) j b (higherInduced (n+1) (incl y)) l c
      (higherInduced (n+1) i) (higherInduced (n+1) u) f (higherInduced n i)
      (MonoidHom.ext fun a => (inc _ a).symm) left sq ?_
      (fun a => ((C1_4.exactGroups U A x n).2.2 j hj a).symm) ?_
      hs (hw.2 _ x.val).injective hi
    · intro a
      rw [(C1_4.exactGroups U A x (n+1)).2.1 j hj a,oL]
    · intro a
      rw [(C1_4.exactGroups V B y (n+1)).2.1 l hl a,oN]

lemma inclSurj {k : ℕ} (hc : relativeConnected k A) (x : A) (n : ℕ)
    (hn : n+1 ≤ k) : Surjective (higherInduced n (incl x)) := by
  have := hc.2 n hn x
  intro a
  exact ((C1_4.exactGroups U A x n).2.1 _ C1_2.incFormula a).mpr
    (Subsingleton.elim _ _)

lemma inclInj {k : ℕ} (hc : relativeConnected k A) (x : A) (n : ℕ)
    (hn : n+2 ≤ k) : Injective (higherInduced n (incl x)) := by
  have := hc.2 (n+1) hn x
  rw [injective_iff_map_eq_one]
  intro a ha
  obtain ⟨r,rfl⟩ := (C1_4.atSubspace a).mpr ha
  obtain ⟨G,_,_,_,_,_,_,_,_,hm⟩ := C1_2.groups U A x n
  let := G
  exact (congrArg (boundary n) (Subsingleton.elim r 1)).trans
    (MonoidHom.mk' (boundary (x := x) n) hm).map_one

end IndexGeometry.TOP08.BelowMiddle

namespace IndexGeometry.TOP08.BelowMiddle
open JointTopology.Homotopy HRel.Spec C1_4.Spec P202Specs.Topology Function
open P202.Topology.MappingCylinder Set Topology
open private weakOf bottomHomeo from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.KernelGenerators
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {U V X : Type} [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace X]

lemma embeddedComparison (i : C(U,V)) (hi : IsEmbedding i) (x : U)
    {k : ℕ} (hc : relativeConnected k (range i)) (n : ℕ) :
    (n+1 ≤ k → Surjective (higherInduced n (pointed i x))) ∧
    (n+2 ≤ k → Injective (higherInduced n (pointed i x))) := by
  let e := hi.toHomeomorph.toHomotopyEquiv
  have eq : higherInduced n (pointed i x) =
      (higherInduced n (incl (e x))).comp (higherInduced n (pointed e.toFun x)) :=
    P202.Topology.higherInduced_comp n (pointed e.toFun x) (incl (e x))
  rw [eq]
  have h := (weakOf e).2 n x
  exact ⟨fun hn => (inclSurj hc _ _ hn).comp h.surjective,
    fun hn => (inclInj hc _ _ hn).comp h.injective⟩

structure Triangle (f : C(U,X)) (g : C(V,X)) where
  i : C(U,V)
  emb : IsEmbedding i
  comm : ∀ u, g (i u) = f u

namespace Triangle
variable {f : C(U,X)} {g : C(V,X)} (t : Triangle f g)

def lift : C(P202.Topology.MappingCylinder.Space f,P202.Topology.MappingCylinder.Space g) :=
  descend f ((cylinder g).comp (t.i.prodMap (ContinuousMap.id unitInterval))) (top g)
    (fun u => (cylinder_one g (t.i u)).trans (congrArg (top g) (t.comm u)))

theorem weak : HPi.Spec.weakEquivalence t.lift :=
  (HWeakLaws.twoOfThree (top f) t.lift).2.2 (weakOf (retractEquivalence f).symm)
    (weakOf (retractEquivalence g).symm)

theorem maps : MapsTo t.lift (range (bottom f)) (range (bottom g)) := by
  rintro _ ⟨x,rfl⟩
  exact ⟨t.i x,rfl⟩

abbrev sub := HRelWeak.Spec.restriction t.lift t.maps

theorem subEmbedding : IsEmbedding t.sub := by
  have eq : ⇑t.sub = bottomHomeo g ∘ t.i ∘ (bottomHomeo f).symm := by
    funext a
    obtain ⟨x,rfl⟩ := (bottomHomeo f).surjective a
    simp only [comp_apply,Homeomorph.symm_apply_apply]
    rfl
  rw [eq]
  exact (bottomHomeo g).isEmbedding.comp (t.emb.comp (bottomHomeo f).symm.isEmbedding)

theorem subConnected {k : ℕ} (hc : relativeConnected k (range t.i)) :
    relativeConnected k (range t.sub) := by
  have eq : range t.sub = range ((bottomHomeo g) ∘ t.i) := by
    ext y
    constructor
    · rintro ⟨a,rfl⟩
      obtain ⟨x,rfl⟩ := (bottomHomeo f).surjective a
      exact ⟨x,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨bottomHomeo f x,rfl⟩
  rw [eq]
  exact transfer t.emb ((bottomHomeo g).isEmbedding.comp t.emb)
    (bottomHomeo g).toHomotopyEquiv (fun _ => rfl) hc

abbrev onPi (x : U) (n : ℕ) :=
  HRel.Spec.induced n t.lift t.maps (x := KernelGeneratorsSpec.base f x)
    (y := KernelGeneratorsSpec.base g (t.i x)) rfl

theorem comparison {k : ℕ} (hc : relativeConnected k (range t.i)) (x : U) (n : ℕ) :
    (n+1 ≤ k → Surjective (t.onPi x (n+1))) ∧
    (n+2 ≤ k → Bijective (t.onPi x (n+1))) := by
  have h := relativeComparison t.lift t.maps t.weak (KernelGeneratorsSpec.base f x) n
  have a := embeddedComparison t.sub t.subEmbedding (KernelGeneratorsSpec.base f x)
    (t.subConnected hc)
  exact ⟨fun hn => h.1 ((a n).1 hn),
    fun hn => ⟨h.2 ((a (n+1)).1 hn) ((a n).2 hn),h.1 ((a n).1 (by omega))⟩⟩

end Triangle
end IndexGeometry.TOP08.BelowMiddle

namespace IndexGeometry.TOP08.BelowMiddle
open JointTopology.Homotopy HRel.Spec P202Specs.Topology Function
open P202.Topology.MappingCylinder Set Topology DeckSpec
open private bottomHomeo piComp from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.KernelGenerators
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {U V X Z : Type} [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace X]
  [TopologicalSpace Z]

lemma pathForward {i : U → V} (hi : Continuous i) [PathConnectedSpace U]
    {k : ℕ} (h : relativeConnected k (range i)) : PathConnectedSpace V := by
  refine ⟨⟨i (Classical.arbitrary U)⟩,?_⟩
  intro a b
  obtain ⟨⟨_,x,rfl⟩,hx⟩ := h.1 a
  obtain ⟨⟨_,y,rfl⟩,hy⟩ := h.1 b
  exact hx.trans (((PathConnectedSpace.joined x y).map hi).trans hy.symm)

lemma pathBack {i : U → V} (hi : IsEmbedding i) [PathConnectedSpace V]
    {k : ℕ} (hk : 1 ≤ k) (h : relativeConnected k (range i)) : PathConnectedSpace U := by
  let e := hi.toHomeomorph
  obtain ⟨x,_⟩ := h.1 (Classical.arbitrary V)
  have : PathConnectedSpace (range i) := by
    refine ⟨⟨x⟩,?_⟩
    intro y z
    have := h.2 0 hk y
    let p := PathConnectedSpace.somePath y.val z.val
    have eq : HPairLow.Spec.rep y (a := y) (Path.refl _) =
        HPairLow.Spec.rep y (a := z) p := Subsingleton.elim _ _
    have he := congrArg endpoint eq
    rw [HPairLow.end_rep,HPairLow.end_rep] at he
    exact Quotient.exact he
  exact e.symm.pathConnectedSpace

lemma loopsOfEmbedding (i : C(U,V)) (hi : IsEmbedding i) (x : U)
    {k : ℕ} (hc : relativeConnected k (range i)) :
    (1 ≤ k → Surjective (inducedAt i x)) ∧ (2 ≤ k → Injective (inducedAt i x)) := by
  have h := embeddedComparison i hi x hc 0
  have eq : inducedAt i x ∘ higherPiOneEquiv x =
      higherPiOneEquiv (i x) ∘ higherInduced 0 (pointed i x) :=
    funext fun a => (P202.Topology.higherPiOneNaturality U V x _ (pointed i x) a).symm
  constructor
  · intro hk
    apply Surjective.of_comp (g := higherPiOneEquiv x)
    rw [eq]
    exact (higherPiOneEquiv _).surjective.comp (h.1 hk)
  · intro hk
    apply Injective.of_comp_right _ (higherPiOneEquiv x).surjective
    rw [eq]
    exact (higherPiOneEquiv _).injective.comp (h.2 hk)

variable {f : C(U,X)} {g : C(V,X)} {j : C(Z,X)}

lemma Triangle.composeLoops (t : Triangle f g) (u : U) :
    Bijective (inducedAt f u) ↔ Bijective (inducedAt g (t.i u) ∘ inducedAt t.i u) := by
  have eq : g.comp t.i = f := ContinuousMap.ext t.comm
  have h := congrArg (fun l : C(U,X) => Bijective (inducedAt l u)) eq
  exact (iff_of_eq h.symm).trans (by rw [piComp]; rfl)

lemma compareLoops (s : Triangle f g) (t : Triangle j g) {k r : ℕ}
    (hk : 1 ≤ k) (hr : 2 ≤ r)
    (hs : relativeConnected k (range s.i)) (ht : relativeConnected r (range t.i))
    (u : U) (v : Z) (d : Path (s.i u) (t.i v)) (hf : Bijective (inducedAt f u)) :
    Bijective (inducedAt j v) := by
  have h := (s.composeLoops u).mp hf
  have a : Bijective (inducedAt g (s.i u)) :=
    ⟨h.injective.of_comp_right ((loopsOfEmbedding _ s.emb u hs).1 hk),h.surjective.of_comp⟩
  have eq : inducedAt g (s.i u) ∘ changeBasepoint d =
      changeBasepoint (d.map g.continuous) ∘ inducedAt g (t.i v) :=
    funext (P202.Topology.inducedChangeBasepoint g d)
  have b : Bijective (inducedAt g (t.i v)) := by
    apply ((changeBasepoint (d.map g.continuous)).bijective.of_comp_iff' _).mp
    rw [← eq]
    exact a.comp (changeBasepoint d).bijective
  have l := loopsOfEmbedding _ t.emb v ht
  exact (t.composeLoops v).mpr (b.comp ⟨l.2 hr,l.1 (by omega)⟩)

lemma compareLower [PathConnectedSpace Z] [PathConnectedSpace X]
    (s : Triangle f g) (t : Triangle j g) {k r : ℕ}
    (hr : k+1 ≤ r) (hs : relativeConnected k (range s.i)) (ht : relativeConnected r (range t.i))
    (u : U) (v : Z) (d : Path (s.i u) (t.i v)) (hj : Bijective (inducedAt j v))
    (hf : relativeConnected k (range (bottom f))) :
    relativeConnected k (range (bottom j)) := by
  have h := oneConnected j v hj
  refine ⟨h.1,?_⟩
  intro m hm a
  cases m with
  | zero => exact h.2 0 le_rfl a
  | succ m =>
    have := hf.2 (m+1) hm (KernelGeneratorsSpec.base f u)
    have := ((s.comparison hs u m).1 (by omega)).subsingleton
    let e : Path (KernelGeneratorsSpec.base g (s.i u)) (KernelGeneratorsSpec.base g (t.i v)) := d.map (bottomHomeo g).continuous
    have := (C1_3.changePoint (n := m+1) e).surjective.subsingleton
    have := ((t.comparison ht v m).2 (by omega)).injective.subsingleton
    have := (bottomHomeo j).pathConnectedSpace
    exact (C1_3.changePoint (n := m+1) (PathConnectedSpace.somePath a
      (KernelGeneratorsSpec.base j v))).injective.subsingleton

end IndexGeometry.TOP08.BelowMiddle

namespace IndexGeometry.TOP08.BelowMiddle
open JointTopology.Homotopy HRel.Spec C1_2.Spec P202Specs.Topology Function
open P202.Topology.MappingCylinder Set Topology DeckSpec
open private bottomHomeo from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.KernelGenerators
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {U V X : Type} [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace X]
    {A : Set U} {x y z : A} {n : ℕ}

def Motion (a : relativePi n A x) (b : relativePi n A y) : Prop :=
  ∃ d : Path x y, C1_3.send d a = b

lemma transportLaw (d : Path x y) :
    C1_3.Spec.Relative d (C1_3.changePoint (n := n) d) :=
  fun _ _ h => C1_3.moved h

lemma transportUnique (d : Path x y) (E : relativePi n A x ≃ relativePi n A y)
    (h : C1_3.Spec.Relative d E) : E = C1_3.changePoint d :=
  ((C1_3.existence.2 U A x y d n).1).unique h (transportLaw d)

lemma Motion.trans {a : relativePi n A x} {b : relativePi n A y} {c : relativePi n A z}
    (ab : Motion a b) (bc : Motion b c) : Motion a c := by
  obtain ⟨p,rfl⟩ := ab
  obtain ⟨q,rfl⟩ := bc
  have h := ((C1_3.action U n).2 A x y z p q _ _ (transportLaw p) (transportLaw q)).2.1
  exact ⟨p.trans q, (DFunLike.congr_fun (transportUnique _ _ h) a).symm⟩

lemma Motion.symm {a : relativePi n A x} {b : relativePi n A y}
    (ab : Motion a b) : Motion b a := by
  obtain ⟨p,rfl⟩ := ab
  exact ⟨p.symm,C1_3.back p a⟩

lemma sendHomotopic {p q : Path x y} (h : p.Homotopic q) (a : relativePi n A x) :
    C1_3.send p a = C1_3.send q a := by
  have he := ((C1_3.action U n).2 A x y y p (Path.refl y) _ _
    (transportLaw p) (transportLaw _)).2.2 q h
  exact DFunLike.congr_fun (transportUnique _ _ he) a

lemma liftLoop (i : C(U,V)) (u : U) (h : Surjective (inducedAt i u))
    (p : Path (i u) (i u)) : ∃ d : Path u u, (d.map i.continuous).Homotopic p := by
  obtain ⟨a,ha⟩ := h (loopClass p)
  obtain ⟨d,rfl⟩ := P202.Topology.loopClass_surjective a
  have e := (P202.Topology.inducedFormula _ _ _ _ (pointed i u) d).symm.trans ha
  exact ⟨d,Path.Homotopic.Quotient.exact (congrArg pathClass e)⟩

namespace Triangle
variable {f : C(U,X)} {g : C(V,X)} (t : Triangle f g) {u : U}
local notation "R" => relativePi n _ (KernelGeneratorsSpec.base f u)

theorem natural (d : Path (KernelGeneratorsSpec.base f u) (KernelGeneratorsSpec.base f u))
    (a : R) :
    t.onPi u n (C1_3.send d a) = C1_3.send (d.map t.sub.continuous) (t.onPi u n a) :=
  (C1_3.naturality _ _ t.lift n).2 _ _ t.maps _ _ d _ _ (transportLaw d) (transportLaw _) a

theorem pushMotion {a b : R} (ab : Motion a b) :
    Motion (t.onPi u n a) (t.onPi u n b) := by
  obtain ⟨p,rfl⟩ := ab
  exact ⟨p.map t.sub.continuous,(t.natural p a).symm⟩

theorem pullMotion {k : ℕ} (hc : relativeConnected k (range t.i)) (hk : 1 ≤ k)
    (inj : Injective (t.onPi u n)) {a b : R}
    (ab : Motion (t.onPi u n a) (t.onPi u n b)) : Motion a b := by
  obtain ⟨p,hp⟩ := ab
  let v := KernelGeneratorsSpec.base f u
  obtain ⟨d,hd⟩ := liftLoop t.sub v
    ((loopsOfEmbedding _ t.subEmbedding v (t.subConnected hc)).1 hk) p
  exact ⟨d,inj ((t.natural d a).trans ((sendHomotopic hd _).trans hp))⟩

end Triangle
end IndexGeometry.TOP08.BelowMiddle

namespace IndexGeometry.TOP08.BelowMiddle
open JointTopology.Homotopy HRel.Spec C1_2.Spec P202Specs.Topology Function
open P202.Topology.MappingCylinder Set Topology DeckSpec
open private bottomHomeo from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.KernelGenerators
open private weakOf from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.KernelGenerators
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {U V X Z : Type} [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace X]
    [TopologicalSpace Z] {f : C(U,X)} {g : C(V,X)} {j : C(Z,X)}
    {k : ℕ}

abbrev RP (f : C(U,X)) (x : U) (k : ℕ) :=
  relativePi (k+1) _ (KernelGeneratorsSpec.base f x)

lemma Triangle.mul (s : Triangle f g) (u : U) [A : Group (RP f u k)]
    [C : Group (RP g (s.i u) k)] (ha : laws A) (hc : laws C) :
    ∀ a b, s.onPi u (k+1) (a*b) = s.onPi u (k+1) a * s.onPi u (k+1) b := by
  obtain ⟨_,_,_,_,_,_,mul⟩ := C1_2.naturality _ _ _ _ (KernelGeneratorsSpec.base f u)
    (KernelGeneratorsSpec.base g (s.i u)) s.lift s.maps rfl
  exact mul k A C ha hc

lemma comparisonMap (s : Triangle f g) (t : Triangle j g)
    (u : U) (v : Z) (d : Path (s.i u) (t.i v))
    (hs : Surjective (s.onPi u (k+1))) (ht : Bijective (t.onPi v (k+1)))
    [A : Group (RP f u k)] [B : Group (RP j v k)] (ha : laws A) (hb : laws B)
    (a : RP f u k) (kill : s.onPi u (k+1) a = constantClass _ _ _) :
    ∃ φ : RP f u k →* RP j v k, Surjective φ ∧ φ a = 1 ∧
      ∀ c, Motion (s.onPi u (k+1) c) (t.onPi v (k+1) (φ c)) := by
  let x := KernelGeneratorsSpec.base g (s.i u)
  let y := KernelGeneratorsSpec.base g (t.i v)
  let e : Path x y := d.map (bottomHomeo g).continuous
  obtain ⟨C,hc,oc,_⟩ := C1_2.groups _ _ x k
  obtain ⟨D,hd,od,_⟩ := C1_2.groups _ _ y k
  let := C
  let := D
  let l := MonoidHom.mk' (s.onPi u (k+1)) (s.mul u ha hc)
  let r := MulEquiv.ofBijective (MonoidHom.mk' (t.onPi v (k+1)) (t.mul v hb hd)) ht
  let m : RP g (s.i u) k ≃* RP g (t.i v) k :=
    { C1_3.changePoint e with
      map_mul' := ((C1_3.compatibility _ _ _ _ e).2.2 k _ (transportLaw e)).2 C D hc hd }
  let φ := (m.trans r.symm).toMonoidHom.comp l
  have eq (c) : r (φ c) = m (l c) := r.apply_symm_apply _
  refine ⟨φ,(m.trans r.symm).surjective.comp hs,?_,fun c => ⟨e,(eq c).symm⟩⟩
  have h : l a = 1 := kill.trans oc
  apply r.injective
  rw [eq,h,map_one,map_one]

end IndexGeometry.TOP08.BelowMiddle

namespace IndexGeometry.TOP08.BelowMiddle
open JointTopology.Homotopy HRel.Spec C1_2.Spec P202Specs.Topology Function
open P202.Topology.MappingCylinder Set Topology DeckSpec NormalPiSpec PDSpec NormalSpec
open private bottomHomeo weakOf from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.KernelGenerators
open private loops from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HRelWeak
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {X : TopCat.{0}} {Y : Set X} {n : ℕ} {z : H Y n} {ξ : Oriented X} {x : X}
    {B D : Based z ξ x} {k : ℕ}

lemma alongMotion {p : Path B.m B.m} {a b : Cubes B k}
    (h : KernelGeneratorsSpec.along (f := B.L.R.f) p a b) : Motion (cls a) (cls b) := by
  obtain ⟨H,hH⟩ := h
  let d : Path (KernelGeneratorsSpec.base B.L.R.f B.m) (KernelGeneratorsSpec.base B.L.R.f B.m) :=
    p.map (bottomHomeo B.L.R.f).continuous
  exact ⟨d,C1_3.moved (d := d) (a := a) (b := b) ⟨H,hH⟩⟩

lemma stableMotion [L : Group (Classes B (k+1))] {H : Subgroup (Classes B (k+1))}
    (h : Stable H) {a b : Classes B (k+1)} (ab : Motion a b) (hb : b ∈ H) : a ∈ H := by
  obtain ⟨p,hp⟩ := ab
  let e := (bottomHomeo B.L.R.f).toHomotopyEquiv
  obtain ⟨d,hd⟩ := liftLoop e.toFun B.m (loops _ (weakOf e) B.m).surjective p
  obtain ⟨c,rfl⟩ := Quotient.exists_rep a
  have eq : cls (C1_3.push (d.map e.continuous) c) = b :=
    (sendHomotopic hd (cls c)).trans hp
  exact h d c _ ⟨(C1_3.move (d.map e.continuous) c).toHomotopy,
    (C1_3.move (d.map e.continuous) c).trace⟩ (eq.symm ▸ hb)

lemma stableComparison {V : Type} [TopologicalSpace V] {g : C(V,X)}
    (s : Triangle B.L.R.f g) (t : Triangle D.L.R.f g)
    {r : ℕ} (hr : 1 ≤ r) (hc : relativeConnected r (range t.i))
    (hi : Injective (t.onPi D.m (k+1)))
    [L : Group (Classes B (k+1))] [N : Group (Classes D (k+1))]
    (φ : Classes B (k+1) →* Classes D (k+1))
    (hφ : ∀ a, Motion (s.onPi B.m (k+1) a) (t.onPi D.m (k+1) (φ a)))
    (H : Subgroup (Classes D (k+1))) (h : Stable H) : Stable (H.comap φ) := by
  intro p a b ab hb
  apply stableMotion h _ (show φ (cls b) ∈ H from hb)
  exact t.pullMotion hc hr hi (((hφ _).symm.trans
    (s.pushMotion (alongMotion (B := B) ab))).trans (hφ _))

end IndexGeometry.TOP08.BelowMiddle

namespace IndexGeometry.TOP08.BelowMiddle
open JointTopology.Homotopy HRel.Spec C1_2.Spec HMarkedDisk.Spec
open P202.Topology.MappingCylinder P202.Attachments Set
open scoped unitInterval
open private delay delay_self from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HMarkedDisk
open private nullDisk from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCWStep
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {U X : Type} [TopologicalSpace U] [TopologicalSpace X] {p : ℕ}
local notation "W" => P202.Topology.MappingCylinder.Space

abbrev spherePoint (u : D p) (hu : ‖u.val‖ = 1) : CoreSpec.Sphere (p+1) :=
  ⟨u.val,mem_sphere_zero_iff_norm.mpr hu⟩

/-- Push the interior to the top of the mapping cylinder while keeping
the boundary at the bottom. The squeezed annulus records the boundary. -/
lemma pad (g : C(U,X)) (a : C(D p,W g)) :
    ∃ b : C(D p,W g), a.HomotopicRel b (rim p) ∧
      ∀ u : D p, let v := (cylinderRetract (p+1) (1,u)).val
        b u = slideAt g (delay 1 v.1) (a v.2) := by
  let R := cylinderRetract (p+1)
  let K : C(I × D p,W g) :=
    ⟨fun z => slideAt g (delay z.1 (R z).val.1) (a (R z).val.2), by
      refine (continuous_slide g).comp (f := fun z : I × D p =>
        (delay z.1 (R z).val.1,a (R z).val.2)) ?_
      unfold delay
      fun_prop⟩
  have fix (t : I) (u : D p) (h : t = 0 ∨ u ∈ rim p) : K (t,u) = a u := by
    have e : (R (t,u)).val = (t,u) :=
      cylinderSqueeze_fixed _ _ _ (h.imp_right fun hu => mem_sphere_zero_iff_norm.mp hu)
    change slideAt g (delay t (R (t,u)).val.1) (a (R (t,u)).val.2) = _
    rw [e,delay_self]
    exact (slide g).apply_zero _
  exact ⟨K.curry 1,⟨{ toFun := K
                      continuous_toFun := K.continuous
                      map_zero_left := fun u => fix _ u (.inl rfl)
                      map_one_left := fun _ => rfl
                      prop' := fun t u hu => fix t u (.inr hu) }⟩,fun _ => rfl⟩

lemma diskMotion (g : C(U,X)) (a b : C(D p,W g))
    (F : C(I × CoreSpec.Sphere (p+1),U)) (G : C(I × D p,X))
    (ha : ∀ s, a (CoreSpec.rim s) = bottom g (F (0,s)))
    (hb : ∀ s, b (CoreSpec.rim s) = bottom g (F (1,s)))
    (ga : ∀ u, G (0,u) = retract g (a u))
    (gb : ∀ u, G (1,u) = retract g (b u))
    (matchRim : ∀ t s, G (t,CoreSpec.rim s) = g (F (t,s))) :
    a.HomotopicWith b (fun h => MapsTo h (rim p) (range (bottom g))) := by
  obtain ⟨a',⟨A⟩,ea⟩ := pad g a
  obtain ⟨b',⟨B⟩,eb⟩ := pad g b
  let r : C((I × D p),I × D p) :=
    ⟨fun z => (cylinderRetract (p+1) (1,z.2)).val,
      ((cylinderRetract (p+1)).continuous.comp
        (continuous_const.prodMk continuous_snd)).subtype_val⟩
  let S : Set (I × D p) := {z | (r z).1 = 0}
  let L : Set (I × D p) := {z | ‖(r z).2.val‖ = 1}
  have cs : IsClosed S := isClosed_eq r.continuous.fst continuous_const
  have cl : IsClosed L := isClosed_eq r.continuous.snd.subtype_val.norm continuous_const
  have cov : S ∪ L = univ := eq_univ_of_forall fun z =>
    (cylinderRetract (p+1) (1,z.2)).property
  let left : C(S,W g) := ⟨fun z => top g (G (z.val.1,(r z.val).2)),by fun_prop⟩
  let right : C(L,W g) :=
    ⟨fun z => slideAt g (delay 1 (r z.val).1)
      (bottom g (F (z.val.1,spherePoint (r z.val).2 z.property))), by
      refine (continuous_slide g).comp (f := fun z : L =>
        (delay 1 (r z.val).1,bottom g (F (z.val.1,spherePoint (r z.val).2 z.property)))) ?_
      unfold delay spherePoint
      fun_prop⟩
  have full (s : I) (h : s = 0) (x : W g) :
      slideAt g (delay 1 s) x = top g (retract g x) := by
    rw [h,show delay 1 0 = 1 by apply Subtype.ext; simp [delay]]
    exact (slide g).apply_one _
  have agree (z : (I × D p)) (hs : z ∈ S) (hl : z ∈ L) : left ⟨z,hs⟩ = right ⟨z,hl⟩ :=
    (congrArg (top g) (matchRim z.1 (spherePoint (r z).2 hl))).trans
      (full _ hs (bottom g (F (z.1,spherePoint (r z).2 hl)))).symm
  let K := closedPaste S L cov left right agree cs cl
  have atEnd (t : I) (c : C(D p,W g))
      (hc : ∀ s, c (CoreSpec.rim s) = bottom g (F (t,s)))
      (gc : ∀ u, G (t,u) = retract g (c u)) (u : D p) :
      K (t,u) = slideAt g (delay 1 (r (t,u)).1) (c (r (t,u)).2) := by
    rcases (show (t,u) ∈ S ∪ L by rw [cov]; trivial) with h|h
    · refine (closedPaste_left _ _ _ _ _ agree cs cl _ h).trans ?_
      exact (congrArg (top g) (gc _)).trans (full _ h _).symm
    · refine (closedPaste_right _ _ _ _ _ agree cs cl _ h).trans ?_
      exact congrArg (slideAt g _) (hc (spherePoint (r (t,u)).2 h)).symm
  have rimEnd (t : I) (u : D p) (hu : u ∈ rim p) : K (t,u) ∈ range (bottom g) := by
    have e : r (t,u) = (1,u) := cylinderSqueeze_fixed _ _ _ (.inr
      (mem_sphere_zero_iff_norm.mp hu))
    have h : (t,u) ∈ L := by
      change ‖(r (t,u)).2.val‖ = 1
      rw [e]
      exact mem_sphere_zero_iff_norm.mp hu
    let v := F (t,spherePoint (r (t,u)).2 h)
    refine ⟨v,?_⟩
    refine Eq.trans ?_ (closedPaste_right _ _ _ _ _ agree cs cl _ h).symm
    change bottom g v = slideAt g (delay 1 (r (t,u)).1) (bottom g v)
    rw [show (r (t,u)).1 = 1 from congrArg Prod.fst e,delay_self]
    exact ((slide g).apply_zero _).symm
  let P := fun h : C(D p,W g) => MapsTo h (rim p) (range (bottom g))
  have mid : a'.HomotopicWith b' P :=
    ⟨{ toFun := K
       continuous_toFun := K.continuous
       map_zero_left := fun u => (atEnd 0 a ha ga u).trans (ea u).symm
       map_one_left := fun u => (atEnd 1 b hb gb u).trans (eb u).symm
       prop' := fun t u hu => rimEnd t u hu }⟩
  have first : a.HomotopicWith a' P := by
    refine ⟨⟨A.toHomotopy,fun t u hu => ?_⟩⟩
    exact ⟨_,(ha (spherePoint u (mem_sphere_zero_iff_norm.mp hu))).symm.trans
      (A.eq_fst t hu).symm⟩
  have last : b.HomotopicWith b' P := by
    refine ⟨⟨B.toHomotopy,fun t u hu => ?_⟩⟩
    exact ⟨_,(hb (spherePoint u (mem_sphere_zero_iff_norm.mp hu))).symm.trans
      (B.eq_fst t hu).symm⟩
  exact first.trans (mid.trans last.symm)

end IndexGeometry.TOP08.BelowMiddle

namespace IndexGeometry.TOP08.BelowMiddle
open JointTopology.Homotopy HRel.Spec C1_2.Spec
open P202.Topology.MappingCylinder Set
open scoped unitInterval
open private nullDisk from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCWStep
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

lemma Triangle.project {U V X : Type} [TopologicalSpace U] [TopologicalSpace V]
    [TopologicalSpace X] {f : C(U,X)} {g : C(V,X)} (s : Triangle f g)
    (w : P202.Topology.MappingCylinder.Space f) : retract g (s.lift w) = retract f w := by
  induction w using Quot.ind with
  | _ z =>
    cases z with
    | inl u => exact s.comm u.1
    | inr => rfl

open NormalPiSpec NormalSpec PDSpec Surgery NormalPiHandleSpec
variable {X : TopCat.{0}} {Y : Set X} {n : ℕ} {z : H Y n} {ξ : Oriented X}
    {x : X} {B : Based z ξ x} {K L : Level z ξ} {p : ℕ}

def fromOld (h : Move p L K) : Triangle L.R.f h.f :=
  ⟨Surgery.start h.a,(Rounding.incoming_closed h.a).isEmbedding,fun u => h.glued.1 u 0⟩

lemma fromNew (h : Move p L K) :
    ∃ t : Triangle K.R.f h.f, relativeConnected h.r (range t.i) := by
  obtain ⟨j,_,_,_,he,_⟩ := h.realized.2
  let e := h.P.level.trans j.toHomeomorph
  let i : C(K.R.M,Surgery.Trace h.a) :=
    ⟨outgoingMap h.a ∘ e.symm,(Rounding.outgoing_closed h.a).continuous.comp e.symm.continuous⟩
  have comm (u : K.R.M) : h.f (i u) = K.R.f u := by
    obtain ⟨v,rfl⟩ := e.surjective u
    change h.f (outgoingMap h.a (e.symm (e v))) = _
    rw [e.symm_apply_apply]
    exact (he v).symm
  refine ⟨⟨i,(Rounding.outgoing_closed h.a).isEmbedding.comp e.symm.isEmbedding,comm⟩,?_⟩
  change relativeConnected h.r (range (outgoingMap h.a ∘ e.symm))
  rw [range_comp,e.symm.surjective.range_eq,image_univ]
  exact outgoingConnected h.a h.P h.indices

lemma coreKilled (a : Cubes B p) (d : HMarkedDisk.Spec.Chart p) (hd : HMarkedDisk.Spec.good d)
    (h : Move p B.L K) (F : C(I × S p,B.L.R.M)) (G : C(I × CoreSpec.Disk (p+1),X))
    (f0 : ∀ s, bottom B.L.R.f (F (0,s)) = HMarkedDisk.Spec.forget d a (CoreSpec.rim s))
    (f1 : ∀ s, F (1,s) = core h.a s)
    (g0 : ∀ u, G (0,u) = retract B.L.R.f (HMarkedDisk.Spec.forget d a u))
    (g1 : ∀ u, G (1,u) = h.ext.g (disk u,center h.r))
    (matchRim : ∀ t s, G (t,CoreSpec.rim s) = B.L.R.f (F (t,s))) :
    (fromOld h).onPi B.m p (cls a) = constantClass _ _ _ := by
  let s := fromOld h
  let b := KernelGeneratorsSpec.base h.f (s.i B.m)
  let c : relativeCube p _ b :=
    ⟨s.lift.comp a.val,admissible_comp s.lift s.maps rfl a.property⟩
  let D : C(CoreSpec.Disk (p+1),Surgery.Trace h.a) :=
    ⟨fun u => coreDisk h.a (disk u),(Rounding.trace_legs h.a).2.continuous.comp
      ((show Continuous (disk (p := p)) from continuous_subtype_val.subtype_mk _).prodMk
        continuous_const)⟩
  let E : C(I × S p,Surgery.Trace h.a) :=
    ⟨fun u => Surgery.cylinder h.a (F u,u.1),
      (Rounding.trace_legs h.a).1.continuous.comp (F.continuous.prodMk continuous_fst)⟩
  have edgeEq (v : S p) : E (1,v) = D (CoreSpec.rim v) := by
    change Surgery.cylinder h.a (F (1,v),1) = _
    rw [f1]
    exact Quot.sound ⟨(v,center h.r),rfl,rfl⟩
  have H := diskMotion h.f (HMarkedDisk.Spec.forget d c) ((bottom h.f).comp D) E G
    (fun v => congrArg s.lift (f0 v).symm)
    (fun v => congrArg (bottom h.f) (edgeEq v).symm)
    (fun u => (g0 u).trans (s.project _).symm)
    (fun u => (g1 u).trans (h.glued.2 _).symm)
    (fun t v => (matchRim t v).trans (h.glued.1 (F (t,v)) t).symm)
  obtain ⟨l,hl,Hl⟩ := HMarkedDisk.compression p _ (range (bottom h.f))
    (HMarkedDisk.Spec.forget d c) ⟨(bottom h.f).comp D,by
      rintro _ ⟨u,rfl⟩; exact ⟨D u,rfl⟩,H⟩
  exact nullDisk hd c l (fun u => hl (mem_range_self u)) Hl

end IndexGeometry.TOP08.BelowMiddle

namespace IndexGeometry.TOP08.BelowMiddle
open JointTopology.Homotopy HRel.Spec C1_2.Spec P202Specs.Topology Function
open P202.Topology.MappingCylinder Set Topology DeckSpec NormalPiSpec PDSpec NormalSpec
open private localPath from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.NormalPiJoin
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000

/-- A single core kills its specified class, including when the core is a
2-disk. The incoming loop map is onto and its composite with the trace
label is bijective. The outgoing loop map is already bijective. -/
theorem surgeryStep : SurgeryStep := by
  intro X _ _ Y n z ξ x _ _ k hk B hb L
  let := L
  intro hL a
  obtain ⟨b,rfl⟩ := Quotient.exists_rep a
  obtain ⟨d,hd,K,h,F,G,f0,f1,g0,g1,m⟩ := realizeCube B hk b
  let s := fromOld h
  have hs : relativeConnected (k+1) (range s.i) := incomingConnected h.a
  obtain ⟨t,ht⟩ := fromNew h
  have hr : k+2 ≤ h.r := by
    have eq := h.a.dim
    rw [B.L.R.dim] at eq
    omega
  have := localPath B.L.R.M
  have := pathConnectedSpace_iff_connectedSpace.mpr B.conn
  have := (Covering.cw X).2.1
  have := pathForward s.i.continuous hs
  have := pathBack t.emb (by omega) ht
  let v := Classical.arbitrary K.R.M
  let D : Based z ξ x := ⟨K,inferInstance,v,PathConnectedSpace.somePath _ _⟩
  let p := PathConnectedSpace.somePath (s.i B.m) (t.i v)
  have hj := compareLoops s t (by omega) (by omega) hs ht B.m v p hb.1
  have low := compareLower s t hr hs ht B.m v p hj hb.2
  have sur := (s.comparison hs B.m k).1 le_rfl
  have bij := (t.comparison ht v k).2 hr
  obtain ⟨N,hN,_⟩ := C1_2.groups _ _ (KernelGeneratorsSpec.base K.R.f v) k
  let := N
  have kill := coreKilled b d hd h F G f0 f1 g0 g1 m
  obtain ⟨φ,hφ,ha,move⟩ := comparisonMap s t B.m v p sur bij hL hN (cls b) kill
  refine ⟨D,⟨.single ⟨h.w,h.realized.1⟩⟩,⟨hj,low⟩,N,hN,φ,hφ,ha,?_⟩
  exact stableComparison (B := B) (D := D) (k := k) s t (by omega) ht bij.injective φ move

theorem closed : BelowMiddleSpec.closed := closedOfStep surgeryStep
theorem relative : BelowMiddleSpec.relative := relativeOfStep surgeryStep

end IndexGeometry.TOP08.BelowMiddle
