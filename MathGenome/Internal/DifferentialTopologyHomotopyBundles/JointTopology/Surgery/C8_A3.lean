import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_A3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STargetStage
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C8_A2

namespace JointTopology.AmbientTubes
open Whitney Control SmoothManifolds ModelData TargetStage TubeData TubeEndpoint Bundle
noncomputable section
universe u v t
variable {n m : ℕ} {k l : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n k M} {X : Set M} {ι : Type v}
  {P : Type t} {A B : Stratum S}

private def Compatible (a : StratumTube.{u,u,0} A) (b : StratumTube.{u,u,0} B) : Prop :=
  ∀ (x : M) (ha : x ∈ a.tube.domain) (hb : x ∈ b.tube.domain)
    (h : (b.tube.pi ⟨x,hb⟩).val ∈ a.tube.domain),
    a.tube.pi ⟨_,h⟩ = a.tube.pi ⟨x,ha⟩ ∧ a.tube.rho ⟨_,h⟩ = a.tube.rho ⟨x,ha⟩

private theorem buffered (a : StratumTube.{u,u,0} A) (C : Set M)
    (hC : A.carrier ⊆ interior C) :
    ∃ r : StratumTube.{u,u,0} A, Shrinks r a ∧ r.tube.domain ⊆ C := by
  obtain ⟨q,_,sub,dom,eq⟩ := STubeShrink.tubeShrink a.tube (interior C) isOpen_interior
    (by rw [Subtype.range_val]; exact hC)
  exact ⟨{a with tube := q},⟨dom,fun y h => ⟨congrArg TotalSpace.proj (eq y h),
    congrArg (normSq a.metric) (eq y h)⟩⟩,sub.trans interior_subset⟩

private theorem onBuffer {a r : StratumTube.{u,u,0} A} {b : StratumTube.{u,u,0} B}
    {G : LocalMap.{u,u} S} (hg : IsPair a G) (shr : Shrinks r a)
    (h : ∀ y : b.tube.domain, y.val ∈ r.tube.domain →
      Preserved G y.val (b.tube.pi y).val) : Compatible r b := by
  obtain ⟨R,hr,hs,rfl⟩ := hg
  intro x hx hy hz
  obtain ⟨i,j,e⟩ := h ⟨x,hy⟩ hx
  change pair a ⟨x,i⟩ = pair a ⟨_,j⟩ at e
  obtain ⟨px,rx⟩ := shr.2 ⟨x,hx⟩ i
  obtain ⟨pz,rz⟩ := shr.2 ⟨_,hz⟩ j
  exact ⟨pz.trans ((congrArg Prod.fst e.symm).trans px.symm),
    rz.trans ((congrArg (fun z => z.2 (0 : Fin 1)) e.symm).trans rx.symm)⟩

variable [TopologicalSpace P] {Q : Manifold m l P}
  {D : Stratification S X ι} {d : ℕ} {f : M → P}

private theorem assembleNew (hq : IsBoundaryless Q) (hf : IsSmooth S Q f)
    (U V : PartialSystem.{u,v,u,0} D (below D d))
    (C : below D d → Set M) (G : below D d → LocalMap.{u,u} S)
    (hg : ∀ i : below D d, IsPair (U i i.property) (G i))
    (shr : ∀ i hi, Shrinks (V i hi) (U i hi))
    (sub : ∀ i hi, (V i hi).tube.domain ⊆ C ⟨i,hi⟩)
    (p : TubeProblem.{u,u,t,0,u,v} B.smooth S Subtype.val (below D d))
    (eh : p.H = base Q hq f hf) (ec : p.C = C) (eg : p.constraint = G) :
    ∃ b : StratumTube.{u,u,0} B,
      (∀ y : b.tube.domain, f (b.tube.pi y).val = f y.val) ∧
      ∀ i hi, Compatible (V i hi) b := by
  obtain ⟨J,E,add,modE,top,F,g,q,h⟩ := TubeAssembly.assembly p
  let b : StratumTube.{u,u,0} B := ⟨_,J,E,F,g,q⟩
  refine ⟨b,?_,?_⟩
  · intro y
    have hbase := (h y).1
    rw [eh] at hbase
    obtain ⟨_,_,e⟩ := hbase
    exact e.symm
  · intro i hi
    refine onBuffer (hg ⟨i,hi⟩) (shr i hi) ?_
    intro y hy
    rw [← eg]
    exact (h y).2 ⟨i,hi⟩ (by rw [ec]; exact sub i hi hy)

variable [Finite ι]

/-- Only the identities need to be carried between stages. The next
application of stage imposes incidence and rank on all the current tubes. -/
private theorem partialTubes (D : Stratification S X ι) (hX : IsClosed X)
    (hw : IsWhitney D) (hq : IsBoundaryless Q) (hf : IsSmooth S Q f)
    (hs : ∀ i, MapClassData.IsSubmersion (D.piece i).smooth Q (fun x => f x.val))
    (d : ℕ) :
    ∃ T : PartialSystem.{u,v,u,0} D (below D d),
      Preserves D T f ∧ ProjectionCommutes D T ∧ RadiusCommutes D T := by
  induction d with
  | zero =>
    have none (i) (hi : i ∈ below D 0) : False := Nat.not_lt_zero _ hi
    exact ⟨fun i hi => (none i hi).elim, fun i hi => (none i hi).elim,
      fun i hi => (none i hi).elim, fun i hi => (none i hi).elim⟩
  | succ d ih =>
    obtain ⟨T,ht,hp,hr⟩ := ih
    obtain ⟨U,C,G,_,hu,pu,ru,_,_,good,_,_,problems⟩ :=
      stage D hX hw Q hq f hf hs d T ht hp hr
    choose V shr sub using fun i hi => buffered (U i hi) (C ⟨i,hi⟩) (good ⟨i,hi⟩).1
    obtain ⟨hv,pv,rv⟩ := preserveShrink shr hu pu ru
    have extendOne (j) (hj : j ∈ below D (d+1)) :
        ∃ b : StratumTube.{u,u,0} (D.piece j),
          (∀ y : b.tube.domain, f (b.tube.pi y).val = f y.val) ∧
          (∀ h : j ∈ below D d, b = V j h) ∧
          ∀ i hi, Incident X (D.piece i) (D.piece j) → Compatible (V i hi) b := by
      by_cases old : j ∈ below D d
      · exact ⟨V j old,fun y => hv j old y.val y.property,fun _ => rfl,
          fun i hi hij x a b c => ⟨pv i hi j old hij x a b c,rv i hi j old hij x a b c⟩⟩
      · have dim : (D.piece j).dim = d :=
          Nat.le_antisymm (Nat.le_of_lt_succ hj) (Nat.le_of_not_lt old)
        obtain ⟨p,eh,ec,eg⟩ := problems j dim
        obtain ⟨b,hb,comm⟩ := assembleNew (B := D.piece j) hq hf U V C G
          (fun i => (good i).2.2) shr sub p eh ec eg
        exact ⟨b,hb,fun h => (old h).elim,fun i hi _ => comm i hi⟩
    choose W pres eq compat using extendOne
    have both (i) (hi : i ∈ below D (d+1)) (j) (hj : j ∈ below D (d+1))
        (h : Incident X (D.piece i) (D.piece j)) : Compatible (W i hi) (W j hj) := by
      have lt : i ∈ below D d := Nat.lt_of_lt_of_le (D.frontier i j h).2
        (Nat.le_of_lt_succ hj)
      rw [eq i hi lt]
      exact compat j hj i lt h
    exact ⟨W,fun i hi x hx => pres i hi ⟨x,hx⟩,
      fun i hi j hj h x a b c => (both i hi j hj h x a b c).1,
      fun i hi j hj h x a b c => (both i hi j hj h x a b c).2⟩

/-- TOP02-8-A3, including the case of an empty stratification. -/
theorem targetTubes : targetTubesType.{u,v,t} := by
  intro n m k l M _ S X ι _ D hX hw P _ Q hq f hf hs
  obtain ⟨d,hd⟩ := (Set.finite_range (fun i => (D.piece i).dim)).bddAbove
  obtain ⟨T,ht,hp,hr⟩ := partialTubes D hX hw hq hf hs (d+1)
  obtain ⟨U,_,_,_,hu,pu,ru,inc,rank,_⟩ := stage D hX hw Q hq f hf hs (d+1) T ht hp hr
  have mem (i) : i ∈ below D (d+1) :=
    Nat.lt_succ_of_le (hd (Set.mem_range_self i))
  exact ⟨fun i _ => U i (mem i),
    fun i _ => hu i (mem i), fun i _ j _ => pu i (mem i) j (mem j),
    fun i _ j _ => ru i (mem i) j (mem j),
    fun i _ => inc i (mem i), fun i _ => rank i (mem i)⟩

end
end JointTopology.AmbientTubes
