import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_5
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SAmbientTubes

/-! TOP02-8.19. D stratifies the source, E the target.
For target data over f use Control.Compatible E (toControl E T) f.
The identities themselves are independent of f and the tube construction. -/
namespace JointTopology.ControlOver
open Whitney Control AmbientTubes SmoothManifolds ModelData FiniteRegularityData
noncomputable section
universe u v w z a b c d

variable {n m : ℕ} {k l : ModelKind} {M : Type u} {N : Type v}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : Manifold n k M} {R : Manifold m l N}
  {X : Set M} {Y : Set N} {ι : Type w} {κ : Type z}
  (D : Stratification S X ι) (E : Stratification R Y κ)

/-- Name the target strata and actual smooth restrictions, including for 8-A5. -/
structure Along (g : X → Y) where
  star : ι → κ
  restr : ∀ i, (D.piece i).carrier → (E.piece (star i)).carrier
  agrees : ∀ i x, (restr i x).val = (g (inclusion D i x)).val
  smooth : ∀ i, IsSmooth (D.piece i).smooth (E.piece (star i)).smooth (restr i)

variable (U : FullSystem.{u,w,a,b} D) (T : FullSystem.{v,z,c,d} E)

/-- The three equations on X, tested on the common domains only. -/
def CompatibleOver {g : X → Y} (G : Along D E g) : Prop :=
  (∀ i (x : X) (h : x.val ∈ (allTubes D U i).tube.domain)
      (q : (g x).val ∈ (allTubes E T (G.star i)).tube.domain),
    (g (inclusion D i ((allTubes D U i).tube.pi ⟨x.val,h⟩))).val =
      ((allTubes E T (G.star i)).tube.pi ⟨_,q⟩).val) ∧
  ∀ i j, Incident X (D.piece i) (D.piece j) →
    ∀ (x : X) (ha : x.val ∈ (allTubes D U i).tube.domain)
      (hb : x.val ∈ (allTubes D U j).tube.domain)
      (h : ((allTubes D U j).tube.pi ⟨x.val,hb⟩).val ∈ (allTubes D U i).tube.domain),
    (allTubes D U i).tube.pi ⟨_,h⟩ = (allTubes D U i).tube.pi ⟨x.val,ha⟩ ∧
    (G.star i = G.star j →
      (allTubes D U i).tube.rho ⟨_,h⟩ = (allTubes D U i).tube.rho ⟨x.val,ha⟩)

/-- Ambient equations in 8-A4. Containment of the whole image of each
tube in the corresponding target tube is a separate conclusion there. -/
def AmbientCompatibleOver (g : M → N) (hg : Set.MapsTo g X Y)
    (G : Along D E (Set.MapsTo.restrict g X Y hg)) : Prop :=
  (∀ i (x : M) (h : x ∈ (allTubes D U i).tube.domain)
      (q : g x ∈ (allTubes E T (G.star i)).tube.domain),
    g ((allTubes D U i).tube.pi ⟨x,h⟩).val =
      ((allTubes E T (G.star i)).tube.pi ⟨_,q⟩).val) ∧
  ProjectionCommutes D U ∧
  ∀ i j, Incident X (D.piece i) (D.piece j) → G.star i = G.star j →
    ∀ (x : M) (ha : x ∈ (allTubes D U i).tube.domain)
      (hb : x ∈ (allTubes D U j).tube.domain)
      (h : ((allTubes D U j).tube.pi ⟨x,hb⟩).val ∈ (allTubes D U i).tube.domain),
    (allTubes D U i).tube.rho ⟨_,h⟩ = (allTubes D U i).tube.rho ⟨x,ha⟩

/-- The equation dg ξ' = ξ ∘ g in charts on the two strata. -/
def Related {g : X → Y} (G : Along D E g) (ξ' : Fields D) (ξ : Fields E) : Prop :=
  ∀ i (x : (D.piece i).carrier),
    ∀ e, ∀ ae : e ∈ (D.piece i).smooth.smoothStructure.val,
    ∀ f, ∀ af : f ∈ (E.piece (G.star i)).smooth.smoothStructure.val,
    ∀ (he : x ∈ e.source) (hf : G.restr i x ∈ f.source),
    ∃ v, tangentClass _ x e ae he v = ξ' i x ∧
      tangentClass _ _ f af hf (chartDerivative e f (G.restr i) x v) =
        ξ (G.star i) (G.restr i x)

/-- One open neighborhood per lower stratum works for all higher pieces. -/
def ControlledOver {g : X → Y} (G : Along D E g) (ξ' : Fields D) (ξ : Fields E) : Prop :=
  Controlled E (toControl E T) ξ ∧
  (∀ i, SmoothField (D.piece i).smooth (ξ' i)) ∧
  Related D E G ξ' ξ ∧
  ∀ i, Lower D i → ∃ V : Set M, IsOpen V ∧ (D.piece i).carrier ⊆ V ∧
    ∃ sub : V ⊆ (allTubes D U i).tube.domain,
    ∀ j, Incident X (D.piece i) (D.piece j) →
      ∀ (x : (D.piece j).carrier) (h : x.val ∈ V),
      PairDerivative (B := D.piece j) (allTubes D U i) x (sub h) fun L src tgt =>
        ∃ v, src v = ξ' j x ∧
          tgt (L v).1 = ξ' i ((allTubes D U i).tube.pi ⟨x.val,sub h⟩) ∧
          (G.star i = G.star j → (L v).2 = 0)

end
end JointTopology.ControlOver

namespace JointTopology.ControlOverContracts
noncomputable section
universe u v w z a b c d

def AlongType := type_of% (@JointTopology.ControlOver.Along.{u,v,w,z})
def AlongValue : AlongType.{u,v,w,z} := @JointTopology.ControlOver.Along.{u,v,w,z}

def CompatibleOverType := type_of% (@JointTopology.ControlOver.CompatibleOver.{u,v,w,z,a,b,c,d})
def CompatibleOverValue : CompatibleOverType.{u,v,w,z,a,b,c,d} := @JointTopology.ControlOver.CompatibleOver.{u,v,w,z,a,b,c,d}

def AmbientCompatibleOverType := type_of% (@JointTopology.ControlOver.AmbientCompatibleOver.{u,v,w,z,a,b,c,d})
def AmbientCompatibleOverValue : AmbientCompatibleOverType.{u,v,w,z,a,b,c,d} := @JointTopology.ControlOver.AmbientCompatibleOver.{u,v,w,z,a,b,c,d}

def RelatedType := type_of% (@JointTopology.ControlOver.Related.{u,v,w,z})
def RelatedValue : RelatedType.{u,v,w,z} := @JointTopology.ControlOver.Related.{u,v,w,z}

def ControlledOverType := type_of% (@JointTopology.ControlOver.ControlledOver.{u,v,w,z,a,b,c,d})
def ControlledOverValue : ControlledOverType.{u,v,w,z,a,b,c,d} := @JointTopology.ControlOver.ControlledOver.{u,v,w,z,a,b,c,d}

end
end JointTopology.ControlOverContracts
