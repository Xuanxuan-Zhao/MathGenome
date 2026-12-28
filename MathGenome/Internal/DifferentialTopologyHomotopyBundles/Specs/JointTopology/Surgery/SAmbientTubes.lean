import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_9

/-! Ambient tube systems for Chapter 8, in particular 8-A3 and 8-A4. -/
namespace JointTopology.AmbientTubes
open Whitney Control SmoothManifolds ModelData
noncomputable section
universe u v w z t

variable {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n k M} {X : Set M} {ι : Type v}
  (D : Stratification S X ι)

def LowerSet (I : Set ι) : Prop :=
  ∀ i j, Incident X (D.piece i) (D.piece j) → j ∈ I → i ∈ I

abbrev PartialSystem (I : Set ι) :=
  ∀ i, i ∈ I → StratumTube.{u,w,z} (D.piece i)

/-- Includes maximal strata, even when every stratum is maximal. -/
abbrev FullSystem := PartialSystem.{u,v,w,z} D Set.univ

def allTubes (T : FullSystem.{u,v,w,z} D) (i : ι) :
    StratumTube.{u,w,z} (D.piece i) := T i (Set.mem_univ i)

def toControl (T : FullSystem.{u,v,w,z} D) : Control.System.{u,v,w,z} D :=
  fun i _ => allTubes D T i

variable {I : Set ι} (T : PartialSystem.{u,v,w,z} D I)

/-- Restrict by index, retaining all coordinates and ambient domains. -/
def restrict (J : Set ι) (_lower : LowerSet D J) (sub : J ⊆ I) :
    PartialSystem.{u,v,w,z} D J :=
  fun i hi => T i (sub hi)

def Preserves {P : Type t} (f : M → P) : Prop :=
  ∀ i hi (x : M) (h : x ∈ (T i hi).tube.domain),
    f ((T i hi).tube.pi ⟨x,h⟩).val = f x

def ProjectionCommutes : Prop :=
  ∀ i hi j hj, Incident X (D.piece i) (D.piece j) →
    ∀ (x : M) (ha : x ∈ (T i hi).tube.domain) (hb : x ∈ (T j hj).tube.domain),
    ∀ h : ((T j hj).tube.pi ⟨x,hb⟩).val ∈ (T i hi).tube.domain,
      (T i hi).tube.pi ⟨_,h⟩ = (T i hi).tube.pi ⟨x,ha⟩

def RadiusCommutes : Prop :=
  ∀ i hi j hj, Incident X (D.piece i) (D.piece j) →
    ∀ (x : M) (ha : x ∈ (T i hi).tube.domain) (hb : x ∈ (T j hj).tube.domain),
    ∀ h : ((T j hj).tube.pi ⟨x,hb⟩).val ∈ (T i hi).tube.domain,
      (T i hi).tube.rho ⟨_,h⟩ = (T i hi).tube.rho ⟨x,ha⟩

/-- The upper stratum need not have a tube yet. -/
def Incidence : Prop :=
  ∀ i hi j, i ≠ j → ∀ x : (D.piece j).carrier, x.val ∈ (T i hi).tube.domain →
    Incident X (D.piece i) (D.piece j)

def Rank : Prop :=
  ∀ i hi j, Incident X (D.piece i) (D.piece j) →
    ∀ (x : (D.piece j).carrier) (h : x.val ∈ (T i hi).tube.domain),
      PairDerivative (B := D.piece j) (T i hi) x h (fun L _ _ => Function.Surjective L)

end
end JointTopology.AmbientTubes

namespace JointTopology.AmbientTubeContracts
noncomputable section
universe u v w z t

def LowerSetType := type_of% (@JointTopology.AmbientTubes.LowerSet.{u,v})
def LowerSetValue : LowerSetType.{u,v} := @JointTopology.AmbientTubes.LowerSet.{u,v}

def PartialSystemType := type_of% (@JointTopology.AmbientTubes.PartialSystem.{u,v,w,z})
def PartialSystemValue : PartialSystemType.{u,v,w,z} := @JointTopology.AmbientTubes.PartialSystem.{u,v,w,z}

def FullSystemType := type_of% (@JointTopology.AmbientTubes.FullSystem.{u,v,w,z})
def FullSystemValue : FullSystemType.{u,v,w,z} := @JointTopology.AmbientTubes.FullSystem.{u,v,w,z}

def allTubesType := type_of% (@JointTopology.AmbientTubes.allTubes.{u,v,w,z})
def allTubesValue : allTubesType.{u,v,w,z} := @JointTopology.AmbientTubes.allTubes.{u,v,w,z}

def toControlType := type_of% (@JointTopology.AmbientTubes.toControl.{u,v,w,z})
def toControlValue : toControlType.{u,v,w,z} := @JointTopology.AmbientTubes.toControl.{u,v,w,z}

def restrictType := type_of% (@JointTopology.AmbientTubes.restrict.{u,v,w,z})
def restrictValue : restrictType.{u,v,w,z} := @JointTopology.AmbientTubes.restrict.{u,v,w,z}

def PreservesType := type_of% (@JointTopology.AmbientTubes.Preserves.{u,v,w,z,t})
def PreservesValue : PreservesType.{u,v,w,z,t} := @JointTopology.AmbientTubes.Preserves.{u,v,w,z,t}

def ProjectionCommutesType := type_of% (@JointTopology.AmbientTubes.ProjectionCommutes.{u,v,w,z})
def ProjectionCommutesValue : ProjectionCommutesType.{u,v,w,z} := @JointTopology.AmbientTubes.ProjectionCommutes.{u,v,w,z}

def RadiusCommutesType := type_of% (@JointTopology.AmbientTubes.RadiusCommutes.{u,v,w,z})
def RadiusCommutesValue : RadiusCommutesType.{u,v,w,z} := @JointTopology.AmbientTubes.RadiusCommutes.{u,v,w,z}

def IncidenceType := type_of% (@JointTopology.AmbientTubes.Incidence.{u,v,w,z})
def IncidenceValue : IncidenceType.{u,v,w,z} := @JointTopology.AmbientTubes.Incidence.{u,v,w,z}

def RankType := type_of% (@JointTopology.AmbientTubes.Rank.{u,v,w,z})
def RankValue : RankType.{u,v,w,z} := @JointTopology.AmbientTubes.Rank.{u,v,w,z}

end
end JointTopology.AmbientTubeContracts
