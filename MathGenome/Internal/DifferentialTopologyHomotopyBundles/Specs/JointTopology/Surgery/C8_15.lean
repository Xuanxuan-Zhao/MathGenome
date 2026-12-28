import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_14
import Mathlib.Topology.Algebra.Module.Equiv.Pi

namespace JointTopology.Whitney.Conical
open SmoothManifolds ModelData Control Set Topology
noncomputable section
universe u v

inductive Cone (L : Type u) (ε : ℝ)
| vertex
| ray (z : L × Ioo 0 ε)

variable {L : Type u} {ε : ℝ}

def radius : Cone L ε → ℝ
| .vertex => 0
| .ray z => z.2.val

def collapse (z : L × Ico 0 ε) : Cone L ε :=
  if h : 0 < z.2.val then .ray (z.1,⟨_,h,z.2.property.2⟩) else .vertex

/-- Open cone in the uniform vertex neighborhood presentation. For compact L
this is the quotient topology, since an open neighborhood of L × {0}
contains a uniform strip. The empty link still gives one point. -/
instance [TopologicalSpace L] : TopologicalSpace (Cone L ε) where
  IsOpen s := IsOpen (Cone.ray ⁻¹' s) ∧
    (Cone.vertex ∈ s → ∃ δ : ℝ, 0 < δ ∧ ∀ z, radius z < δ → z ∈ s)
  isOpen_univ := ⟨isOpen_univ,fun _ => ⟨1,one_pos,fun _ _ => trivial⟩⟩
  isOpen_inter s t hs ht := by
    refine ⟨hs.1.inter ht.1,fun h => ?_⟩
    obtain ⟨a,ha,sa⟩ := hs.2 h.1
    obtain ⟨b,hb,tb⟩ := ht.2 h.2
    exact ⟨min a b,lt_min ha hb,fun z hz => ⟨sa z (lt_min_iff.mp hz).1,tb z (lt_min_iff.mp hz).2⟩⟩
  isOpen_sUnion F h := by
    refine ⟨?_,?_⟩
    · rw [preimage_sUnion]
      exact isOpen_biUnion fun s hs => (h s hs).1
    · rintro ⟨s,hs,hv⟩
      obtain ⟨a,ha,sa⟩ := (h s hs).2 hv
      exact ⟨a,ha,fun z hz => mem_sUnion_of_mem (sa z hz) hs⟩

variable {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n k M} {X : Set M} {ι : Type v}
  {A : Stratum S} (q : StratumTube.{u,u,u} A) (U : Set A.carrier) (ε : ℝ)

abbrev puncture := {y : q.tube.domain | q.tube.pi y ∈ U ∧ q.tube.rho y ∈ Ioo 0 ε}
abbrev points := {y : puncture q U ε | y.val.val ∈ X}
abbrev region (X : Set M) := {y : q.tube.domain |
  y.val ∈ X ∧ q.tube.pi y ∈ U ∧ q.tube.rho y < ε}
abbrev baseMap (y : puncture q U ε) : U × Ioo 0 ε :=
  (⟨_,y.property.1⟩,⟨_,y.property.2⟩)

def pack (m : ℕ) : (Euclidean m × ℝ) ≃L[ℝ] Euclidean (m+1) :=
  (ContinuousLinearEquiv.prodComm ℝ _ _).trans (Fin.consEquivL ℝ (fun _ : Fin (m+1) => ℝ))

/-- The positive part is expressed in restricted ambient charts and in
the base chart with the radius adjoined as first coordinate. -/
def Chart (D : Stratification S X ι) (a : A.carrier) : Prop :=
  IsOpen U ∧ ∃ ha : a ∈ U, 0 < ε ∧
  IsOpenEmbedding (fun y : region q U ε X => (⟨y.val.val,y.property.1⟩ : X)) ∧
  ∃ (r : Ioo 0 ε) (R : Manifold n k (puncture q U ε))
    (T : Manifold (A.dim+1) .euclidean (U × Ioo 0 ε)),
    (∀ y : puncture q U ε, ∀ c ∈ S.smoothStructure.val, y.val.val ∈ c.source →
      ∃ d ∈ R.smoothStructure.val, y ∈ d.source ∧ ∀ z, d z = c z.val.val) ∧
    (∃ c ∈ A.smooth.smoothStructure.val, U ⊆ c.source ∧
      ∃ d ∈ T.smoothStructure.val, d.source = univ ∧
        ∀ z, (d z).val = pack A.dim ((c z.1.val).val,z.2.val)) ∧
    let f : points (X := X) q U ε → U × Ioo 0 ε := fun y => baseMap q U ε y.val
    let p : U × Ioo 0 ε := (⟨a,ha⟩,r)
    IsCompact (f ⁻¹' {p}) ∧
    (Nonempty (FiberAt f p) → IsQuotientMap (collapse (L := FiberAt f p) (ε := ε))) ∧
    ∃ (e : ProductHomeo f p univ)
      (H : U × Cone (FiberAt f p) ε ≃ₜ region q U ε X),
      (∀ z, f (e z).val = z.2.val) ∧
      (∀ j, SmoothOnPiece R T e {y | y.val.val ∈ (D.piece j).carrier}) ∧
      (∀ b, (H (b,.vertex)).val.val = b.val.val) ∧
      (∀ b l t, (H (b,.ray (l,t))).val = (e (l,⟨(b,t),trivial⟩)).val.val.val) ∧
      ∀ z, q.tube.pi (H z).val = z.1.val ∧ q.tube.rho (H z).val = radius z.2

def conicalChartType : Prop :=
  ∀ {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold n k M} {X : Set M} {ι : Type v}
    (D : Stratification S X ι), IsClosed X → IsWhitney D →
    ∀ (i : ι) (a : (D.piece i).carrier),
    ∃ (T : Manifold (D.piece i).dim .euclidean (D.piece i).carrier)
      (_ : IsSmooth (D.piece i).smooth T id) (_ : IsSmooth T (D.piece i).smooth id)
      (hT : IsBoundaryless T) (he : IsSmoothEmbedding T S Subtype.val),
    let A : Stratum S := ⟨(D.piece i).carrier,(D.piece i).nonempty,(D.piece i).locallyClosed,
      (D.piece i).dim,.euclidean,T,hT,he⟩
    ∃ (q : StratumTube.{u,u,u} A), ∃ U ε, Chart q U ε D a
end
end JointTopology.Whitney.Conical
