import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DCap
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C3_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BProjectiveSmooth

noncomputable section
namespace JointTopology.Bands
open HandleData GlueData Cap SmoothManifolds ModelData Set Topology
open Bundles.Projective hiding Sphere
universe u

def Caps (C : Input.{u} 1) : Prop := Full C ∧ ∃ n, Disks C.N n

def Same {W : Body.{u} 2} (a : Wall 1 1 → W.X) : Prop :=
  ∃ s, IsPreconnected s ∧ s ⊆ boundary W.smooth ∧ range a ⊆ s

/-- One of the two long sides closes up by a complementary boundary arc.
This tests the relative orientation without choosing an orientation of W. -/
def Untwisted {W : Body.{u} 2} (a : Wall 1 1 → W.X) : Prop :=
  ∃ (y : Sphere 1) (s : Set W.X), IsPreconnected s ∧
    s ⊆ boundary W.smooth \ (a '' {p | ‖p.2.val‖ < 1}) ∧
    ∀ x : Sphere 1, a (rim (x,y)) ∈ s

def Annuli (W : Body.{u} 2) (n : ℕ) : Prop :=
  ∃ e : (Fin n × Sphere 2 × unitInterval) ≃ₜ W.X,
    (∀ i p, matchesAt (pair (ambient Subtype.val) (ambient Subtype.val))
      (charts W.smooth) (fun z : Sphere 2 × unitInterval => e (i,z)) p) ∧
    ∀ i p, e (i,p) ∈ boundary W.smooth ↔ p.2 = 0 ∨ p.2 = 1

/-- The strip is covered by the infinite strip with deck generator (t,z) ↦ (t+1,-z). -/
def Mobius (Y : Body.{u} 2) : Prop :=
  ∃ q : ℝ × Set.Icc (-1:ℝ) 1 → Y.X, IsLocalHomeomorph q ∧ Function.Surjective q ∧
    -- A plot into the cover must remain on the chosen local sheet near x.
    (∀ (d : ℕ) (s : Set (Euclidean d)) (f : s → ℝ × Set.Icc (-1:ℝ) 1) (x : s),
      ContinuousAt f x →
      (ambient (fun z : ℝ × Set.Icc (-1:ℝ) 1 => (z.1,z.2.val)) s f x ↔
        charts Y.smooth s (q ∘ f) x)) ∧
    (∀ p, q p ∈ boundary Y.smooth ↔ |p.2.val| = 1) ∧
    ∀ p r, q p = q r ↔ ∃ n : ℤ, r.1 = p.1 + n ∧
      r.2.val = (if Even n then p.2.val else -p.2.val)

def RoundSphere (Y : Body.{u} 2) : Prop :=
  ∃ e : Sphere 3 ≃ₜ Y.X, ∀ p, matchesAt (ambient Subtype.val) (charts Y.smooth) e p

def RP (Y : Body.{u} 2) : Prop :=
  ∃ (G : Geometry ℝ 2 2) (e : Lines ℝ 2 ≃ₜ Y.X), ∀ p,
    matchesAt (charts G.model) (charts Y.smooth) e p

def resultBody {D : Input.{u} 1} (Q : Joined D) : Body 2 :=
  ⟨Q.space.Y, Q.kind, Q.smooth⟩

open Classical
def diskModelType : Prop :=
  ∀ (W : Body.{u} 2) (a : Wall 1 1 → W.X) (Y : Body.{u} 2),
    Disks W 1 → Attachment W Y a →
    (if Untwisted (W := W) a then Annuli Y 1 else Mobius Y) ∧
    ∀ (E : Input.{u} 1) (Q : Joined E), E.M = Y → Caps E →
      if Untwisted (W := W) a then Disks E.N 2 ∧ RoundSphere (resultBody Q)
      else Disks E.N 1 ∧ RP (resultBody Q)

/-- A pair of pants presented as an annulus with one open disk removed.
The cap fills precisely the outgoing boundary. -/
def pantsType : Prop :=
  ∀ (W Y : Body.{u} 2) (a : Wall 1 1 → W.X) (A : Attachment W Y a),
    Annuli W 2 → (¬ ∃ s, IsPreconnected s ∧ range a ⊆ s) →
    ∃ (D : Input.{u} 1) (e : Y.X ≃ₜ D.M.X),
      IsDiffeomorphism Y.smooth D.M.smooth e ∧
      range D.F.map = boundary D.M.smooth \ e '' (A.old '' {x | x ∈ boundary W.smooth ∧
        ¬ ∃ s, IsPreconnected s ∧ s ⊆ boundary W.smooth ∧ x ∈ s ∧ (s ∩ range a).Nonempty}) ∧
      Disks D.N 1 ∧ range D.G.map = boundary D.N.smooth ∧
      ∃ (Z : Space D) (k : ModelKind) (S : Manifold 2 k Z.Y),
        IsSmoothEmbedding D.M.smooth S Z.i ∧ IsSmoothEmbedding D.N.smooth S Z.j ∧
        openProduct (pair (charts D.A.smooth) (ambient Subtype.val)) (charts S) Z.seam ∧
        boundary S = Z.i '' (boundary D.M.smooth \ range D.F.map) ∧
        Annuli ⟨Z.Y,k,S⟩ 1

def affected {C : Input.{u} 1} (P : Joined C) (a : Wall 1 1 → C.M.X) : Set P.space.Y :=
  P.space.j '' {y | ∃ z x, P.space.i (a z) = P.space.j x ∧ y ∈ connectedComponent x}

def Unchanged (X Y : Body.{u} 2) : Prop := ∃ f, IsDiffeomorphism X.smooth Y.smooth f

/-- In a fresh presentation of the old surface, single out exactly the two
affected caps. The complementary body is literally shared by the gluings. -/
def Replace (X Y : Body.{u} 2) (s : Set X.X) : Prop :=
  ∃ (C D : Input.{u} 1) (P : Joined C) (Q : Joined D) (e : X.X ≃ₜ P.space.Y),
    IsDiffeomorphism X.smooth P.smooth e ∧ e '' s = range P.space.j ∧
    AnnulusReplacement D C P Q ∧ Unchanged Y (resultBody Q) ∧
    ((∃ x ∈ s, ∃ y ∈ s, y ∉ connectedComponent x) → connectedSumValue D C P Q)

/-- The two disks are on opposite summands of X ⊔ RP². -/
def AddCrosscap (X Y : Body.{u} 2) (s : Set X.X) : Prop :=
  ∃ (C D : Input.{u} 1) (P : Joined C) (Q : Joined D)
    (G : Geometry ℝ 2 2) (e : X.X ⊕ Lines ℝ 2 ≃ₜ P.space.Y),
    openProduct (charts X.smooth) (charts P.smooth) (e ∘ Sum.inl) ∧
    openProduct (charts G.model) (charts P.smooth) (e ∘ Sum.inr) ∧
    (e ∘ Sum.inl) ⁻¹' range P.space.j = s ∧
    (range (e ∘ Sum.inr) ∩ range P.space.j).Nonempty ∧
    connectedSumValue D C P Q ∧ Unchanged Y (resultBody Q)

def effectType : Prop :=
  ∀ (C D : Input.{u} 1) (P : Joined C) (Q : Joined D) (a : Wall 1 1 → C.M.X),
    Caps C → Caps D → Attachment C.M D.M a →
    if Same (W := C.M) a then
      if Untwisted (W := C.M) a then Unchanged (resultBody P) (resultBody Q)
      else AddCrosscap (resultBody P) (resultBody Q) (affected P a)
    else Replace (resultBody P) (resultBody Q) (affected P a)

end JointTopology.Bands
