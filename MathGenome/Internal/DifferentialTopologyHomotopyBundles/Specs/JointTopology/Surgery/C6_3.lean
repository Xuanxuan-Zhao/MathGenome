import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C6_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DMorseFilter
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C3_7

noncomputable section
namespace JointTopology.Factor
open HandleData SurgeryData DualData QuadraticTransport MorseData MorseFilter Set Topology
universe u
variable {d : ℕ} {A B : Closed.{u} d}

def flipHeight {X : Type u} (f : X → ℝ) (x : X) := 1 - f x

/-- The marked trace occupies the entire closed slab with its induced
smooth structure. Adjacent pieces are identified by equality in W. -/
structure Placement (W : Body.{u} (d+1)) (f : W.X → ℝ) (a b : ℝ)
    (D : Cobordism A B) where
  j : D.W.X → W.X
  emb : IsEmbedding j
  smooth : ∀ z, matchesAt (charts D.W.smooth) (charts W.smooth) j z
  image : range j = slab f a b
  low : range (j ∘ D.incoming.map) = level f a
  high : range (j ∘ D.outgoing.map) = level f b

/-- Both readings of one subdivision. A regular strip is read backwards
by t ↦ 1-t on its height interval. A critical piece uses the very same
embedding and both original face maps, exchanged. -/
inductive Chain (W : Body.{u} (d+1)) (f : W.X → ℝ) :
    ℝ → ℝ → List ℕ → List ℕ → Prop
  | product {a b} (lt : a < b)
      (free : ∀ x ∈ slab f a b, ¬ IsCritical W.smooth f x)
      (strip : RegularSlab.ProductConclusion W.smooth f a b) :
      Chain W f a b [] []
  | surgery {a b k q} {L M : Closed.{u} d} {D : Cobordism L M}
      {h : Framing L k q} (P : Placement W f a b D)
      (T : Trace h D) (U : Trace (exchanged T.step.endMap) (turn D))
      (inverse : Restores T.step.endMap U.step.endMap)
      (x : W.X) (inside : f x ∈ Ioo a b)
      (only : ∀ y ∈ slab f a b, IsCritical W.smooth f y → y = x)
      (forward : HasIndex W.smooth f x k)
      (backward : HasIndex W.smooth (flipHeight f) x q) :
      Chain W f a b [k] [q]
  | join {a b c ks ls rs ss} (cut : IsRegularLevel W.smooth f b)
      (left : Chain W f a b ks rs) (right : Chain W f b c ls ss) :
      Chain W f a c (ks ++ ls) (ss ++ rs)

def Relative {C : Cobordism A B} (J : Collared C) (f : C.W.X → ℝ) : Prop :=
  IsMorse C.W.smooth f ∧ Separated C.W.smooth f ∧
  (∀ x, f x ∈ Icc (0:ℝ) 1) ∧ EndFormula J.left f ∧ EndFormula J.right (flipHeight f)

def factorType : Prop :=
  ∀ {d : ℕ} {A B : Closed.{u} d} {C : Cobordism A B} (J : Collared C),
    ∃ f ks, Relative J f ∧ Relative (C := turn C) ⟨J.right,J.left⟩ (flipHeight f) ∧
      Chain C.W f 0 1 ks (ks.reverse.map (fun k => d+1-k))

end JointTopology.Factor
