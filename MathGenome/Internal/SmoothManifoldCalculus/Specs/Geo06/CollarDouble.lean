import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OrdinaryBoundaryCollar
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothAtlases
import Mathlib.Tactic.Linarith

/-! The ordinary double in GEO-06 D02.07. The carrier uses the quotient topology
of two copies glued pointwise along the intrinsic boundary. -/

namespace Specs.Geo06.CollarDouble

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.BoundaryData
  _root_.SmoothManifolds.CollarData
open Set Topology

universe u

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]

/-- The side label is forgotten precisely over the boundary. -/
def doubleSetoid (S : SmoothManifold n a M) : Setoid (Bool × M) where
  r x y := x.2 = y.2 ∧ (x.1 = y.1 ∨ x.2 ∈ intrinsicBoundary S)
  iseqv := by
    refine ⟨fun x => ⟨rfl, Or.inl rfl⟩, ?_, ?_⟩
    · rintro x y ⟨h, hxy⟩
      exact ⟨h.symm, hxy.elim (fun e => Or.inl e.symm) (fun b => Or.inr (h ▸ b))⟩
    · rintro x y z ⟨h, hxy⟩ ⟨k, hyz⟩
      refine ⟨h.trans k, ?_⟩
      rcases hxy with e | b
      · exact hyz.elim (fun f => Or.inl (e.trans f)) (fun b => Or.inr (h.symm ▸ b))
      · exact Or.inr b

abbrev Double (S : SmoothManifold n a M) := Quotient (doubleSetoid S)

def copy (S : SmoothManifold n a M) (s : Bool) (x : M) : Double S :=
  Quotient.mk (doubleSetoid S) (s, x)

def reflect (S : SmoothManifold n a M) : Double S → Double S :=
  Quotient.map (fun p => (!p.1, p.2)) (by
    rintro x y ⟨h, hxy⟩
    exact ⟨h, hxy.imp (congrArg Bool.not) id⟩)

def seam (S : SmoothManifold n a M) : Set (Double S) :=
  copy S true '' intrinsicBoundary S

def reflectTime (t : Ioo (-1 : ℝ) 1) : Ioo (-1 : ℝ) 1 :=
  ⟨-t.val, by linarith [t.property.2], by linarith [t.property.1]⟩

def signedTime (s : Bool) (t : CollarTime) : Ioo (-1 : ℝ) 1 :=
  if s then ⟨t.val, lt_of_lt_of_le (by linarith) t.property.1, t.property.2⟩
  else reflectTime ⟨t.val, lt_of_lt_of_le (by linarith) t.property.1, t.property.2⟩

/-- The signed collar uses the given collar on each side. -/
structure SignedCollar {S : SmoothManifold n a M} (c : SmoothCollar S) where
  isOpen_image : IsOpen (copy S true '' c.neighborhood ∪ copy S false '' c.neighborhood)
  toHomeomorph : (intrinsicBoundary S × Ioo (-1 : ℝ) 1) ≃ₜ
    ↥(copy S true '' c.neighborhood ∪ copy S false '' c.neighborhood)
  on_copy : ∀ (s : Bool) (q : intrinsicBoundary S) (t : CollarTime),
    (toHomeomorph (q, signedTime s t)).val = copy S s (c.toHomeomorph (q, t)).val

def signedCoordinates {S : SmoothManifold n a M} (e : ModelChart n a M)
    (x : intrinsicBoundary S × Ioo (-1 : ℝ) 1) : Euclidean n :=
  fun i => if i.val + 1 = n then x.2.val else (e x.1.val).val i

/-- Coordinate characterization of the double atlas. Bulk charts are the original
charts restricted to the interior. Seam charts are the induced boundary
coordinates followed by signed time. Both coordinate directions for each copy
have local smooth extensions, including at the seam. -/
structure IsDoubleAtlas {S : SmoothManifold n a M} {c : SmoothCollar S}
    (j : SignedCollar c) (T : SmoothManifold n .euclidean (Double S)) : Prop where
  bulk_charts : ∀ (s : Bool) (e : ModelChart n a M), e ∈ S.smoothStructure.val →
    ∃ d ∈ T.smoothStructure.val,
      d.source = copy S s '' (e.source \ intrinsicBoundary S) ∧
      ∀ p ∈ e.source \ intrinsicBoundary S, (d (copy S s p)).val = (e p).val
  signed_charts : ∀ (e : ModelChart n a M), e ∈ S.smoothStructure.val →
    ∃ d ∈ T.smoothStructure.val,
      d.source = (fun x => (j.toHomeomorph x).val) '' {x | x.1.val ∈ e.source} ∧
      ∀ x : intrinsicBoundary S × Ioo (-1 : ℝ) 1, x.1.val ∈ e.source →
        (d (j.toHomeomorph x).val).val = signedCoordinates e x
  smooth_copy : ∀ s, IsSmoothMap S T (copy S s)
  smooth_copy_inverse : ∀ (s : Bool) (d : ModelChart n .euclidean (Double S))
    (e : ModelChart n a M), d ∈ T.smoothStructure.val → e ∈ S.smoothStructure.val →
    ∀ p ∈ e.source, copy S s p ∈ d.source →
      LocalCoordinateExtension (⊤ : ℕ∞) (fun x : M => (d (copy S s x)).val)
        (fun x => (e x).val) p
  smooth_reflect : IsSmoothMap T T (reflect S)

def double_topologyType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] (S : SmoothManifold n a M),
    T2Space (Double S) ∧ SecondCountableTopology (Double S) ∧
    (∀ s, IsClosedEmbedding (copy S s)) ∧
    range (copy S true) ∪ range (copy S false) = univ ∧
    range (copy S true) ∩ range (copy S false) = seam S ∧
    Function.Involutive (reflect S) ∧ {p | reflect S p = p} = seam S

def signed_collarType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] (S : SmoothManifold n a M)
    (c : SmoothCollar S), ∃ j : SignedCollar c,
    ∀ x, reflect S (j.toHomeomorph x).val = (j.toHomeomorph (x.1, reflectTime x.2)).val

def double_atlasType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] (S : SmoothManifold n a M)
    (c : SmoothCollar S) (j : SignedCollar c),
    ∃ T : SmoothManifold n .euclidean (Double S), IsDoubleAtlas j T

def exists_doubleType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] (S : SmoothManifold n a M),
    ∃ (c : SmoothCollar S) (j : SignedCollar c)
      (T : SmoothManifold n .euclidean (Double S)), IsDoubleAtlas j T ∧
      ∀ x, reflect S (j.toHomeomorph x).val = (j.toHomeomorph (x.1, reflectTime x.2)).val

end Specs.Geo06.CollarDouble
