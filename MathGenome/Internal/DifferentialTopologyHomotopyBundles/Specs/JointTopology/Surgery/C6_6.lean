import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SHandleBoundary
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SBeltCount

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
namespace JointTopology.Incidence
open CategoryTheory HomologicalComplex Topology Set HandleData SurgeryData LayerData DiskCopies DiskSpec
open Surgery.SDeckAction.Spec Surgery.SDeckHomology.Spec
open P202Specs.RelativeSingularChains P202Specs.SpheresDisks P202Specs.LocalOrientation
open P202Specs.ChainLES P202Specs.CompactOrientation LocalDegree ChartSignSpec
open P202Specs.RelativeFundamentalClass.Triple

abbrev Surface (k : ℕ) := (diskPair (k+1)).sub

def forgetOuter {B D : Type} [TopologicalSpace D] (p : D → B) (A V : Set B) :
    subspacePair (stageSet p (range id) A) (stageSet p (range id) V) ⟶ liftedPair p V A :=
  ⟨TopCat.ofHom ⟨fun x => ⟨x.val.val,x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩,fun _ h => h⟩

/-- The attaching sphere may be any parametrized boundary of a lifted disk
landing on the outgoing level. For an upper core use its characteristic
map and the zero section of its framing. The coefficient at g counts
precisely the points on g times the chosen lifted belt. -/
def entries : Prop :=
  ∀ {d k : ℕ} {L M : Closed.{0} d} {C : Cobordism L M} (T : TwoLayer C k), 1 ≤ k →
    ∀ {D : Type} [TopologicalSpace D] [ConnectedSpace D] {p : D → C.W.X}, regularCover p →
    let q := d+1-k
    let j := T.upper.old ∘ T.lower.afterStrip
    let V := range T.upper.old
    let A := j '' range T.lower.beforeStrip
    let Q := liftedPair p V A
    let I := {m // m ∈ T.lower.marks}
    let S := liftedSequence p (range id) (show A ⊆ V from by
      rintro _ ⟨x,_,rfl⟩
      exact ⟨_,rfl⟩)
    ∀ (h : DegreewiseShortExact S),
    let δ := connecting h (↑(k+1 : ℕ)) k (by simp) ≫ pushH k (forgetOuter p A V)
    ∀ l : I → Handle k q → D, (∀ i, Continuous (l i) ∧ p ∘ l i = j ∘ i.val.2) →
    ∀ o : I → H (punctured k) k, (∀ i, IsGenerator ℤ (o i)) →
    ∃ (z : I → H (diskPair k) k) (c : I → (diskPair k ⟶ Q)),
      (∀ i, IsGenerator ℤ (z i) ∧ pushH k (intoLocal k) (z i) = o i) ∧
      (∀ i x, ((c i).map x).val = l i (axis k q (OneLayer.coord k x))) ∧
      ∃ m : Module (MonoidAlgebra ℤ (deckGroup p)) (H Q k),
      letI := m
      (∀ r (x : H Q k), r • x = (rep (action p (MonoidHom.id _) V A) k).asAlgebraHom r x) ∧
      ∃ b : Module.Basis I (MonoidAlgebra ℤ (deckGroup p)) (H Q k),
      (∀ i, b i = pushH k (c i) (z i)) ∧
      ∀ (u : diskPair (k+1) ⟶ liftedPair p (range id) V)
        (w : H (diskPair (k+1)) (↑(k+1 : ℕ))), IsGenerator ℤ w →
      ∀ a : Surface k → T.middle.X,
      (∀ x, p (u.map x.val).val = T.upper.old (T.intermediate.outgoing.map (a x))) →
      ∃ (e : DegreewiseShortExact (sequence HandleBoundary.K (diskPair (k+1))))
        (K : unitInterval × fullLift p V → fullLift p V),
      CoreData.Strong {y | p y.val ∈ range j} K ∧
      (∀ x : Surface k, ∀ t : unitInterval,
        p (K (t,⟨(u.map x.val).val,u.mapsTo x.property⟩)).val =
          T.upper.old (Cocore.level T.lower.extension (a x) (unitInterval.symm t))) ∧
      let y := fun x : Surface k => (K (1,⟨(u.map x.val).val,u.mapsTo x.property⟩)).val
      (∀ x, p (y x) = j (T.lower.outgoing.map (a x))) ∧
      let v := absoluteToSupported ℤ (Surface k) k (connecting e (↑(k+1 : ℕ)) k (by simp) w)
      ∀ i : I,
      let S := BeltCount.levelBelt T.lower.outgoing i.val.2
      let P := {x | T.lower.outgoing.map (a x) ∈ i.val.2 '' belt k q}
      (∀ {r t} (X : JointTopology.Manifold k r (Surface k))
        (R : JointTopology.Manifold (q-1) t S),
        IsBoundaryless X → IsBoundaryless R →
        IsSmoothEmbedding R T.middle.smooth Subtype.val →
        IsSmooth X T.middle.smooth a → IsTransverse X T.middle.smooth R a →
        ∃ f : Surface k → E k,
          (∀ x z, T.lower.outgoing.map (a x) = i.val.2 z → f x = z.1.val) ∧
          ∃ α : ∀ x : P, Chart k x.val, ∀ x : P, BeltCount.transverse (α x) f) ∧
      ∀ f : Surface k → E k,
      (∀ x r, T.lower.outgoing.map (a x) = i.val.2 r → f x = r.1.val) →
      ∀ α : ∀ x : P, Chart k x.val, (∀ x : P, BeltCount.transverse (α x) f) →
      P.Finite ∧ (∀ x : P, ∃! g : deckGroup p, y x.val ∈ (g.val ∘ l i) '' belt k q) ∧
      ∀ g : deckGroup p,
      let U := {x | y x ∈ (g.val ∘ l i) '' belt k q}
      ∃ (fin : U.Finite) (s : U → ℤˣ) (t : ℤˣ) (R : U → E k ≃L[ℝ] E k),
      Signed ℤ (BeltCount.standard k) t (o i) ∧
      ∃ inc : U ⊆ P,
      (∀ x : U, Signed ℤ (α ⟨x.val,inc x.property⟩) (s x)
        (restrictPoint ℤ (mem_univ x.val) k v) ∧
        Germ (f ∘ (α ⟨x.val,inc x.property⟩).e) (R x)) ∧
      letI := fin.fintype
      (b.repr (δ (pushH (↑(k+1 : ℕ)) u w)) i).coeff g =
        ∑ x : U, (s x).val * t.val * LinearSignSpec.sign (R x)

/-- Specialize the boundary input of entries to the zero section of each
upper framing, for every lift of the corresponding core. -/
def coreBoundary : Prop :=
  ∀ {d k : ℕ} {L M : Closed.{0} d} {C : Cobordism L M}
    (T : TwoLayer C k) {D : Type} [TopologicalSpace D] {p : D → C.W.X}
    (m : {m // m ∈ blocks T.upper})
    (u : diskPair (k+1) ⟶ liftedPair p (range id) (range T.upper.old)),
    (∀ x, p (u.map x).val = m.val.2 (axis (k+1) (d-k) (OneLayer.coord (k+1) x))) →
    ∀ x : Surface k,
    p (u.map x.val).val = T.upper.old (T.intermediate.outgoing.map
      (m.val.1.a (⟨x.val.val,x.property⟩,⟨0,by simp⟩)))

def statement : Prop := HandleBoundary.computation ∧ coreBoundary ∧ entries
end JointTopology.Incidence
