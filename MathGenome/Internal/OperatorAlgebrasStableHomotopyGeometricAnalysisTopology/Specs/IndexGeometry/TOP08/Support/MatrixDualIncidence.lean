import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Bands
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C6_2

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace IndexGeometry.TOP08.MatrixDualSpec
open Geometry BandSpec JointTopology CategoryTheory HomologicalComplex Set
open JointTopology.HandleData JointTopology.SurgeryData JointTopology.LayerData
open JointTopology.DiskCopies JointTopology.DiskSpec JointTopology.Incidence
open JointTopology.Surgery.SDeckAction.Spec JointTopology.Surgery.SDeckHomology.Spec
open P202Specs.RelativeSingularChains P202Specs.SpheresDisks P202Specs.LocalOrientation
open P202Specs.ChainLES P202Specs.CompactOrientation P202Specs.Topology
open JointTopology.Homotopy
def incidenceAt {d n k : ℕ} {L N : HandleData.Closed.{0} d} {C : Cobordism L N}
    (T : TwoLayer C k) {E : Type} [TopologicalSpace E] (p : E → C.W.X)
    (R : Matrix (Fin n) (Fin n) (RingOf (deckGroup p))) : Prop :=
  let j := T.upper.old ∘ T.lower.afterStrip
  let V := range T.upper.old
  let A := j '' range T.lower.beforeStrip
  let Q := liftedPair p V A
  let U := liftedPair p (range id) V
  let S := liftedSequence p (range id) (show A ⊆ V from by
    rintro _ ⟨x,_,rfl⟩
    exact ⟨_,rfl⟩)
  ∃ (i : Fin n ≃ {m // m ∈ T.lower.marks}) (t : Fin n ≃ {m // m ∈ blocks T.upper})
    (h : DegreewiseShortExact S)
    (c : Fin n → (diskPair k ⟶ Q)) (u : Fin n → (diskPair (k+1) ⟶ U))
    (z : Fin n → H (diskPair k) k) (w : Fin n → H (diskPair (k+1)) (↑(k+1 : ℕ))),
    (∀ a, IsGenerator ℤ (z a) ∧ IsGenerator ℤ (w a)) ∧
    (∀ a x, p ((c a).map x).val = j ((i a).val.2 (axis k (d+1-k) (OneLayer.coord k x)))) ∧
    (∀ a x, p ((u a).map x).val = (t a).val.2 (axis (k+1) (d-k) (OneLayer.coord (k+1) x))) ∧
    let δ := connecting h (↑(k+1 : ℕ)) k (by simp) ≫ pushH k (forgetOuter p A V)
    ∀ a, δ (pushH (↑(k+1 : ℕ)) (u a) (w a)) =
      ∑ b, (show H Q k from (rep (action p (MonoidHom.id _) V A) k).asAlgebraHom
        (R a b) (pushH k (c b) (z b)))

open JointTopology.LocalDegree JointTopology.ChartSignSpec
open scoped Manifold

variable {d n k : ℕ} {L N : HandleData.Closed.{0} d} {C : Cobordism L N}
  {D : Type} [TopologicalSpace D] {M : Space}
abbrev bottom (T : TwoLayer C k) :=
  (T.upper.old ∘ T.lower.afterStrip) '' range T.lower.beforeStrip
abbrev seqL (T : TwoLayer C k) (p : D → C.W.X) :=
  liftedSequence p (range id) (show bottom T ⊆ range T.upper.old from by
    rintro _ ⟨x,_,rfl⟩
    exact ⟨_,rfl⟩)

/-- The ordered lifted handles on one side, with the lower orientations
specified at the centers of their normal disks. -/
structure Side (T : TwoLayer C k) (p : D → C.W.X) (n : ℕ) (M : Space) where
  lo : Fin n ≃ {m // m ∈ T.lower.marks}
  hi : Fin n ≃ {m // m ∈ blocks T.upper}
  l : {m // m ∈ T.lower.marks} → Handle k (d+1-k) → D
  hl : ∀ i, Continuous (l i) ∧ p ∘ l i = (T.upper.old ∘ T.lower.afterStrip) ∘ i.val.2
  o : {m // m ∈ T.lower.marks} → H (punctured k) k
  ho : ∀ i, IsGenerator ℤ (o i)
  u : Fin n → (diskPair (k+1) ⟶ liftedPair p (range id) (range T.upper.old))
  pu : ∀ a x, p ((u a).map x).val = (hi a).val.2 (axis (k+1) (d-k) (OneLayer.coord (k+1) x))
  w : Fin n → H (diskPair (k+1)) (↑(k+1 : ℕ))
  hw : ∀ a, IsGenerator ℤ (w a)
  level : T.middle.X ≃ₜ M
  b : Fin n → belt k (d+1-k) → D
  hb : ∀ j, Continuous (b j)
  /-- Parallel transport of a belt point through the intervening product strip. -/
  strip : ∀ j (r : belt k (d+1-k)) a, T.lower.outgoing.map a = (lo j).val.2 r.val →
    ∀ γ : unitInterval → D, Continuous γ →
    (∀ t, p (γ t) = T.upper.old (Cocore.level T.lower.extension a (unitInterval.symm t))) →
    ∀ g : deckGroup p, γ 1 = g.val (l (lo j) r.val) ↔ γ 0 = g.val (b j r)

variable {T : TwoLayer C k} {p : D → C.W.X}
namespace Side
variable (F : Side T p n M)
def att (i : Fin n) (x : Surface k) :=
  (F.hi i).val.1.a (⟨x.val.val,x.property⟩,⟨0,by simp⟩)
def liftA (i : Fin n) (x : Surface k) := ((F.u i).map x.val).val
def pts (i j : Fin n) : Set (Surface k) :=
  {x | T.lower.outgoing.map (F.att i x) ∈ (F.lo j).val.2 '' belt k (d+1-k)}
def rows (A : Matrix (Fin n) (Fin n) (RingOf (deckGroup p))) : Prop :=
  ∃ (h : DegreewiseShortExact (seqL T p))
    (c : Fin n → (diskPair k ⟶ liftedPair p (range T.upper.old) (bottom T)))
    (z : Fin n → H (diskPair k) k),
    (∀ j x, ((c j).map x).val = F.l (F.lo j) (axis k (d+1-k) (OneLayer.coord k x))) ∧
    (∀ j, IsGenerator ℤ (z j) ∧ pushH k (intoLocal k) (z j) = F.o (F.lo j)) ∧
    let δ := connecting h (↑(k+1 : ℕ)) k (by simp) ≫ pushH k (forgetOuter p (bottom T) (range T.upper.old))
    ∀ i, δ (pushH (↑(k+1 : ℕ)) (F.u i) (F.w i)) =
      ∑ j, (rep (action p (MonoidHom.id _) (range T.upper.old) (bottom T)) k).asAlgebraHom
        (A i j) (pushH k (c j) (z j))
end Side

/-- Oriented source charts and normal projections in a free face.
The sign of the normal derivative is read relative to the local core
orientation. The source coordinates are positive for the boundary class. -/
structure Cross (F : Side T p n M) (i j : Fin n) where
  f : Surface k → E k
  normal : ∀ x r, T.lower.outgoing.map (F.att i x) = (F.lo j).val.2 r → f x = r.1.val
  α : ∀ x : F.pts i j, Chart k x.val
  trans : ∀ x, BeltCount.transverse (α x) f
  fin : (F.pts i j).Finite
  r : F.pts i j → belt k (d+1-k)
  point : ∀ x, T.lower.outgoing.map (F.att i x.val) = (F.lo j).val.2 (r x).val
  unique : ∀ x (z : belt k (d+1-k)),
    T.lower.outgoing.map (F.att i x.val) = (F.lo j).val.2 z.val → z = r x
  label : F.pts i j → deckGroup p
  sheet : ∀ x (g : deckGroup p), F.liftA i x.val = g.val (F.b j (r x)) ↔ g = label x
  ε : F.pts i j → ℤˣ
  oriented : ∀ (e : DegreewiseShortExact (sequence HandleBoundary.K (diskPair (k+1))))
    (x : F.pts i j) (s t : ℤˣ) (R : E k ≃L[ℝ] E k),
    let v := absoluteToSupported ℤ (Surface k) k (connecting e (↑(k+1 : ℕ)) k (by simp) (F.w i))
    Signed ℤ (BeltCount.standard k) t (F.o (F.lo j)) →
    Signed ℤ (α x) s (restrictPoint ℤ (mem_univ x.val) k v) →
    Germ (f ∘ (α x).e) R →
    s = 1 ∧ t.val * LinearSignSpec.sign R = (ε x).val

variable {T₂ : TwoLayer C 2} {U : TwoLayer (DualData.turn C) (d-2)}
/-- The two zero sections are the opposite belts, with the same lifts at
the common level. The block permutation sends each old slot to its new slot. -/
structure Exchange (F : Side T₂ p n M) (B : Side U p n M) where
  front : ∀ i j, Cross F i j
  back : ∀ j i, Cross B j i
  ab : Fin n → Surface 2 ≃ₜ belt (d-2) (d+1-(d-2))
  ba : Fin n → Surface (d-2) ≃ₜ belt 2 (d+1-2)
  faceA : ∀ i x, U.lower.outgoing.map (B.level.symm (F.level (F.att i x))) =
    (B.lo i).val.2 (ab i x).val
  faceB : ∀ j y, T₂.lower.outgoing.map (F.level.symm (B.level (B.att j y))) =
    (F.lo j).val.2 (ba j y).val
  liftA : ∀ i x, F.liftA i x = B.b i (ab i x)
  liftB : ∀ j y, B.liftA j y = F.b j (ba j y)
  swap : ∀ i j, F.pts i j ≃ B.pts j i
  atA : ∀ i j x, (back j i).r (swap i j x) = ab i x.val
  atB : ∀ i j x, (front i j).r x = ba j (swap i j x).val
  same : ∀ i j x, F.level (F.att i x.val) = B.level (B.att j (swap i j x).val)
  orient : GEO12.Orientation M
  perm : Equiv.Perm (Fin M.dim)
  slots : Fin 2 ⊕ Fin (d-2) ≃ Fin M.dim
  first : ∀ a, (slots (.inl a)).val = a.val ∧ (perm (slots (.inl a))).val = d-2+a.val
  second : ∀ b, (slots (.inr b)).val = 2+b.val ∧ (perm (slots (.inr b))).val = b.val
  frame : ∀ i j (x : F.pts i j), GEO12.Frame M (F.level (F.att i x.val))
  tangentA : ∀ i j x a, frame i j x (slots (.inl a)) =
    mfderiv 𝓘(ℝ, E 2) M.model (F.level ∘ F.att i ∘ ((front i j).α x).e) 0
      (EuclideanSpace.single a 1)
  tangentB : ∀ i j x b, frame i j x (slots (.inr b)) =
    mfderiv 𝓘(ℝ, E (d-2)) M.model
      (B.level ∘ B.att j ∘ ((back j i).α (swap i j x)).e) 0 (EuclideanSpace.single b 1)
  coreSign : ℤˣ
  positive : ∀ i j x, (((front i j).ε x).val : ℝ) = orient.sign _ (frame i j x)
  opposite : ∀ i j x, (((back j i).ε (swap i j x)).val : ℝ) =
    (coreSign.val : ℝ) * -orient.sign _ ((frame i j x).reindex perm)

def Matched (T : TwoLayer C 2) (U : TwoLayer (DualData.turn C) (d-2))
    (p : D → C.W.X) (A : Matrix (Fin n) (Fin n) (RingOf (deckGroup p))) : Prop :=
  ∃ (M : Space) (F : Side T p n M) (B : Side U p n M), F.rows A ∧ Nonempty (Exchange F B)

def statement : Prop :=
  ∀ {d n : ℕ} {L N : HandleData.Closed.{0} d} {C : Cobordism L N}, 5 ≤ d →
    ∀ (T : TwoLayer C 2) (U : TwoLayer (DualData.turn C) (d-2))
      {D : Type} [TopologicalSpace D] [ConnectedSpace D] {p : D → C.W.X}, regularCover p →
    ∀ A : Matrix (Fin n) (Fin n) (RingOf (deckGroup p)), Matched T U p A →
    ∃ (s : ℤˣ) (A' : Matrix (Fin n) (Fin n) (RingOf (deckGroup p))),
      (∀ i j, A' j i = s.val • bar (A i j)) ∧ incidenceAt U p A'

end IndexGeometry.TOP08.MatrixDualSpec
