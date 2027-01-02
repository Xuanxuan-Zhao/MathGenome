import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Covering
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C6_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SLevelIsotopy

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace IndexGeometry.TOP08.HandleSpec
open JointTopology CategoryTheory HomologicalComplex Topology Set
open JointTopology.HandleData JointTopology.SurgeryData JointTopology.LayerData
open JointTopology.DiskCopies JointTopology.DiskSpec JointTopology.Incidence
open JointTopology.Surgery.SDeckAction.Spec JointTopology.Surgery.SDeckHomology.Spec
open P202Specs.RelativeSingularChains P202Specs.SpheresDisks P202Specs.LocalOrientation
open P202Specs.ChainLES P202Specs.CompactOrientation

def covers : Prop :=
  ∀ {d : ℕ} (W : Body.{0} d) [ConnectedSpace W.X] (x : W.X), CoveringSpec.canonical x

/-- Relative cellular presentation at each stage of the lifted filtration. -/
def layers : Prop :=
  ∀ {B D : Type} [TopologicalSpace B] [T2Space B] [TopologicalSpace D]
    [ConnectedSpace D] {p : D → B}, regularCover p →
    ∀ {d k q : ℕ} {L M : Closed.{0} d} {W Y : Body (d+1)}
      {F : Face W L} {G : Face Y M} (P : HandleLayer F G k q),
    CompactSpace W.X → ∀ {j : Y.X → B}, IsEmbedding j →
    let I := {m // m ∈ blocks P}
    let A := j '' range P.old
    let Z := j '' cells (W := W) P.old (blocks P)
    let X := fullLift p (range j)
    (∃ K, CoreData.Strong {x : X | x.val ∈ fullLift p Z} K ∧
      ∀ t (x y : X) (g : deckGroup p), g.val x.val = y.val →
        g.val (K (t,x)).val = (K (t,y)).val) ∧
    ∀ l : I → Handle k q → D, (∀ i, Continuous (l i) ∧ p ∘ l i = j ∘ i.val.2) →
    ∃ u : disks (I × deckGroup p) k ⟶ liftedPair p Z A, DiskCopies.Attachment u ∧
      ∀ (i : I × deckGroup p) x, (u.map ⟨i,x⟩).val =
        i.2.val (l i.1 (axis k q (OneLayer.coord k x)))

/-- Compare any two oriented characteristic classes on the same marked handle. -/
def change : Prop :=
  ∀ {B D : Type} [TopologicalSpace B] [T2Space B] [TopologicalSpace D]
    [ConnectedSpace D] {p : D → B}, regularCover p →
    ∀ {k q : ℕ} {b : Handle k q → B}, IsEmbedding b →
    ∀ l l' : Handle k q → D, Continuous l → p ∘ l = b → Continuous l' → p ∘ l' = b →
    ∀ {V A : Set B} (c c' : diskPair k ⟶ liftedPair p V A),
    (∀ x, (c.map x).val = l (axis k q (OneLayer.coord k x))) →
    (∀ x, (c'.map x).val = l' (axis k q (OneLayer.coord k x))) →
    ∀ z z' : H (diskPair k) k, IsGenerator ℤ z → IsGenerator ℤ z' →
    ∃ (g : deckGroup p) (s : ℤˣ), g.val ∘ l = l' ∧ z' = s.val • z ∧
      IsUnit (MonoidAlgebra.single g s.val) ∧
      pushH k c' z' = (rep (action p (MonoidHom.id _) V A) k).asAlgebraHom
        (MonoidAlgebra.single g s.val) (pushH k c z)

def extremes : Prop :=
  ∀ n, attachingSphere 0 n = ∅ ∧ belt n 0 = ∅

/-- The same lifted class admits an attaching map in general position.
Move the whole framing by one ambient isotopy, with arbitrary graph control. -/
def perturb : Prop :=
  ∀ {d k : ℕ} {L M : Closed.{0} d} {C : Cobordism L M} (T : TwoLayer C k),
    1 ≤ k → ∀ O : Set (T.middle.X × T.middle.X), IsOpen O → (∀ x, (x,x) ∈ O) →
    ∃ φ : ReorderData.Lower.LevelPath T.middle,
    (∀ t : unitInterval, ∀ x, (x,φ.act t.val x) ∈ O) ∧
    ∀ m : {m // m ∈ blocks T.upper},
    let a := fun x : Surface k => φ.act 1 (m.val.1.a (⟨x.val.val,x.property⟩,⟨0,by simp⟩))
    (∀ i : {i // i ∈ T.lower.marks},
      let P := {x | T.lower.outgoing.map (a x) ∈ i.val.2 '' belt k (d+1-k)}
      ∃ f : Surface k → E k,
        (∀ x r, T.lower.outgoing.map (a x) = i.val.2 r → f x = r.1.val) ∧
        ∃ α : ∀ x : P, LocalDegree.Chart k x.val, ∀ x : P, BeltCount.transverse (α x) f) ∧
    ∀ {D : Type} [TopologicalSpace D] [ConnectedSpace D] {p : D → C.W.X}, regularCover p →
    let Q := liftedPair p (range id) (range T.upper.old)
    ∀ u : diskPair (k+1) ⟶ Q,
    (∀ x, p (u.map x).val = m.val.2 (axis (k+1) (d-k) (OneLayer.coord (k+1) x))) →
    ∃ v : diskPair (k+1) ⟶ Q, pushH (↑(k+1 : ℕ)) v = pushH (↑(k+1 : ℕ)) u ∧
      ∀ x : Surface k, p (v.map x.val).val = T.upper.old (T.intermediate.outgoing.map (a x))

def endpoint (x : Surface 0) : diskPair 0 ⟶ supportedPair (Surface 0) univ :=
  ⟨TopCat.ofHom (ContinuousMap.const _ x), by
    intro y hy
    change ‖y.val‖ = 1 at hy
    simp [Subsingleton.elim y.val 0] at hy⟩

open scoped Classical in
/-- Ordering the two points by the boundary class relative to the chosen
lower generator incorporates both orientation choices. -/
def zeroEntries : Prop :=
  ∀ {d : ℕ} {L M : Closed.{0} d} {C : Cobordism L M} (T : TwoLayer C 0)
    {D : Type} [TopologicalSpace D] [ConnectedSpace D] {p : D → C.W.X}, regularCover p →
    let j := T.upper.old ∘ T.lower.afterStrip
    let V := range T.upper.old
    let A := j '' range T.lower.beforeStrip
    let Q := liftedPair p V A
    let I := {m // m ∈ T.lower.marks}
    let S := liftedSequence p (range id) (show A ⊆ V from by
      rintro _ ⟨x,_,rfl⟩
      exact ⟨_,rfl⟩)
    ∀ h : DegreewiseShortExact S,
    let δ := connecting h 1 0 (by decide) ≫ pushH 0 (forgetOuter p A V)
    ∀ l : I → Handle 0 (d+1-0) → D, (∀ i, Continuous (l i) ∧ p ∘ l i = j ∘ i.val.2) →
    ∀ (z : I → H (diskPair 0) 0) (c : I → (diskPair 0 ⟶ Q)), (∀ i, IsGenerator ℤ (z i)) →
    (∀ i x, ((c i).map x).val = l i (axis 0 (d+1-0) (OneLayer.coord 0 x))) →
    ∀ [m : Module (MonoidAlgebra ℤ (deckGroup p)) (H Q 0)],
    (∀ r (x : H Q 0), r • x = (rep (action p (MonoidHom.id _) V A) 0).asAlgebraHom r x) →
    ∀ b : Module.Basis I (MonoidAlgebra ℤ (deckGroup p)) (H Q 0),
    (∀ i, b i = pushH 0 (c i) (z i)) →
    ∀ (u : diskPair 1 ⟶ liftedPair p (range id) V)
      (w : H (diskPair 1) 1), IsGenerator ℤ w →
    ∀ a : Surface 0 → T.middle.X,
    (∀ x, p (u.map x.val).val = T.upper.old (T.intermediate.outgoing.map (a x))) →
    ∃ (e : DegreewiseShortExact (sequence HandleBoundary.K (diskPair 1)))
      (K : unitInterval × fullLift p V → fullLift p V),
    CoreData.Strong {y | p y.val ∈ range j} K ∧
    (∀ x : Surface 0, ∀ t : unitInterval,
      p (K (t,⟨(u.map x.val).val,u.mapsTo x.property⟩)).val =
        T.upper.old (Cocore.level T.lower.extension (a x) (unitInterval.symm t))) ∧
    let y := fun x : Surface 0 => (K (1,⟨(u.map x.val).val,u.mapsTo x.property⟩)).val
    ∀ i : I, ∃ σ : Bool ≃ Surface 0,
      absoluteToSupported ℤ (Surface 0) 0 (connecting e 1 0 (by decide) w) =
        pushH 0 (endpoint (σ true)) (z i) - pushH 0 (endpoint (σ false)) (z i) ∧
      ∀ g : deckGroup p,
      let hit := fun t => y (σ t) ∈ (g.val ∘ l i) '' belt 0 (d+1-0)
      (b.repr (δ (pushH 1 u w)) i).coeff g =
        (if hit true then 1 else 0) - (if hit false then 1 else 0)

/-- Use the lower marks before the strip, precisely as in Incidence.entries,
and the upper marks in the final body. -/
def stages : Prop :=
  ∀ {d k : ℕ} {L M : Closed.{0} d} {C : Cobordism L M} (T : TwoLayer C k)
    {D : Type} [TopologicalSpace D] [ConnectedSpace D] {p : D → C.W.X}, regularCover p →
    let j := T.upper.old ∘ T.lower.afterStrip
    let V := range T.upper.old
    let A := j '' range T.lower.beforeStrip
    let S := liftedSequence p (range id) (show A ⊆ V from by
      rintro _ ⟨x,_,rfl⟩
      exact ⟨_,rfl⟩)
    OneLayer.calculation (W := T.initial.W) p T.lower.beforeStrip T.lower.marks j V ∧
    OneLayer.calculation (W := T.intermediate.W) p T.upper.old (blocks T.upper) id (range id) ∧
    ∃ h : DegreewiseShortExact S,
    actsLinearly (action p (MonoidHom.id _) (range id) V) (action p (MonoidHom.id _) V A)
      (↑(k+1 : ℕ)) k (connecting h (↑(k+1 : ℕ)) k (by simp) ≫ pushH k (forgetOuter p A V))


/-- Identify the bottom of the filtration with the incoming end upstairs. -/
def incoming : Prop :=
  ∀ {d k : ℕ} {L M : Closed.{0} d} {C : Cobordism L M} (T : TwoLayer C k)
    {D : Type} [TopologicalSpace D] {p : D → C.W.X}, regularCover p →
    let A := (T.upper.old ∘ T.lower.afterStrip) '' range T.lower.beforeStrip
    A = T.upper.old '' range T.lower.old ∧
    range C.incoming.map ⊆ A ∧
    ∃ K : unitInterval × fullLift p A → fullLift p A,
      CoreData.Strong {x | p x.val ∈ range C.incoming.map} K ∧
      ∀ t x y (g : deckGroup p), g.val x.val = y.val → g.val (K (t,x)).val = (K (t,y)).val

open JointTopology.LocalDegree JointTopology.ChartSignSpec

/-- In the original upper basis the coefficient is computed using a moved
representative of that very class. The same motion works for all sheets. -/
def positiveEntries : Prop :=
  ∀ {d k : ℕ} {L M : Closed.{0} d} {C : Cobordism L M} (T : TwoLayer C k), 1 ≤ k →
    ∀ O : Set (T.middle.X × T.middle.X), IsOpen O → (∀ x, (x,x) ∈ O) →
    ∃ φ : ReorderData.Lower.LevelPath T.middle,
    (∀ t : unitInterval, ∀ x, (x,φ.act t.val x) ∈ O) ∧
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
      ∀ (m : {m // m ∈ blocks T.upper})
        (u₀ : diskPair (k+1) ⟶ liftedPair p (range id) V)
        (w : H (diskPair (k+1)) (↑(k+1 : ℕ))), IsGenerator ℤ w →
      (∀ x, p (u₀.map x).val = m.val.2 (axis (k+1) (d-k) (OneLayer.coord (k+1) x))) →
      let a := fun x : Surface k => φ.act 1 (m.val.1.a (⟨x.val.val,x.property⟩,⟨0,by simp⟩))
      ∃ u : diskPair (k+1) ⟶ liftedPair p (range id) V,
      pushH (↑(k+1 : ℕ)) u = pushH (↑(k+1 : ℕ)) u₀ ∧
      (∀ x : Surface k, p (u.map x.val).val = T.upper.old (T.intermediate.outgoing.map (a x))) ∧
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
      let P := {x | T.lower.outgoing.map (a x) ∈ i.val.2 '' belt k q}
      ∃ f : Surface k → E k,
      (∀ x r, T.lower.outgoing.map (a x) = i.val.2 r → f x = r.1.val) ∧
      ∃ α : ∀ x : P, Chart k x.val, (∀ x : P, BeltCount.transverse (α x) f) ∧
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
      (b.repr (δ (pushH (↑(k+1 : ℕ)) u₀ w)) i).coeff g =
        ∑ x : U, (s x).val * t.val * LinearSignSpec.sign (R x)

def result : Prop :=
  covers ∧ incoming ∧ layers ∧ stages ∧ (∀ k : ℕ, ∃ z : H (punctured k) k, IsGenerator ℤ z) ∧
  rowCoordinatesType.{0,0,0,0,0} ∧ OneLayer.statement ∧ Incidence.statement ∧
  perturb ∧ positiveEntries ∧ zeroEntries ∧ extremes ∧ change

end IndexGeometry.TOP08.HandleSpec
