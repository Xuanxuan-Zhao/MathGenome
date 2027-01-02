import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Bordism
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Collars

noncomputable section
open scoped Manifold ContDiff
open IndexGeometry.GEO12 IndexGeometry.TOP05.BordismSpec
namespace IndexGeometry.TOP05.NormalTransportSpec
universe u
variable {g : StructureGroup} {n : ℕ} {X : Type u} [TopologicalSpace X]

def Isotopy (A : Cycle g n X) (f : ℝ × A.M → V A.d) :=
  ContMDiffOn (𝓘(ℝ).prod A.M.model) 𝓘(ℝ,V A.d) ∞ f (Set.Icc 0 1 ×ˢ Set.univ) ∧
  (∀ t : Time, Embedded A.M (fun x => f (t.val,x))) ∧ ∀ x, f (0,x) = A.emb x

def Lift (A : Cycle g n X) (f : ℝ × A.M → V A.d)
    (D : Time × A.M → Datum g A.r A.d A.q) :=
  Family D ∧ (∀ t x, NormalAt A.M (fun y => f (t.val,y)) x (D (t,x))) ∧
  ∀ x, D (0,x) = A.data x

def transport : Prop :=
  ∀ {g n} {X : Type u} [TopologicalSpace X] (A : Cycle g n X) f,
    Isotopy A f → ∃ D, Lift A f D

/-- A square of embeddings fixed at the two ends, carrying the two given
lifts on opposite sides. The last edge is a homotopy over the fixed final embedding. -/
def independent : Prop :=
  ∀ {g n} {X : Type u} [TopologicalSpace X] (A : Cycle g n X) f h D E,
    Isotopy A f → Isotopy A h → Lift A f D → Lift A h E →
    (∀ x, f (1,x) = h (1,x)) →
    ∃ k : ℕ, ∃ a : Datum g k k k, Standard a ∧
    ∃ H : ℝ × ℝ × A.M → V (A.d+k),
    ∃ F : Time × Time × A.M → Datum g (A.r+k) (A.d+k) (A.q+k),
      ContMDiffOn (𝓘(ℝ).prod (𝓘(ℝ).prod A.M.model)) 𝓘(ℝ,V (A.d+k)) ∞ H
        (Set.Icc 0 1 ×ˢ (Set.Icc 0 1 ×ˢ Set.univ)) ∧ Family F ∧
      (∀ s t : Time, Embedded A.M (fun y => H (s.val,t.val,y)) ∧
        ∀ x, NormalAt A.M (fun y => H (s.val,t.val,y)) x (F (s,t,x))) ∧
      ∀ (t : Time) x,
        H (0,t.val,x) = Fin.append (f (t.val,x)) (0 : V k) ∧
        H (1,t.val,x) = Fin.append (h (t.val,x)) (0 : V k) ∧
        H (t.val,0,x) = Fin.append (A.emb x) (0 : V k) ∧
        H (t.val,1,x) = Fin.append (f (1,x)) (0 : V k) ∧
        OrderedSum (D (t,x)) a (F (0,t,x)) rfl rfl ∧
        OrderedSum (E (t,x)) a (F (1,t,x)) rfl rfl ∧ F (t,0,x) = F (0,0,x)

def Piece (T R : Trace g n X) (z : ℝ) :=
  ∃ i : T.W → R.W, Embedding T.W R.W i ∧
    ∃ hd : T.d = R.d, ∃ hq : T.q = R.q, ∀ w,
      R.height (i w) = (T.height w + z)/2 ∧ R.space (i w) = resize hd (T.space w) ∧
      R.label (i w) = T.label w ∧
      Carries (T.data w) (R.data (i w))
        (fun v => Fin.snoc (resize hd (Fin.init v)) (2 * v (Fin.last T.d))) (resize hq)

def glue : Prop :=
  ∀ {g n} {X : Type u} [TopologicalSpace X] (A B C : Cycle g n X) (T S : Trace g n X),
    Collar T A 0 → Collar T B 1 → Collar S B 0 → Collar S C 1 →
    ∃ R : Trace g n X, Collar R A 0 ∧ Collar R C 1 ∧ Piece T R 0 ∧ Piece S R 1 ∧
      ∀ y, (∃ w, R.height y = T.height w / 2 ∧
        ∃ hd : T.d = R.d, R.space y = resize hd (T.space w)) ∨
        (∃ w, R.height y = (S.height w + 1) / 2 ∧
        ∃ hd : S.d = R.d, R.space y = resize hd (S.space w))

/-- Insert the actual seam deformation with a change of speed. Projection
off the height axis identifies graph normals with slice normals. -/
def realize : Prop :=
  ∀ {g n} {X : Type u} [TopologicalSpace X] {A B : Cycle g n X} (D : Deformation A B),
    ∃ T : Trace g n X, Collar T A 0 ∧ Collar T B 1 ∧
    ∃ hd : T.d = A.d, ∃ hq : T.q = A.q, ∃ r : Time → Time,
      Continuous r ∧ Monotone r ∧ r 0 = 0 ∧ r 1 = 1 ∧
      ∃ i : Time × A.M ≃ T.W, ∀ (t : Time) x,
        T.height (i (t,x)) = t.val ∧ T.label (i (t,x)) = A.label x ∧
        resize hd (T.space (i (t,x))) = D.path ((r t).val,x) ∧
        Carries (T.data (i (t,x))) (D.data (r t,x))
          (fun v => resize hd (Fin.init v)) (resize hq)

def equivalence : Prop :=
  ∀ {g n} {X : Type u} [TopologicalSpace X], Equivalence (Bordant (g := g) (n := n) (X := X))

def ends : Prop :=
  ∀ {g n} {X : Type u} [TopologicalSpace X] {A B C D : Cycle g n X},
    Comparison A B → Comparison C D → (Bordant A C ↔ Bordant B D)

def Arc (p h : ℝ → ℝ) :=
  ContDiff ℝ ∞ p ∧ ContDiff ℝ ∞ h ∧
  Set.InjOn (fun t => (p t,h t)) (Set.Icc 0 1) ∧
  (∀ t ∈ Set.Icc (0:ℝ) 1, deriv p t ≠ 0 ∨ deriv h t ≠ 0) ∧
  (∀ t ∈ Set.Ioo (0:ℝ) 1, h t ∈ Set.Ioo (0:ℝ) 1) ∧
  ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Icc (0:ℝ) ε,
    p t = 0 ∧ p (1-t) = 1 ∧ h t = t ∧ h (1-t) = t

/-- The new real coordinate stays fixed. The imaginary coordinate follows
the arc normal from +1 to -1, so its identification at the far end is conjugated. -/
def Bent (A : Cycle g n X) (T : Trace g n X) :=
  ∃ p h a b : ℝ → ℝ, Arc p h ∧ Continuous a ∧ Continuous b ∧
    a 0 = 1 ∧ a 1 = -1 ∧
    (∀ t ∈ Set.Icc (0:ℝ) 1, a t ^ 2 + b t ^ 2 = 1 ∧
      a t * deriv p t + b t * deriv h t = 0) ∧
    ∃ hd : A.d + 2 = T.d, ∃ hq : A.q + 2 = T.q,
    ∃ L : Datum g 2 2 2, Standard L ∧
    ∃ i : A.M × Time ≃ T.W, ∀ (x : A.M) (t : Time),
      T.height (i (x,t)) = h t.val ∧ T.label (i (x,t)) = A.label x ∧
      T.space (i (x,t)) = resize hd (Fin.append (A.emb x) ![0,p t.val]) ∧
      ∃ c : Datum g (A.r+2) T.d T.q, OrderedSum (A.data x) L c hd hq ∧
        Carries c (T.data (i (x,t))) (fun v =>
          let y := resize hd.symm v
          let z := y (Fin.natAdd A.d (1 : Fin 2))
          Fin.snoc (resize hd (Fin.append (fun j => y (Fin.castAdd 2 j))
            ![y (Fin.natAdd A.d (0 : Fin 2)),a t.val * z])) (b t.val * z)) id

def inverse : Prop :=
  ∀ {g n} {X : Type u} [TopologicalSpace X] (A : Cycle g n X),
    ∃ B C Z : Cycle g n X, Union A B C ∧ Empty Z ∧ (g = .O → Stable A B) ∧
      ∃ T : Trace g n X, Bent A T ∧ Collar T C 0 ∧ Collar T Z 1

end IndexGeometry.TOP05.NormalTransportSpec
