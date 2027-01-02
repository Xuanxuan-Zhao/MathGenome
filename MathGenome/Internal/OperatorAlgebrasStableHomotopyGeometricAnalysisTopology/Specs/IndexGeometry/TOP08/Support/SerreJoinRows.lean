import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SerreJoinFamilies

noncomputable section
open Classical
open P202Specs.SingularChains (face)
namespace IndexGeometry.TOP08.SerreJoin.Rows
open DualCells ThickFibre Families
variable {P Y X W G : Type} [TopologicalSpace P] [TopologicalSpace Y]
  [TopologicalSpace X] [TopologicalSpace W] [AddCommGroup G]

def Over (p : C(W,P)) (f g : C(X,W)) : Prop :=
  ∃ H : f.Homotopy g, ∀ t x, p (H (t,x)) = p (f x)

structure Transport (R : C(P,Y)) (y : Y) where
  u : ∀ {i} (b : S Y i), C(Family R b,Fibre R y)
  back : ∀ {i} (b : S Y i), C(Fibre R y,Family R b)
  forward : ∀ {i} (b : S Y i) x, forget R y (u b x) = Families.start R b x
  reverse : ∀ {i} (b : S Y i) x, Families.start R b (back b x) = forget R y x
  left : ∀ {i} (b : S Y i), Over (Families.start R b) (.id _) ((back b).comp (u b))
  right : ∀ {i} (b : S Y i), Over (forget R y) (.id _) ((u b).comp (back b))
  faces : ∀ {i} (b : S Y (i+1)) (a : Fin (i+2)),
    Over (forget R y) ((u (face a b)).comp (reindex R b a)) (u b)

variable {R : C(P,Y)} {y : Y} {q : ℕ}
def closed (R : C(P,Y)) (B : Set P) (i : ℕ) : ∀ q, AddSubgroup (J R B i q)
  | 0 => ⊤
  | q+1 => (v R B i q).ker

structure Result (E : Encoding R) (B : Set P) (T : Transport R y)
    (c : ZChain (Fibre R y) q → G) (π : ∀ i, J R B i q → ChainsAt Y G i) : Prop where
  row : ∀ i, Presents (· ∈ closed R B i q) (· ∈ (v R B i q).range) (π i)
  faces : ∀ i z, z ∈ closed R B (i+1) q → π i (h R B i q z) = diff (π (i+1) z)
  single : ∀ {i} (b : S Y i) z, relCycle (Families.start R b ⁻¹' B) z →
    π i (Families.insert E B b q z) = Finsupp.single b (c (push (T.u b) q z))
  edge : ∀ z, relCycle (forget R y ⁻¹' B) z → ∃ x ∈ closed R B 0 q,
    (π 0 x).sum (fun _ m => m) = c z ∧
    supported B (ε R B q x - push (forget R y) q z)
  evaluate : ∀ (V : S P q → ℤ), (∀ s, inside B s → V s = 0) →
    ∀ value : G →+ ℤ, (∀ z, relCycle (forget R y ⁻¹' B) z →
      value (c z) = (push (forget R y) q z).sum (fun s m => m * V s)) →
    ∀ i (e : J R B i q →+ ZChain Y i),
      (∀ s, e (gen B s) = Finsupp.single s.σ (V s.τ)) →
      ∀ x ∈ closed R B i q, (π i x).sum (fun s m => Finsupp.single s (value m)) = e x

def statement : Prop := ∀ {P Y G : Type} [TopologicalSpace P] [TopologicalSpace Y]
  [AddCommGroup G] {R : C(P,Y)} {y : Y} {q : ℕ} (E : Encoding R) (B : Set P)
  (T : Transport R y) (c : ZChain (Fibre R y) q → G),
  Presents (relCycle (forget R y ⁻¹' B)) (relZero (forget R y ⁻¹' B)) c →
  ∃ π, Result E B T c π
end IndexGeometry.TOP08.SerreJoin.Rows
