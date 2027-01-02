import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Localization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomRing
import Mathlib.CategoryTheory.Monoidal.Mon

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open MonoidalCategory
open scoped OnePoint unitInterval TensorProduct
namespace IndexGeometry.TOP05.StructuredBordismSpec
open OrthogonalSpec ConvolutionSpec ThomLevels Sequential TriangleSpec LocalizationSpec
set_option backward.isDefEq.respectTransparency false

/-- The laws in ConvolutionSpec.coherent with the witnesses exposed so
that the module construction can use the very same product. -/
def Coherent [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]
    (d : ∀ A B : Sp.{0}, Day A B (A ⊗ B))
    (s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n) : Prop :=
    (∀ n, s n ⟨∞⟩ = ((𝟙_ Sp.{0}).val.level n).point) ∧
    (∀ m n (j : J m n) k, (𝟙_ Sp.{0}).val.act j (s m ⟨k⟩) = s n ⟨compose j k⟩) ∧
    (∀ (A B C D : Sp.{0}) (f : Map A C) (g : Map B D) a b x y,
      (show Map _ _ from (show A ⟶ C from f) ⊗ₘ (show B ⟶ D from g)).level _ ((d A B).p a b x y) =
        (d C D).p a b (f.level a x) (g.level b y)) ∧
    (∀ a b c, ∃ j : J (a+(b+c)) (a+b+c),
      (∀ (x : V a) (y : V b) (z : V c), realizes j (joinV x (joinV y z)) (joinV (joinV x y) z)) ∧
      ∀ (A B C : Sp.{0}) x y z,
        (show Map _ _ from (α_ A B C).hom).level _
          ((d (A ⊗ B) C).p _ c ((d A B).p a b x y) z) =
          (A ⊗ B ⊗ C).val.act j ((d A (B ⊗ C)).p a _ x ((d B C).p b c y z))) ∧
    (∀ a b, ∃ j : J (b+a) (a+b), (∀ (x : V b) (y : V a), realizes j (joinV x y) (joinV y x)) ∧
      ∀ (A B : Sp.{0}) x y,
        (show Map _ _ from (β_ A B).hom).level _ ((d A B).p a b x y) =
          (B ⊗ A).val.act j ((d B A).p b a y x)) ∧
    (∀ a, ∃ l : J a (0+a), ∃ r : J a (a+0),
      (∀ x, realizes l x (joinV (0 : V 0) x) ∧ realizes r x (joinV x (0 : V 0))) ∧
      ∀ (A : Sp.{0}) x,
        (show Map _ _ from (λ_ A).hom).level _ ((d _ A).p 0 a (s 0 ⟨unit 0⟩) x) = A.val.act l x ∧
        (show Map _ _ from (ρ_ A).hom).level _ ((d A _).p a 0 x (s 0 ⟨unit 0⟩)) = A.val.act r x) ∧
    ∀ B : Sp.{0}, ∃ (R : Sp.{0} ⥤ Sp.{0}) (adj : tensorRight B ⊣ R)
      (h : ∀ C, EndData B C) (e : ∀ C, R.obj C ≅ ⟨(h C).diagram,(h C).valid⟩),
      ∀ A C (f : Map (A ⊗ B) C) a b x y,
        (show SectionMap a B C from (h C).equiv a
          ((show Map _ _ from adj.homEquiv A C f ≫ (e C).hom).level a x)).app b y =
          f.level _ ((d A B).p a b x y)

abbrev Seq := SequentialSpectrum.{0}
abbrev Levels := ℕ → BasedSpace.{0}
abbrev Products (X : Levels) := ∀ r s, X r → X s → X (r+s)
abbrev Doubles (X : Levels) := ∀ r, BasedMap (suspension (suspension (X r))) (X (r+1))

structure Thom where
  A : Utower
  R : ThomRingSpec.Ring A
  d : Doubles A.level
  E : Seq
  finite : A.finiteReduction
  blocks : A.blocks
  compare : ThomRingSpec.comparison R
  swap : ThomRingSpec.swapHomotopy R
  stages : interleaves A.level d E
  coord : ∀ r (t u : I), t ≠ 0 → t ≠ 1 → u ≠ 0 → u ≠ 1 → ∀ x,
    d r (suspMk _ t (suspMk _ u x)) = ThomRingSpec.shift R r ⟨chart t,chart u⟩ x

/-- A middle complex-coordinate ring permits multiplicative roofs. -/
structure Middle where
  X : Levels
  d : Doubles X
  E : Seq
  stages : interleaves X d E
  act : ∀ {r s}, (Fin r ≃ Fin s) → BasedMap (X r) (X s)
  id : ∀ r x, act (Equiv.refl (Fin r)) x = x
  comp : ∀ {r s t} (e : Fin r ≃ Fin s) (f : Fin s ≃ Fin t) x,
    act (e.trans f) x = act f (act e x)
  mul : ∀ r s, X r → X s → X (r+s)
  cont : ∀ r s, Continuous (X := Spaces.product (X r) (X s))
    (fun p => mul r s p.1 p.2)
  left : ∀ r s y, mul r s ((X r).point) y = (X (r+s)).point
  right : ∀ r s x, mul r s x ((X s).point) = (X (r+s)).point
  natural : ∀ {r s t u} (e : Fin r ≃ Fin t) (f : Fin s ≃ Fin u) x y,
    act (ThomRingSpec.sum e f) (mul r s x y) = mul t u (act e x) (act f y)
  assoc : ∀ r s t x y z, act (finCongr (Nat.add_assoc r s t)) (mul (r+s) t (mul r s x y) z) =
    mul r (s+t) x (mul s t y z)
  symm : ∀ r s x y, act finAddFlip (mul r s x y) = mul s r y x
  η : ∀ r, BasedMap (compactify (JointTopology.Bundles.Frames.Std ℂ r)) (X r)
  equivariant : ∀ {r s} (e : Fin r ≃ Fin s) (v : JointTopology.Bundles.Frames.Std ℂ r),
    act e (η r (OnePoint.some v)) = η s (OnePoint.some (v ∘ e.symm))
  add : ∀ r s (v : JointTopology.Bundles.Frames.Std ℂ r) (w : JointTopology.Bundles.Frames.Std ℂ s),
    mul r s (η r (OnePoint.some v)) (η s (OnePoint.some w)) =
      η (r+s) (OnePoint.some (Fin.append v w))
  one : ∀ r x, act (finCongr (Nat.zero_add r))
    (mul 0 r (η 0 (OnePoint.some 0)) x) = x
  coord : ∀ r (t u : I), t ≠ 0 → t ≠ 1 → u ≠ 0 → u ≠ 1 → ∀ x,
    d r (suspMk _ t (suspMk _ u x)) = act (finCongr (Nat.add_comm 1 r))
      (mul 1 r (η 1 (OnePoint.some (fun _ => (⟨chart t,chart u⟩ : ℂ)))) x)

def transport {X Y : BasedSpace.{0}} (h : X = Y) (x : X) : Y := h ▸ x

def evenMap {X Y : Levels} {E F : Seq}
    (h : ∀ r, E.obj.stage (2*r) = X r) (k : ∀ r, F.obj.stage (2*r) = Y r)
    (f : E ⟶ F) (r : ℕ) (x : X r) : Y r :=
  transport (k r) (f.hom.level _ (transport (h r).symm x))

def OnProducts {X Y : Levels} (m : Products X) (n : Products Y)
    (f : ∀ r, X r → Y r) : Prop :=
  ∀ r s x y, f (r+s) (m r s x y) = n r s (f r x) (f s y)

def first (B : Middle) (T : Thom) (f : B.E ⟶ T.E) : Prop :=
  let a := evenMap (X := B.X) (Y := T.A.level)
    (fun r => (B.stages r).1) (fun r => (T.stages r).1) f
  stableEquivalences f ∧ OnProducts B.mul T.R.mul a ∧
    (∀ r v, a r (B.η r v) = T.R.η r v) ∧
    ∀ r s (e : Fin r ≃ Fin s) x, a s (B.act e x) = T.R.act e (a r x)

abbrev orthLevels (R : Sp.{0}) : Levels := fun r => R.val.level (2*r)

variable [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]
  (d : ∀ A B : Sp.{0}, Day A B (A ⊗ B))
  (s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n)
  (R : Sp.{0}) [MonObj R]

def orthMul : Products (orthLevels R) := fun r t x y =>
  transport (congrArg R.val.level (Nat.mul_add 2 r t).symm)
    ((show Map _ _ from MonObj.mul (X := R)).level _ ((d R R).p _ _ x y))

def pairIndex {r : ℕ} (i : Fin r) (j : Fin 2) : Fin (2*r) :=
  finCongr (Nat.mul_comm r 2) (finProdFinEquiv (i,j))

/-- The sphere is generated by its degree zero unit under the two
successive structure maps. The sequential map enforces these on all
interval coordinates, accounting for the different charts. -/
def second (B : Middle) (g : B.E ⟶ restrict R) : Prop :=
  let b := evenMap (X := B.X) (Y := orthLevels R)
    (fun r => (B.stages r).1) (fun _ => rfl) g
  OnProducts B.mul (orthMul d R) b ∧
    b 0 (B.η 0 (OnePoint.some 0)) = (show Map _ _ from MonObj.one (X := R)).level 0 (s 0 ⟨unit 0⟩) ∧
    ∀ r t (e : Fin r ≃ Fin t), ∃ p : Total (2*r) (2*t), p.vec = 0 ∧
      (∀ v i j, p.emb v (pairIndex (e i) j) = v (pairIndex i j)) ∧
      ∀ x, b t (B.act e x) = R.val.act (OnePoint.some p) (b r x)

abbrev G (E : Seq) (j : ℤ) := (stableGroupFunctor j).obj E
abbrev degree (j : ℤ) (n : ℕ) := excessDegree j + n + 2
abbrev Loop (E : Seq) (j : ℤ) (n : ℕ) :=
  CubicalLoop (degree j n) (E.obj.stage (tailStart j + n))

def cls {E : Seq} {j : ℤ} {n : ℕ} (a : Loop E j n) : G E j :=
  colimit.ι (stablePiDiagram E.obj j) n (Quotient.mk' a)

abbrev PiMul (E : Seq) := ∀ i j : ℤ, G E i →+ G E j →+ G E (i+j)

def eval {E : Seq} {X : Levels} (h : ∀ r, E.obj.stage (2*r) = X r)
    {i : ℤ} {n r : ℕ} (e : tailStart i + n = 2*r) (a : Loop E i n)
    (v : Fin (degree i n) → I) : X r :=
  transport ((congrArg E.obj.stage e).trans (h r)) (a v)

/-- Representatives use consecutive cubical blocks in the given order.
The stabilizing levels are even, so moving a level block past an input
sphere introduces no sign. -/
def Induced {E : Seq} {X : Levels} (h : ∀ r, E.obj.stage (2*r) = X r)
    (m : Products X) (P : PiMul E) : Prop :=
  (∀ i (x : G E i), ∃ n r, tailStart i + n = 2*r ∧
    ∃ a : Loop E i n, @cls E i n a = x) ∧
  ∀ (i j : ℤ) (n k r t : ℕ) (e : tailStart i + n = 2*r)
    (f : tailStart j + k = 2*t) (a : Loop E i n) (b : Loop E j k),
    ∃ l, ∃ u : tailStart (i+j) + l = 2*(r+t),
    ∃ v : degree (i+j) l = degree i n + degree j k,
    ∃ c : Loop E (i+j) l, @cls E (i+j) l c = P i j (@cls E i n a) (@cls E j k b) ∧
      ∀ w, let z := w ∘ (finCongr v).symm
           eval h u c w = m r t (eval h e a (fun x => z (Fin.castAdd _ x)))
             (eval h f b (fun y => z (Fin.natAdd _ y)))

def Compatible {E F : Seq} (P : PiMul E) (Q : PiMul F) (f : E ⟶ F) : Prop :=
  ∀ i j x y, (stableGroupFunctor (i+j)).map f (P i j x y) =
    Q i j ((stableGroupFunctor i).map f x) ((stableGroupFunctor j).map f y)

variable [Preadditive TelescopeSpec.H.{0}]

def Localizes (S : Submonoid ℤ) {E F D : Seq} (f : D ⟶ E) (g : D ⟶ F) : Prop :=
  (∃ i : L.obj E ⟶ L.obj F, L.map f ≫ i = L.map g ∧ Inverts S i ∧ Universal S i) ∧
  ∀ j, ∃ e : (G E j ⊗[ℤ] Localization S) ≃+ G F j,
    ∀ x, e ((stableGroupFunctor j).map f x ⊗ₜ[ℤ] 1) = (stableGroupFunctor j).map g x

def result : Prop :=
  ∀ [Preadditive TelescopeSpec.H.{0}] [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]
    (d : ∀ A B : Sp.{0}, Day A B (A ⊗ B))
    (s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n),
    Coherent d s → ∀ (p : ℕ) (hp : p.Prime),
    ∃ (R : Sp.{0}) (_ : MonObj R) (_ : IsCommMonObj R)
      (T : Thom) (B : Middle) (f : B.E ⟶ T.E) (g : B.E ⟶ restrict R),
      first B T f ∧ second d s R B g ∧ Localizes (away p hp) f g ∧
      ∃ (P : PiMul T.E) (Q : PiMul (restrict R)) (U : PiMul B.E),
        Induced (X := T.A.level) (fun r => (T.stages r).1) T.R.mul P ∧
        Induced (X := orthLevels R) (fun _ => rfl) (orthMul d R) Q ∧
        Induced (X := B.X) (fun r => (B.stages r).1) B.mul U ∧
        Compatible U P f ∧ Compatible U Q g

end IndexGeometry.TOP05.StructuredBordismSpec
