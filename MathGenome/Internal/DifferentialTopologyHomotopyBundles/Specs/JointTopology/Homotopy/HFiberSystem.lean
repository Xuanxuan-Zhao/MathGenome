import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C4_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C2_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.LocalSystems

noncomputable section
open CategoryTheory Opposite HomologicalComplex
open P202Specs.SingularChains P202Specs.UniversalCoefficientsHomology P202Specs.CohomologyPairs
universe u v w
namespace JointTopology.Homotopy.HFiberSystem.Spec
open HCG HCG.Spec HReplacements.Spec HFiberWeak.Spec C4_2.Spec
set_option maxHeartbeats 900000

variable (A : Type v) [AddCommGroup A] (n : ℕ)
def H : TopCat.{u} ⥤ ModuleCat.{max u v} ℤ :=
  chainFunctor ℤ ℤ ⋙ (tensorFunctor ℤ A).mapHomologicalComplex _ ⋙
    HomologicalComplex.homologyFunctor _ _ n
def D : TopCat.{u}ᵒᵖ ⥤ ModuleCat.{max u v} ℤ :=
  (chainFunctor ℤ ℤ).op ⋙ dualComplexFunctor ℤ A (.down ℕ) ⋙
    HomologicalComplex.homologyFunctor _ _ n

variable {E B E' B' : Type u} [TopologicalSpace E] [TopologicalSpace B]
  [TopologicalSpace E'] [TopologicalSpace B'] (p : C(E,B)) (q : C(E',B'))

structure Action (V : B → ModuleCat.{w} ℤ)
    (t : ∀ {b c}, Path b c → (V b ⟶ V c)) : Prop where
  resp : ∀ {b c} (g h : Path b c), g.Homotopic h → t g = t h
  unit : ∀ b, t (Path.refl b) = 𝟙 _
  comp : ∀ {b c d} (g : Path b c) (h : Path c d), t (g.trans h) = t g ≫ t h

def system {V : B → ModuleCat.{w} ℤ} {t : ∀ {b c}, Path b c → (V b ⟶ V c)}
    (a : Action V t) : LocalSystems.System ℤ B where
  obj b := V b.as
  map := fun {b c} g => Quotient.lift (fun h : Path b.as c.as => t h) a.resp g
  map_id b := a.unit b.as
  map_comp := by rintro _ _ _ ⟨g⟩ ⟨h⟩; exact a.comp g h

def Coordinates (V : B → ModuleCat.{w} ℤ)
    (t : ∀ {b c}, Path b c → (V b ⟶ V c)) : Prop :=
  Action V t ∧ ∀ {b c d} (g : Path b d) (h : Path c d),
    t (g.trans h.symm) ≫ t h = t g ∧
    ∀ l : Path b b, t l.symm ≫ t (l.trans g) = t g

abbrev Moves := ∀ {b c : B}, Path b c → C(hofib p b,hofib p c)
def Correct (T : Moves p) : Prop := ∀ {b c} (g : Path b c) x, T g x = move p g x

def systemsType : Prop :=
  ∀ {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] (p : C(E,B)),
  ∃ T : Moves p, Correct p T ∧ ∀ (A : Type v) [AddCommGroup A] (n : ℕ),
    Coordinates (fun b => (H A n).obj (TopCat.of (hofib p b)))
      (fun g => (H A n).map (TopCat.ofHom (T g))) ∧
    Coordinates (fun b => (D A n).obj (op (TopCat.of (hofib p b))))
      (fun g => (D A n).map (TopCat.ofHom (T g.symm)).op)

def Constant (b : B) (j : C(Fiber p b,hofib p b)) : Prop :=
  ∀ x, (forgetK (j x)).val = constantPath p (forgetK x).val

def comparisonType : Prop :=
  ∀ {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] [Generated E] [Generated B]
    (p : C(E,B)), C1_5.Spec.IsSerreFibration p → ∀ b, ∃ j : C(Fiber p b,hofib p b),
    Constant p b j ∧ ∀ (A : Type v) [AddCommGroup A] (n : ℕ),
      IsIso ((H A n).map (TopCat.ofHom j)) ∧ IsIso ((D A n).map (TopCat.ofHom j).op)

def image (f : C(E,E')) (k : C(B,B')) (e : ∀ x, q (f x) = k (p x))
    {b : B} (x : hofib p b) : hofib q (k b) :=
  pack q (f (pathSource p (forgetK x).val))
    ⟨k.comp (track p x).toContinuousMap,
      (congrArg k (track p x).source).trans (e _).symm, congrArg k (track p x).target⟩

def naturalType : Prop :=
  ∀ {E B E' B' : Type u} [TopologicalSpace E] [TopologicalSpace B]
    [TopologicalSpace E'] [TopologicalSpace B'] (p : C(E,B)) (q : C(E',B'))
    (f : C(E,E')) (k : C(B,B')) (e : ∀ x, q (f x) = k (p x)),
  ∃ (F : ∀ b, C(hofib p b,hofib q (k b))) (G : ∀ b, C(Fiber p b,Fiber q (k b))),
    (∀ b x, F b x = image p q f k e x) ∧
    (∀ b x, (forgetK (G b x)).val = f (forgetK x).val) ∧
    (∀ b (j : C(Fiber p b,hofib p b)) (i : C(Fiber q (k b),hofib q (k b))),
      Constant p b j → Constant q (k b) i → (F b).comp j = i.comp (G b)) ∧
    ∀ (T : Moves p) (U : Moves q), Correct p T → Correct q U →
    ∀ (A : Type v) [AddCommGroup A] (n : ℕ) {b c} (g : Path b c),
      (H A n).map (TopCat.ofHom (T g)) ≫ (H A n).map (TopCat.ofHom (F c)) =
        (H A n).map (TopCat.ofHom (F b)) ≫ (H A n).map (TopCat.ofHom (U (g.map k.continuous))) ∧
      (D A n).map (TopCat.ofHom (F b)).op ≫ (D A n).map (TopCat.ofHom (T g.symm)).op =
        (D A n).map (TopCat.ofHom (U (g.map k.continuous).symm)).op ≫
          (D A n).map (TopCat.ofHom (F c)).op

end JointTopology.Homotopy.HFiberSystem.Spec
