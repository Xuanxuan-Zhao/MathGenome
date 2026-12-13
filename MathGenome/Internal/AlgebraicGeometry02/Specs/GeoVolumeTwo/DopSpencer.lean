import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DopAnalytic
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DOP01

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
namespace GeoVolumeTwo.Spencer
open Analytification Differential AnalyticD
set_option backward.isDefEq.respectTransparency false

variable {X : Space} {T : TopCat.{0}} {O : Functions T}

def Bundle (E : OModule O) : Prop :=
  ∀ x : T, ∃ U : Opens T, x ∈ U ∧ ∃ r : ℕ, ∃ b : Fin r → Sec E.F U,
    ∀ V (h : V ≤ U), Function.Bijective (fun c : Fin r → Sec O.F V =>
      ∑ i, E.mul (c i) (restrict E.F h (b i)))

def AlgInduces (L : LeftModule X) (c : AlgebraicConnection X L.M) : Prop :=
  ∀ {U} (P : Op X U), AlgebraicField P → c.nabla P = L.act P

def AlgForward : Prop :=
  ∀ (X : Space), SmoothVariety X → ∀ L : LeftModule X,
    ∃! c : AlgebraicConnection X L.M, AlgInduces L c ∧ AlgebraicFlat c

def AnForward : Prop :=
  ∀ {T : TopCat.{0}} {O : Functions T} (L : DModule O),
    ∃! c : Connection L.toOModule, Induces L c ∧ Flat c

def AlgBackward : Prop :=
  ∀ (X : Space), SmoothVariety X → ∀ E : X.left.Modules, IsFiniteLocallyFree E →
    ∀ c : AlgebraicConnection X E, AlgebraicFlat c →
      ∃! L : LeftModule X, ∃ h : E = L.M, AlgInduces L (h ▸ c)

def AnBackward : Prop :=
  ∀ (X : Space) [Fact (good X)], SmoothVariety X →
    ∀ (B : AnalyticFunctor) (O : Functions (An X)), Holomorphic X B O →
    ∀ E : OModule O, Bundle E → ∀ c : Connection E, Flat c →
      ∃! L : DModule O, ∃ h : E = L.toOModule, Induces L (h ▸ c)

def AlgMaps : Prop :=
  ∀ (X : Space), SmoothVariety X → ∀ L N : LeftModule X,
    IsFiniteLocallyFree L.M → IsFiniteLocallyFree N.M →
    ∀ (c : AlgebraicConnection X L.M) (e : AlgebraicConnection X N.M),
    AlgInduces L c → AlgInduces N e → ∀ f : L.M ⟶ N.M,
    (∀ U (P : Op X U), P ∈ operators X U → ∀ s : Sections L U,
      f.app U (L.act P s) = N.act P (f.app U s)) ↔
    ∀ U (P : Op X U), AlgebraicField P → ∀ s : Sections L U,
      f.app U (c.nabla P s) = e.nabla P (f.app U s)

def AnMaps : Prop :=
  ∀ (X : Space) [Fact (good X)], SmoothVariety X →
    ∀ (B : AnalyticFunctor) (O : Functions (An X)), Holomorphic X B O →
    ∀ L N : DModule O, Bundle L.toOModule → Bundle N.toOModule →
    ∀ (c : Connection L.toOModule) (e : Connection N.toOModule),
    Induces L c → Induces N e → ∀ f : L.F ⟶ N.F,
    (∀ U (g : Sec O.F U) s, f.hom.app (op U) (L.mul g s) = N.mul g (f.hom.app (op U) s)) →
    (LinearOverD (L := L) (N := N) f ↔
    ∀ U (P : Operator O U), VectorField P → ∀ s : Sec L.F U,
      f.hom.app (op U) (c.nabla P s) = e.nabla P (f.hom.app (op U) s))


namespace Alg
variable (X : Space)

abbrev R (U : X.left.Opens) := ↥Γ(X.left,U)
abbrev P (U : X.left.Opens) := Op X U
abbrev S (M : LeftModule X) (U : X.left.Opens) := Sections M U
abbrev valid {U : X.left.Opens} (A : P X U) := A ∈ operators X U
abbrev ord {U : X.left.Opens} (m : ℤ) (A : P X U) := orderLE m A
abbrev ev {U : X.left.Opens} (A : P X U) (f : R X U) :=
  A ⟨U,show U ≤ U from le_rfl⟩ f
abbrev rst (M : LeftModule X) {U V : X.left.Opens} (h : V ≤ U) (s : S X M U) : S X M V :=
  rest M h s

/-- Homological index q denotes cochain degree -q. The pure symbol w(v)
stands for 1 tensor the wedge of the tuple v. -/
structure Data where
  term : ℕ → LeftModule X
  w : ∀ {U : X.left.Opens} {q : ℕ}, (Fin q → P X U) → S X (term q) U
  d : ∀ (q : ℕ) (U : X.left.Opens), S X (term (q+1)) U →+ S X (term q) U
  aug : ∀ U, S X (term 0) U →+ R X U

variable {X} (C : Data X)

def bracketPart {U : X.left.Opens} : ∀ {q : ℕ}, (Fin (q+1) → P X U) → S X (C.term q) U
  | 0, _ => 0
  | q+1, v => ∑ i : Fin (q+2), ∑ j : Fin (q+1),
      if i < i.succAbove j then
        (-1 : ℤ)^(i.val + (i.succAbove j).val) •
          C.w (Fin.cons (v i * v (i.succAbove j) - v (i.succAbove j) * v i)
            (v ∘ i.succAbove ∘ j.succAbove))
      else 0

structure Laws : Prop where
  natural : ∀ {U V : X.left.Opens} (h : V ≤ U) {q : ℕ} (v : Fin q → P X U),
    (∀ i, AlgebraicField (v i)) → rst X (C.term q) h (C.w v) = C.w (fun i => res h (v i))
  alternating : ∀ {U : X.left.Opens} {q : ℕ} (v : Fin q → P X U),
    (∀ i, AlgebraicField (v i)) → ∀ i j, i ≠ j → v i = v j → C.w v = 0
  additive : ∀ {U : X.left.Opens} {q : ℕ} (v : Fin q → P X U),
    (∀ i, AlgebraicField (v i)) → ∀ i A, AlgebraicField A →
    C.w (Function.update v i (v i + A)) = C.w v + C.w (Function.update v i A)
  balanced : ∀ {U : X.left.Opens} {q : ℕ} (v : Fin q → P X U),
    (∀ i, AlgebraicField (v i)) → ∀ i (f : R X U),
    C.w (Function.update v i (mult f * v i)) = (C.term q).act (mult f) (C.w v)
  formula : ∀ {U : X.left.Opens} {q : ℕ} (v : Fin (q+1) → P X U),
    (∀ i, AlgebraicField (v i)) → C.d q U (C.w v) =
      (∑ i, (-1 : ℤ)^i.val • (C.term q).act (v i) (C.w (v ∘ i.succAbove))) +
        bracketPart C v
  linear : ∀ q U (A : P X U), valid X A → ∀ s,
    C.d q U ((C.term (q+1)).act A s) = (C.term q).act A (C.d q U s)
  restrict_d : ∀ q U V (h : V ≤ U) s,
    rst X (C.term q) h (C.d q U s) = C.d q V (rst X (C.term (q+1)) h s)
  evaluate : ∀ U (A : P X U), valid X A →
    C.aug U ((C.term 0).act A (C.w Fin.elim0)) = ev X A (1)
  aug_linear : ∀ U (A : P X U), valid X A → ∀ s,
    C.aug U ((C.term 0).act A s) = ev X A (C.aug U s)
  restrict_aug : ∀ U V (h : V ≤ U) s,
    X.left.presheaf.map (homOfLE h).op (C.aug U s) = C.aug V (rst X (C.term 0) h s)
  onto : ∀ U, Function.Surjective (C.aug U)
  square : ∀ q U s, C.d q U (C.d (q+1) U s) = 0
  aug_d : ∀ U s, C.aug U (C.d 0 U s) = 0

abbrev Index (n q : ℕ) := Fin q ↪o Fin n

open Classical in
def expand {U : X.left.Opens} {n q : ℕ} (b : Fin n → P X U)
    (a : Index n q → P X U) : S X (C.term q) U :=
  ∑ i, (C.term q).act (a i) (C.w (fun j => b (i j)))

def BasisOn {U : X.left.Opens} {n : ℕ} (b : Fin n → P X U) : Prop :=
  (∀ i, AlgebraicField (b i)) ∧ (∀ i j, Commute (b i) (b j)) ∧
  (∀ A : P X U, AlgebraicField A → ∃! f : Fin n → R X U, A = ∑ i, mult (f i) * b i) ∧
  ∀ q (s : S X (C.term q) U), ∃! a : Index n q → P X U,
    (∀ i, valid X (a i)) ∧ s = expand C b a

def step {U : X.left.Opens} {n : ℕ} (b : Fin n → P X U)
    (q : ℕ) (m : ℤ) (s : S X (C.term q) U) : Prop :=
  ∃ a : Index n q → P X U, (∀ i, ord X (m-q) (a i)) ∧ s = expand C b a

/-- Exactness on homogeneous representatives, with right multiplication by
the commuting frame giving the Koszul differential by Laws.formula. -/
def Graded {U : X.left.Opens} {n : ℕ} (b : Fin n → P X U) : Prop :=
  (∀ q m s, step C b (q+1) m s → step C b q m (C.d q U s)) ∧
  (∀ q m s, step C b (q+1) m s → step C b q (m-1) (C.d q U s) →
    ∃ t, step C b (q+2) m t ∧ step C b (q+1) (m-1) (s - C.d (q+1) U t)) ∧
  ∀ m s, step C b 0 m s → (m = 0 → C.aug U s = 0) →
    ∃ t, step C b 1 m t ∧ step C b 0 (m-1) (s - C.d 0 U t)

def Resolves (n : ℕ) : Prop :=
  Laws C ∧ (∀ x : X.left, ∃ U : X.left.Opens, x ∈ U ∧ ∃ b : Fin n → P X U,
    ∀ V (h : V ≤ U), BasisOn C (fun i => res h (b i)) ∧
      Graded C (fun i => res h (b i))) ∧
  (∀ q U s, C.d q U s = 0 → ∀ x ∈ U, ∃ V, ∃ h : V ≤ U, x ∈ V ∧
    ∃ t, C.d (q+1) V t = rst X (C.term (q+1)) h s) ∧
  ∀ U s, C.aug U s = 0 → ∀ x ∈ U, ∃ V, ∃ h : V ≤ U, x ∈ V ∧
    ∃ t, C.d 0 V t = rst X (C.term 0) h s

end Alg

namespace Hol
variable (O : Functions T)

abbrev R (U : Opens T) := Sec O.F U
abbrev P (U : Opens T) := Operator O U
abbrev S (M : DModule O) (U : Opens T) := Sec M.F U
abbrev valid {U : Opens T} (A : P O U) := DifferentialOperator A
abbrev ord {U : Opens T} (m : ℤ) (A : P O U) := Natural A ∧ orderTest (m+1).toNat A
abbrev ev {U : Opens T} (A : P O U) (f : R O U) :=
  A ⟨U,show U ≤ U from le_rfl⟩ f
abbrev rst (M : DModule O) {U V : Opens T} (h : V ≤ U) (s : S O M U) : S O M V :=
  restrict M.F h s

/-- Homological index q denotes cochain degree -q. The pure symbol w(v)
stands for 1 tensor the wedge of the tuple v. -/
structure Data where
  term : ℕ → DModule O
  w : ∀ {U : Opens T} {q : ℕ}, (Fin q → P O U) → S O (term q) U
  d : ∀ (q : ℕ) (U : Opens T), S O (term (q+1)) U →+ S O (term q) U
  aug : ∀ U, S O (term 0) U →+ R O U

variable {O} (C : Data O)

def bracketPart {U : Opens T} : ∀ {q : ℕ}, (Fin (q+1) → P O U) → S O (C.term q) U
  | 0, _ => 0
  | q+1, v => ∑ i : Fin (q+2), ∑ j : Fin (q+1),
      if i < i.succAbove j then
        (-1 : ℤ)^(i.val + (i.succAbove j).val) •
          C.w (Fin.cons (v i * v (i.succAbove j) - v (i.succAbove j) * v i)
            (v ∘ i.succAbove ∘ j.succAbove))
      else 0

structure Laws : Prop where
  natural : ∀ {U V : Opens T} (h : V ≤ U) {q : ℕ} (v : Fin q → P O U),
    (∀ i, VectorField (v i)) → rst O (C.term q) h (C.w v) = C.w (fun i => cut h (v i))
  alternating : ∀ {U : Opens T} {q : ℕ} (v : Fin q → P O U),
    (∀ i, VectorField (v i)) → ∀ i j, i ≠ j → v i = v j → C.w v = 0
  additive : ∀ {U : Opens T} {q : ℕ} (v : Fin q → P O U),
    (∀ i, VectorField (v i)) → ∀ i A, VectorField A →
    C.w (Function.update v i (v i + A)) = C.w v + C.w (Function.update v i A)
  balanced : ∀ {U : Opens T} {q : ℕ} (v : Fin q → P O U),
    (∀ i, VectorField (v i)) → ∀ i (f : R O U),
    C.w (Function.update v i (times O f * v i)) = (C.term q).act (times O f) (C.w v)
  formula : ∀ {U : Opens T} {q : ℕ} (v : Fin (q+1) → P O U),
    (∀ i, VectorField (v i)) → C.d q U (C.w v) =
      (∑ i, (-1 : ℤ)^i.val • (C.term q).act (v i) (C.w (v ∘ i.succAbove))) +
        bracketPart C v
  linear : ∀ q U (A : P O U), valid O A → ∀ s,
    C.d q U ((C.term (q+1)).act A s) = (C.term q).act A (C.d q U s)
  restrict_d : ∀ q U V (h : V ≤ U) s,
    rst O (C.term q) h (C.d q U s) = C.d q V (rst O (C.term (q+1)) h s)
  evaluate : ∀ U (A : P O U), valid O A →
    C.aug U ((C.term 0).act A (C.w Fin.elim0)) = ev O A (O.one U)
  aug_linear : ∀ U (A : P O U), valid O A → ∀ s,
    C.aug U ((C.term 0).act A s) = ev O A (C.aug U s)
  restrict_aug : ∀ U V (h : V ≤ U) s,
    restrict O.F h (C.aug U s) = C.aug V (rst O (C.term 0) h s)
  onto : ∀ U, Function.Surjective (C.aug U)
  square : ∀ q U s, C.d q U (C.d (q+1) U s) = 0
  aug_d : ∀ U s, C.aug U (C.d 0 U s) = 0

abbrev Index (n q : ℕ) := Fin q ↪o Fin n

open Classical in
def expand {U : Opens T} {n q : ℕ} (b : Fin n → P O U)
    (a : Index n q → P O U) : S O (C.term q) U :=
  ∑ i, (C.term q).act (a i) (C.w (fun j => b (i j)))

def BasisOn {U : Opens T} {n : ℕ} (b : Fin n → P O U) : Prop :=
  (∀ i, VectorField (b i)) ∧ (∀ i j, Commute (b i) (b j)) ∧
  (∀ A : P O U, VectorField A → ∃! f : Fin n → R O U, A = ∑ i, times O (f i) * b i) ∧
  ∀ q (s : S O (C.term q) U), ∃! a : Index n q → P O U,
    (∀ i, valid O (a i)) ∧ s = expand C b a

def step {U : Opens T} {n : ℕ} (b : Fin n → P O U)
    (q : ℕ) (m : ℤ) (s : S O (C.term q) U) : Prop :=
  ∃ a : Index n q → P O U, (∀ i, ord O (m-q) (a i)) ∧ s = expand C b a

/-- Exactness on homogeneous representatives, with right multiplication by
the commuting frame giving the Koszul differential by Laws.formula. -/
def Graded {U : Opens T} {n : ℕ} (b : Fin n → P O U) : Prop :=
  (∀ q m s, step C b (q+1) m s → step C b q m (C.d q U s)) ∧
  (∀ q m s, step C b (q+1) m s → step C b q (m-1) (C.d q U s) →
    ∃ t, step C b (q+2) m t ∧ step C b (q+1) (m-1) (s - C.d (q+1) U t)) ∧
  ∀ m s, step C b 0 m s → (m = 0 → C.aug U s = 0) →
    ∃ t, step C b 1 m t ∧ step C b 0 (m-1) (s - C.d 0 U t)

def Resolves (n : ℕ) : Prop :=
  Laws C ∧ (∀ x : T, ∃ U : Opens T, x ∈ U ∧ ∃ b : Fin n → P O U,
    ∀ V (h : V ≤ U), BasisOn C (fun i => cut h (b i)) ∧
      Graded C (fun i => cut h (b i))) ∧
  (∀ q U s, C.d q U s = 0 → ∀ x ∈ U, ∃ V, ∃ h : V ≤ U, x ∈ V ∧
    ∃ t, C.d (q+1) V t = rst O (C.term (q+1)) h s) ∧
  ∀ U s, C.aug U s = 0 → ∀ x ∈ U, ∃ V, ∃ h : V ≤ U, x ∈ V ∧
    ∃ t, C.d 0 V t = rst O (C.term 0) h s

end Hol

def AlgResolution : Prop :=
  ∀ (X : Space) (n : ℕ), SmoothVariety X → SmoothOfRelativeDimension n X.hom →
    ∃ C : Alg.Data X, Alg.Resolves C n

def AnResolution : Prop :=
  ∀ (X : Space) [Fact (good X)] (n : ℕ), SmoothVariety X →
    SmoothOfRelativeDimension n X.hom → ∀ (B : AnalyticFunctor) (O : Functions (An X)),
    Holomorphic X B O → ∃ C : Hol.Data O, Hol.Resolves C n

/-- The holomorphic sheaf and augmented resolution exist on the complex
points of every smooth complex n-fold. -/
def AnRealization : Prop :=
  ∀ (X : Space) (n : ℕ) (hs : SmoothVariety X), SmoothOfRelativeDimension n X.hom →
    letI : Fact (good X) := ⟨hs.2.2.1,hs.2.2.2,hs.2.1⟩
    ∃ (B : AnalyticFunctor) (O : Functions (An X)), Holomorphic X B O ∧
      ∃ C : Hol.Data O, Hol.Resolves C n

/-- Ordinary Hom complex in nonnegative degrees with precomposition differential. -/
def SpencerHom (C : Hol.Data O) (M : DModule O) (K : CochainComplex (Sh T) ℤ) : Prop :=
  (∀ i : ℤ, i < 0 → Limits.IsZero (K.X i)) ∧
  ∃ e : ∀ (q : ℕ) U, Sec (K.X q) U →ₗ[ℂ] Family (C.term q) M U,
    (∀ q U, Function.Injective (e q U)) ∧
    (∀ q U f, f ∈ Set.range (e q U) ↔ LocalHom (C.term q) M f) ∧
    (∀ q U V (h : V ≤ U) s (W : Set.Iic V),
      e q V (restrict (K.X q) h s) W = e q U s ⟨W.val,W.property.trans h⟩) ∧
    ∀ q U s (W : Set.Iic U) t,
      e (q+1) U ((K.d q (↑(q+1 : ℕ))).hom.app (op U) s) W t =
        e q U s W (C.d q W.val t)

def ComputeDR : Prop :=
  ∀ (X : Space) [Fact (good X)] (n : ℕ), SmoothVariety X →
    SmoothOfRelativeDimension n X.hom → ∀ (B : AnalyticFunctor) (O : Functions (An X)),
    Holomorphic X B O → ∀ C : Hol.Data O, Hol.Resolves C n → ∀ M : DModule O,
      (∃ K, SpencerHom C M K) ∧
      ∀ K, SpencerHom C M K → ∀ P : D (An X),
        DR n M P ↔ Nonempty ((DerivedCategory.Q.obj K)⟦(n : ℤ)⟧ ≅ P)

end GeoVolumeTwo.Spencer
