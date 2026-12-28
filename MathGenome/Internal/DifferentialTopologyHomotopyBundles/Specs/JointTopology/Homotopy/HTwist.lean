import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HFreeAlgebra

noncomputable section
open scoped TensorProduct
namespace JointTopology.Twist
open Homotopy
universe u v w u' v' w'

section Comparison
variable {X : Type u} {Y : Type v} [AddCommGroup X] [Module ℚ X]
  [AddCommGroup Y] [Module ℚ Y]

/-- Injectivity and surjectivity on cohomology of U/L → W/M in cycle representatives.
We use total direct sums, as for CDGA.Hom.IsQuasiIso. -/
def IsoH (d : X →ₗ[ℚ] X) (e : Y →ₗ[ℚ] Y) (f : X →ₗ[ℚ] Y)
    (U L : Submodule ℚ X) (W M : Submodule ℚ Y) : Prop :=
  (∀ x ∈ U, d x ∈ L → ∀ y ∈ W, f x - e y ∈ M → ∃ a ∈ U, x - d a ∈ L) ∧
  (∀ y ∈ W, e y ∈ M → ∃ x ∈ U, d x ∈ L ∧ ∃ b ∈ W, y - f x - e b ∈ M)

def Filtered (d : X →ₗ[ℚ] X) (U : Submodule ℚ X) (F : ℕ → Submodule ℚ X) : Prop :=
  F 0 = ⊥ ∧ Monotone F ∧ (∀ n x, x ∈ F n → d x ∈ F n) ∧
  ∀ x, x ∈ U ↔ ∃ n, x ∈ F n

def Layers (d : X →ₗ[ℚ] X) (e : Y →ₗ[ℚ] Y) (f : X →ₗ[ℚ] Y)
    (F : ℕ → Submodule ℚ X) (G : ℕ → Submodule ℚ Y) : Prop :=
  (∀ x, f (d x) = e (f x)) ∧ (∀ n x, x ∈ F n → f x ∈ G n) ∧
  ∀ n, IsoH d e f (F (n+1)) (F n) (G (n+1)) (G n)
end Comparison

structure Ext (V : ℕ → Type u) [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)] where
  A : CDGA.{v}
  T : CDGA.{w}
  l : CDGA.Hom A T
  r : Lambda V →ₐ[ℚ] T
  rg : ∀ i x, r (generator V i x) ∈ T.grade i
  equiv : (A ⊗[ℚ] Lambda V) ≃ₗ[ℚ] T
  pure : ∀ a b, equiv (a ⊗ₜ[ℚ] b) = l.toAlgHom a * r b

namespace Ext
variable {V : ℕ → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)]
  (E : Ext.{u,v,w} V) (B : Ext.{u,v',w'} V)

def term (a : E.A) (b : Lambda V) := E.l.toAlgHom a * E.r b
def gen (i) : V i →ₗ[ℚ] E.T := E.r.toLinearMap.comp (generator V i)

def stage (K : Submodule ℚ E.A) (n : ℕ) : Submodule ℚ E.T :=
  Submodule.span ℚ {z | ∃ i < n, ∃ a ∈ K, ∃ b ∈ lambdaGrade V i, z = E.term a b}

abbrev F := E.stage ⊤

/-- On spanning pure tensors of generator degree i. -/
def Lowers (K : Submodule ℚ E.A) : Prop :=
  ∀ i a, a ∈ K → ∀ b ∈ lambdaGrade V i,
    E.T.d (E.term a b) - E.term (E.A.d a) b ∈ E.stage K i

structure TwistData where
  omega : ∀ i, V i →ₗ[ℚ] E.A
  grade : ∀ i x, omega i x ∈ E.A.grade (i+1)
  closed : ∀ i x, E.A.d (omega i x) = 0
  rule : ∀ i x, E.T.d (E.gen i x) = E.l.toAlgHom (omega i x)

def Preserves (p : E.TwistData) (q : B.TwistData) (f : CDGA.Hom E.A B.A) : Prop :=
  ∀ i x, f.toAlgHom (p.omega i x) = q.omega i x

def Over (f : CDGA.Hom E.A B.A) (g : CDGA.Hom E.T B.T) : Prop :=
  ∀ a b, g.toAlgHom (E.term a b) = B.term (f.toAlgHom a) b

def Shift (f : CDGA.Hom E.A B.A) (β : ∀ i, V i →ₗ[ℚ] B.A)
    (g : CDGA.Hom E.T B.T) : Prop :=
  (∀ a, g.toAlgHom (E.l.toAlgHom a) = B.l.toAlgHom (f.toAlgHom a)) ∧
  (∀ i x, g.toAlgHom (E.gen i x) = B.gen i x + B.l.toAlgHom (β i x)) ∧
  ∀ n x, x ∈ E.F n → g.toAlgHom x ∈ B.F n

def piece (K : Submodule ℚ E.A) (i : ℕ) : Submodule ℚ E.T :=
  Submodule.span ℚ {z | ∃ a ∈ K, ∃ b ∈ lambdaGrade V i, z = E.term a b}

def Split (K : Submodule ℚ E.A) : Prop :=
  ∀ i, E.stage K (i+1) = E.stage K i ⊔ E.piece K i ∧
    Disjoint (E.stage K i) (E.piece K i)
end Ext
end JointTopology.Twist

namespace Specs.JointTopology
universe v₂ w₂ v₃ w₃
open _root_.JointTopology _root_.JointTopology.Homotopy _root_.JointTopology.Twist
universe u v w u' v' w'

def exhaustiveComparison : Prop :=
  ∀ {X : Type u} {Y : Type v} [AddCommGroup X] [Module ℚ X]
    [AddCommGroup Y] [Module ℚ Y] (d : X →ₗ[ℚ] X) (e : Y →ₗ[ℚ] Y) (f : X →ₗ[ℚ] Y)
    (U : Submodule ℚ X) (W : Submodule ℚ Y) (F : ℕ → Submodule ℚ X) (G : ℕ → Submodule ℚ Y),
    (∀ x, d (d x) = 0) → (∀ y, e (e y) = 0) →
    Filtered d U F → Filtered e W G → Layers d e f F G → IsoH d e f U ⊥ W ⊥

def generatorStages : Prop :=
  ∀ {V : ℕ → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)]
    (E : Ext.{u,v,w} V), E.Lowers ⊤ → Filtered E.T.d ⊤ E.F ∧ E.Split ⊤

def generatorFiltrationComparison : Prop :=
  ∀ {V : ℕ → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)]
    {W : ℕ → Type u'} [∀ i, AddCommGroup (W i)] [∀ i, Module ℚ (W i)]
    (E : Ext.{u,v,w} V) (B : Ext.{u',v',w'} W) (f : E.T →ₗ[ℚ] B.T),
    E.Lowers ⊤ → B.Lowers ⊤ → (∀ i x, x ∈ E.T.grade i → f x ∈ B.T.grade i) →
    Layers E.T.d B.T.d f E.F B.F → IsoH E.T.d B.T.d f ⊤ ⊥ ⊤ ⊥

def twistBaseChange : Prop :=
  ∀ {V : ℕ → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)]
    [Subsingleton (V 0)] (E : Ext.{u,v,w} V) (B : Ext.{u,v',w'} V)
    (p : E.TwistData) (q : B.TwistData) (f : CDGA.Hom E.A B.A),
    E.Preserves B p q f →
    E.Lowers ⊤ ∧ ∃ g : CDGA.Hom E.T B.T, E.Over B f g ∧
      (f.IsQuasiIso → Layers E.T.d B.T.d g.toAlgHom.toLinearMap E.F B.F ∧ g.IsQuasiIso) ∧
      (Function.Surjective f.toAlgHom → Function.Surjective g.toAlgHom ∧
        let K := LinearMap.ker f.toAlgHom.toLinearMap
        let L := LinearMap.ker g.toAlgHom.toLinearMap
        Filtered E.T.d L (E.stage K) ∧ E.Split K ∧ E.Lowers K ∧
          ∀ n, E.stage K n = E.F n ⊓ L)

def twistSquare : Prop :=
  ∀ {V : ℕ → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)]
    [Subsingleton (V 0)] (E : Ext.{u,v,w} V) (B : Ext.{u,v',w'} V) (C : Ext.{u,v₂,w₂} V) (D : Ext.{u,v₃,w₃} V)
    (p : E.TwistData) (q : B.TwistData) (r : C.TwistData) (s : D.TwistData)
    (a : CDGA.Hom E.A B.A) (b : CDGA.Hom C.A D.A)
    (f : CDGA.Hom E.A C.A) (h : CDGA.Hom B.A D.A),
    E.Preserves B p q a → C.Preserves D r s b → E.Preserves C p r f → B.Preserves D q s h →
    Function.Surjective a.toAlgHom → Function.Surjective b.toAlgHom →
    f.IsQuasiIso → h.IsQuasiIso → (∀ x, b.toAlgHom (f.toAlgHom x) = h.toAlgHom (a.toAlgHom x)) →
    ∀ (A : CDGA.Hom E.T B.T) (B' : CDGA.Hom C.T D.T) (F : CDGA.Hom E.T C.T),
    E.Over B a A → C.Over D b B' → E.Over C f F →
    IsoH E.T.d C.T.d F.toAlgHom.toLinearMap (LinearMap.ker A.toAlgHom.toLinearMap) ⊥
      (LinearMap.ker B'.toAlgHom.toLinearMap) ⊥

def twistSubstitution : Prop :=
  ∀ {V : ℕ → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)]
    (E : Ext.{u,v,w} V) (B : Ext.{u,v',w'} V)
    (p : E.TwistData) (q : B.TwistData) (f : CDGA.Hom E.A B.A)
    (β : ∀ i, V i →ₗ[ℚ] B.A), (∀ i x, β i x ∈ B.A.grade i) →
    (∀ i x, B.A.d (β i x) = f.toAlgHom (p.omega i x) - q.omega i x) →
    ∃! g : CDGA.Hom E.T B.T, E.Shift B f β g ∧
      (Function.Bijective f.toAlgHom → Function.Bijective g.toAlgHom ∧
        ∀ n x, g.toAlgHom x ∈ B.F n → x ∈ E.F n)

def twistNaturality : Prop :=
  ∀ {V : ℕ → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)]
    (E : Ext.{u,v,w} V) (B : Ext.{u,v',w'} V) (C : Ext.{u,v₂,w₂} V) (D : Ext.{u,v₃,w₃} V)
    (a : CDGA.Hom E.A B.A) (b : CDGA.Hom C.A D.A)
    (f : CDGA.Hom E.A C.A) (h : CDGA.Hom B.A D.A)
    (β : ∀ i, V i →ₗ[ℚ] C.A) (γ : ∀ i, V i →ₗ[ℚ] D.A)
    (A : CDGA.Hom E.T B.T) (B' : CDGA.Hom C.T D.T)
    (F : CDGA.Hom E.T C.T) (H : CDGA.Hom B.T D.T),
    E.Over B a A → C.Over D b B' → E.Shift C f β F → B.Shift D h γ H →
    (∀ x, b.toAlgHom (f.toAlgHom x) = h.toAlgHom (a.toAlgHom x)) →
    (∀ i x, b.toAlgHom (β i x) = γ i x) →
    ∀ x, B'.toAlgHom (F.toAlgHom x) = H.toAlgHom (A.toAlgHom x)
end Specs.JointTopology

namespace JointTopology.Twist
variable {X : Type*} [AddCommGroup X] [Module ℚ X]
  {d : X →ₗ[ℚ] X} {U : Submodule ℚ X} {F : ℕ → Submodule ℚ X}

/-- Differential on the union, in particular on a relative kernel. -/
def Filtered.diff (h : Filtered d U F) : U →ₗ[ℚ] U :=
  d.restrict (by
    intro x hx
    obtain ⟨n,hn⟩ := (h.2.2.2 x).mp hx
    exact (h.2.2.2 _).mpr ⟨n,h.2.2.1 n x hn⟩)

def inside (U : Submodule ℚ X) (F : ℕ → Submodule ℚ X) (n : ℕ) :=
  (F n).comap U.subtype
end JointTopology.Twist

namespace Specs.JointTopology
open _root_.JointTopology.Twist
universe u v

/-- Apply to the kernel filtrations of twistBaseChange or to other subcomplexes.
The map is defined solely on the filtered subspaces. -/
def relativeComparison : Prop :=
  ∀ {X : Type u} {Y : Type v} [AddCommGroup X] [Module ℚ X]
    [AddCommGroup Y] [Module ℚ Y] (d : X →ₗ[ℚ] X) (e : Y →ₗ[ℚ] Y)
    (U : Submodule ℚ X) (W : Submodule ℚ Y) (F : ℕ → Submodule ℚ X) (G : ℕ → Submodule ℚ Y)
    (h : Filtered d U F) (k : Filtered e W G) (f : U →ₗ[ℚ] W),
    (∀ x, d (d x) = 0) → (∀ y, e (e y) = 0) →
    Layers h.diff k.diff f (inside U F) (inside W G) → IsoH h.diff k.diff f ⊤ ⊥ ⊤ ⊥
end Specs.JointTopology
