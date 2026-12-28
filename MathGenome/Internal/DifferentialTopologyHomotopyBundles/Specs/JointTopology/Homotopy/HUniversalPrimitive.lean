import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_13
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C3_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C1_8

noncomputable section
universe u
open CategoryTheory HomologicalComplex P202.Cellular P202Specs.SingularChains
open scoped Simplicial TensorProduct unitInterval
namespace JointTopology.Homotopy.HUniversalPrimitive.Spec
open PL PL.Integration HCG HCG.Spec HReplacements.Spec HUniversal.Spec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {S : SimplexSystem} (P : PolynomialForms.{u} S) (J : Integral S)
  {X Y B Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace B] [TopologicalSpace Z] {r : ℕ}

abbrev Alg (X : Type u) [TopologicalSpace X] := space P (TopCat.of X)
abbrev Form (X : Type u) [TopologicalSpace X] (n : ℕ) := ↥((Alg P X).grade n)
abbrev pull (f : C(X,Y)) := spacePull P (TopCat.ofHom f)
abbrev res (f : C(X,Y)) (n : ℕ) :=
  Layers.fp P n (TopCat.toSSet.map (TopCat.ofHom f))
abbrev Cn (X : Type u) [TopologicalSpace X] := Chains ℤ (TopCat.of X)
abbrev push (f : C(X,Y)) (n : ℕ) := (chainMap ℤ ℤ (TopCat.ofHom f)).f n

def integrate {n : ℕ} (a : Form P X n) : Cn X n →ₗ[ℤ] ℚ :=
  Finsupp.linearCombination ℤ fun s =>
    J n (((P.obj (TopCat.toSSet.obj (TopCat.of X))).ev ⦋n⦌ s).toAlgHom a.val)

def representsCycle (x : X) (c : Cn X (r+1))
    (v : (red x).homology ((r+1 : ℕ) : ℤ)) : Prop :=
  ∃ hc : boundary ℤ ℤ (TopCat.of X) r c = 0,
    let K := complex ℤ ℤ (TopCat.of X)
    let L := K.sc' (r+2) (r+1) r
    let e := K.extendHomologyIso (degreeEmbedding 0) (j := r+1)
      (j' := ((r+1 : ℕ) : ℤ)) (by simp [degreeEmbedding]) ≪≫
      ShortComplex.homologyMapIso (K.isoSc' (r+2) (r+1) r (by simp) (by simp))
    project r x (e.inv (L.moduleCatHomologyIso.inv
      (L.moduleCatLeftHomologyData.π ⟨c,hc⟩))) = v

variable {W : Type u} [AddCommGroup W] [Module ℚ W]
  {ι : Type} [Fintype ι] (b : Module.Basis ι ℚ (W →ₗ[ℚ] ℚ))
  (h : Hure.{u})

/-- Degree r+1 includes degree one, with the path-chain normalization of h. -/
def dual [CWStructure X] [PathConnectedSpace X] (M : HUniversal.Spec.Model W r X)
    (a : ι → Form P X (r+1)) : Prop :=
  ∀ i, (Alg P X).d (a i).val = 0 ∧
    ∀ t c, representsCycle M.point c (h r X M.point t) →
      integrate P J (a i) c = b i (M.label t).toAdd

/-- Paths end at the distinguished point, as in hofib. -/
abbrev Paths (y : Y) := K (Subtype (fun p : pathSpace Y => forgetK p 1 = y))
def start (y : Y) (z : Paths y) := forgetK (forgetK z).val 0
def base (k : C(B,Y)) (y : Y) (z : hofib k y) := pathSource k (forgetK z).val
def forgetBase (k : C(B,Y)) (y : Y) (z : hofib k y) : Paths y :=
  forgetK.symm ⟨(forgetK (forgetK z).val).val.2, (forgetK z).property⟩

abbrev Fiber (p : C(X,B)) (x : B) := kSubspace {z | p z = x}

/-- The oriented cap is recorded on singular chains. Subtract the constant
projection of the cap to get an absolute cycle before passing to reduced
homology. Its boundary before projection is the positive sphere cycle. -/
def labelledFiber [CWStructure Y] [PathConnectedSpace Y]
    (M : HUniversal.Spec.Model W (r+1) Y) (p : C(X,B)) (x : B)
    (q : C(X,Paths M.point)) (s : C(Paths M.point,Y))
    (a : ι → Form P X (r+1)) : Prop :=
  ∃ (Z : Type u) (_ : TopologicalSpace Z) (_ : CWStructure Z) (_ : PathConnectedSpace Z)
    (N : HUniversal.Spec.Model W r Z) (f : C(Z,Fiber p x)) (g : C(Z,X)),
    HPi.Spec.weakEquivalence f ∧ (∀ z, g z = (forgetK (f z)).val) ∧
    dual P J b h N (fun i => res P g _ (a i)) ∧
    ∀ t, ∃ (c : Cn Z (r+1)) (D : Cn (Paths M.point) (r+2)),
      representsCycle N.point c (h r Z N.point t) ∧
      boundary ℤ ℤ _ (r+1) D = push (q.comp g) (r+1) c ∧
      representsCycle M.point
        (push s (r+2) D - push (ContinuousMap.const _ (s (q (g N.point)))) (r+2) D)
        (h (r+1) Y M.point (M.label.symm (N.label t)))

abbrev V (ι : Type) (m j : ℕ) := ({_i : ι // j = m} →₀ ℚ)
def letterAt (m : ℕ) (i : ι) :=
  JointTopology.Homotopy.generator (V ι m) m (Finsupp.single ⟨i,rfl⟩ 1)

/-- Signed tensor presentation with the prescribed differential. -/
structure Extension (A : CDGA.{u}) (m : ℕ) (ω : ι → ↥(A.grade (m+1))) where
  T : CDGA.{u}
  l : CDGA.Hom A T
  j : Lambda (V ι m) →ₐ[ℚ] T
  graded : ∀ n v, v ∈ lambdaGrade (V ι m) n → j v ∈ T.grade n
  e : (A ⊗[ℚ] Lambda (V ι m)) ≃ₗ[ℚ] T
  pure : ∀ a v, e (a ⊗ₜ[ℚ] v) = l.toAlgHom a * j v
  twist : ∀ i, T.d (j (letterAt m i)) = l.toAlgHom (ω i).val

def corrected [CWStructure Y] [PathConnectedSpace Y]
    (M : HUniversal.Spec.Model W (r+1) Y) (s : C(Paths M.point,Y))
    (α : ι → Form P Y (r+2)) (η : ι → Form P (Paths M.point) (r+1)) : Prop :=
  ∀ (B : Type u) [TopologicalSpace B] [Generated B] (k : C(B,Y))
    (ω : ι → Form P B (r+2)) (β : ι → Form P B (r+1)),
    (∀ i, (ω i).val = (pull P k).toAlgHom (α i).val + (Alg P B).d (β i).val) →
    ∃ (p : C(hofib k M.point,B)) (q : C(hofib k M.point,Paths M.point))
      (D : Extension (Alg P B) (r+1) ω) (F : CDGA.Hom D.T (Alg P (hofib k M.point)))
      (a : ι → Form P (hofib k M.point) (r+1)),
      (∀ z, p z = base k M.point z) ∧ (∀ z, q z = forgetBase k M.point z) ∧
      (∀ z, F.toAlgHom (D.l.toAlgHom z) = (pull P p).toAlgHom z) ∧
      (∀ i, F.toAlgHom (D.j (letterAt (r+1) i)) = (a i).val ∧
        a i = res P q _ (η i) + res P p _ (β i)) ∧
      ∀ x, labelledFiber P J b h M p x q s a

def primitives : Prop :=
  ∀ {S : SimplexSystem} (P : PolynomialForms.{u} S) (J : Integral S), Laws S J →
  ∃ h : Hure.{u}, HUniversal.Spec.normalized h ∧
  ∀ (W : Type u) [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    (ι : Type) [Fintype ι] (b : Module.Basis ι ℚ (W →ₗ[ℚ] ℚ))
    (r : ℕ) (Y : Type u) [TopologicalSpace Y] [CWStructure Y]
    (M : HUniversal.Spec.Model W (r+1) Y),
    ∃ _ : PathConnectedSpace Y,
    (∃ α, dual P J b h M α) ∧
    ∀ α, dual P J b h M α →
      ∃ (s : C(Paths M.point,Y)) (η : ι → Form P (Paths M.point) (r+1)),
        (∀ z, s z = start M.point z) ∧
        (∀ i, (Alg P _).d (η i).val = (pull P s).toAlgHom (α i).val) ∧
        labelledFiber P J b h M s M.point (ContinuousMap.id _) s η ∧
        corrected P J b h M s α η

end JointTopology.Homotopy.HUniversalPrimitive.Spec
