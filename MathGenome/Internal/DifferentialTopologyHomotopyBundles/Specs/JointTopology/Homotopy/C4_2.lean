import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HFiberWeak
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HPathFib
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HPrism
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

noncomputable section
universe u
namespace JointTopology.Homotopy.C4_2.Spec
open HCG HCG.Spec HReplacements.Spec HPrism.Spec
open scoped unitInterval

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] (p : C(E,B))

def pack (e : E) {b : B} (w : Path (p e) b) : hofib p b :=
  forgetK.symm ⟨forgetK.symm ⟨(e, forgetK.symm w.toContinuousMap), w.source⟩, w.target⟩

def track {b : B} (x : hofib p b) : Path (p (pathSource p (forgetK x).val)) b :=
  ⟨forgetK (forgetK (forgetK x).val).val.2, (forgetK (forgetK x).val).property,
    (forgetK x).property⟩

def move {b c : B} (g : Path b c) (x : hofib p b) : hofib p c :=
  pack p (pathSource p (forgetK x).val) ((track p x).trans g)

def transportType : Prop :=
  ∀ {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] (p : C(E,B)),
    ∃ T : ∀ {b c : B}, Path b c → C(hofib p b,hofib p c),
      (∀ {b c} (g : Path b c) x, T g x = move p g x) ∧
      (∀ {b c} (g h : Path b c), g.Homotopic h → (T g).Homotopic (T h)) ∧
      (∀ b, (T (Path.refl b)).Homotopic (ContinuousMap.id _)) ∧
      (∀ {b c d} (g : Path b c) (h : Path c d),
        ((T h).comp (T g)).Homotopic (T (g.trans h))) ∧
      ∀ {b c} (g : Path b c),
        ((T g.symm).comp (T g)).Homotopic (ContinuousMap.id _) ∧
        ((T g).comp (T g.symm)).Homotopic (ContinuousMap.id _)

variable {n : ℕ} (a : C(Cube n,B))
abbrev Pull := K {q : mappingPath p × Cube n // pathProj p q.1 = a q.2}
abbrev Triv (o : Cube n) := kProd (hofib p (a o)) (Cube n)
def base (x : Pull p a) := (forgetK x).val.2
def point (x : Pull p a) : hofib p (a (base p a x)) :=
  forgetK.symm ⟨(forgetK x).val.1, (forgetK x).property⟩

def diskType : Prop :=
  ∀ {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] (p : C(E,B))
    (n : ℕ) (a : C(Cube n,B)) (o : Cube n),
    ∃ (g : ∀ z, Path (a z) (a o)) (F : C(Pull p a,Triv p a o)) (G : C(Triv p a o,Pull p a)),
      (∀ z t, g z t = a (fun i => ⟨(unitInterval.symm t : ℝ) * z i + (t : ℝ) * o i,
        show (unitInterval.symm t : ℝ) • (z i : ℝ) + (t : ℝ) • (o i : ℝ) ∈ I from
          convex_Icc _ _ (z i).2 (o i).2 (by unit_interval) (by unit_interval) (by simp)⟩)) ∧
      (∀ x, forgetK (F x) = (move p (g (base p a x)) (point p a x), base p a x)) ∧
      (∀ y, (forgetK (G y)).val =
        ((forgetK (move p (g (forgetK y).2).symm (forgetK y).1)).val,(forgetK y).2)) ∧
      ContinuousMap.HomotopicWith (G.comp F) (ContinuousMap.id _)
        (fun f => ∀ x, base p a (f x) = base p a x) ∧
      ContinuousMap.HomotopicWith (F.comp G) (ContinuousMap.id _)
        (fun f => ∀ y, (forgetK (f y)).2 = (forgetK y).2)

def replacementType : Prop :=
  HPathFib.Spec.endpointType.{u} ∧ HPathFib.Spec.shrinkType.{u} ∧ HFiberWeak.Spec.weakType.{u}

end JointTopology.Homotopy.C4_2.Spec
