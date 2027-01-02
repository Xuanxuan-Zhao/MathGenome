import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.FramedCollapse

noncomputable section
open scoped OnePoint
namespace IndexGeometry.TOP05.Result42Spec
open BordismSpec Result41Spec FramedCollapseSpec

abbrev Ωfr (n : ℕ) := Classes .framed n Unit

/-- Cut the source sphere along a coordinate equator mapped to the pole.
The two hemispherical restrictions are extended by the pole. -/
def Pinch {n : ℕ} (x y z : Stem n) : Prop :=
  ∃ (d k : ℕ) (h : d = n+k) (i : Fin d) (f g p : Rep d k),
    stable h f = x ∧ stable h g = y ∧ stable h p = z ∧
    ∀ v : V d, (0 ≤ v i → f.map ↑v = ∞) ∧ (v i ≤ 0 → g.map ↑v = ∞) ∧
      p.map ↑v = if v i < 0 then f.map ↑v else g.map ↑v

def join {k l : ℕ} : S k → S l → S (k+l) :=
  fun x y => x.elim ∞ fun u => y.elim ∞ fun v => ↑(Fin.append u v)

/-- Cofinal even normal ranks make the interchange of k with m even. -/
def Smash {n m : ℕ} (x : Stem n) (y : Stem m) (z : Stem (n+m)) : Prop :=
  ∃ (d k e l : ℕ) (h : d = n+k) (j : e = m+l) (f : Rep d k) (g : Rep e l)
    (p : Rep (d+e) (k+l)), Even k ∧ Even l ∧ stable h f = x ∧ stable j g = y ∧
    stable (show d+e = n+m+(k+l) by omega) p = z ∧
    ∀ u : V d, ∀ v : V e, p.map ↑(Fin.append u v) = join (f.map ↑u) (g.map ↑v)

def forget : C(Unit × Unit,Unit) := ⟨fun _ => (), continuous_const⟩

def correspondence : Prop :=
  ∃ c : ∀ n, Ωfr n ≃ Stem n,
    (∀ n (A : F n), Nonempty (Tube A) ∧ ∀ a : Tube A, ∃ f : Rep A.d A.r,
      (∀ p, f.map p = project a.e p) ∧ c n (cls A) = stable A.size f) ∧
    (∀ n d k (h : d = n+k) (f : Rep d k), Regular f →
      (∃ A : F n, Extracts f A) ∧ ∀ A : F n, Extracts f A →
        (c n).symm (stable h f) = cls A) ∧
    (∀ n (A B C : F n), Union A B C → Pinch (c n (cls A)) (c n (cls B)) (c n (cls C))) ∧
    (∀ n m (A : F n) (B : F m) (C : Cycle .framed (n+m) (Unit × Unit)),
      Product A B C → Smash (c n (cls A)) (c m (cls B))
        (c (n+m) (cls (relabel forget C)))) ∧
    (∀ n (x y z w : Stem n), Pinch x y z → Pinch x y w → z = w) ∧
    (∀ n m (x : Stem n) (y : Stem m) (z w : Stem (n+m)),
      Smash x y z → Smash x y w → z = w)

end IndexGeometry.TOP05.Result42Spec
