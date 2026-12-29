import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BolkerPrincipalDensity

noncomputable section
open TopologicalSpace Filter Topology MeasureTheory
open scoped ContDiff Real
namespace JointExpansions.AN19.Bolker.PrincipalDensity.CrossGeometry
open Conversion AN15
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
variable {l n r : ℕ} {X : Opens (E n)} {Y : Opens (E l)}

def factor (F : Family Y X r) (A : SplitBase l n) (i : Fin r)
    (q : Space l n (F.N i)) :=
  Conversion.transition (fun u : Space A.i A.k (F.N i) => (F.P i).φ (A.B u.1,u.2))
    (A.B.symm q.1,q.2)

abbrev Coord (l n N M : ℕ) := E (l-n) × E (2*n+N+M)

def Laws (F : Family Y X r) (C : Set (Rel l n)) (z : E n × E n)
    (P : Piece l n) (t : E (l-n)) (i j : Fin r)
    (q : Space l n (F.N i)) (q' : Space l n (F.N j))
    (g : OpenPartialHomeomorph (Coord l n (F.N i) (F.N j)) (Cross l n (F.N i) (F.N j)))
    (J : ℝ) (H : Matrix (Fin (2*n+F.N i+F.N j)) (Fin (2*n+F.N i+F.N j)) ℝ) : Prop :=
  let ψ := crossPhase (F.P i) (F.P j) z
  let c := fun v : E (l-n) => lift (F.P i) (firstArg z.1 (g (v,0)))
  0 ∈ g.source ∧ g 0 = ((q.1.1,q.2),(z.1,q'.2)) ∧
  ContDiffOn ℝ ∞ g g.source ∧ ContDiffOn ℝ ∞ g.symm g.target ∧
  (∀ p ∈ g.source, (fderiv ℝ ψ (g p) = 0 ↔ p.2 = 0)) ∧
  (∀ v, (v,0) ∈ g.source → ψ (g (v,0)) = 0 ∧ c v ∈ C ∧
    c v = lift (F.P j) (secondArg (g (v,0))) ∧ (c v).2 = object z) ∧
  P.inv (c 0) = t ∧ HasStrictFDerivAt (P.inv ∘ c) (ContinuousLinearMap.id ℝ _) 0 ∧
  (∀ᶠ v in 𝓝 0, P.inv (c v) ∈ P.U ∧ P.point z (P.inv (c v)) = c v) ∧
  0 < J ∧ Measure.map (fderiv ℝ g 0) volume = ENNReal.ofReal J⁻¹ • volume ∧
  (∀ x y, dot x (H.toEuclideanLin y) = hess (fun u => ψ (g (0,u))) 0 x y) ∧
  H.det ≠ 0 ∧ ∀ a b : ℂ,
    ↑J * Complex.exp (Complex.I * π * ↑(hessianSignature H) / 4) * star a * b /
      ↑(Real.sqrt |H.det|) =
    ↑(P.D t) * star (factor F P.A i q a) * factor F P.A j q' b

def Expected.chart : Prop :=
  ∀ {l n r : ℕ} {X : Opens (E n)} {Y : Opens (E l)}
    {F : Family Y X r} {C : Set (Rel l n)} {m : ℝ}, Hyp F C m → n ≤ l →
    ∀ {z : E n × E n}, z.1 ∈ X → z.2 ≠ 0 →
    ∀ {P : Piece l n}, Piece.Valid F P z C → ∀ {t}, t ∈ P.U →
    ∀ {i j : Fin r} {q q'}, q ∈ branches F (P.point z t) i →
    q' ∈ branches F (P.point z t) j → ∃ g J H, Laws F C z P t i j q q' g J H
end JointExpansions.AN19.Bolker.PrincipalDensity.CrossGeometry
