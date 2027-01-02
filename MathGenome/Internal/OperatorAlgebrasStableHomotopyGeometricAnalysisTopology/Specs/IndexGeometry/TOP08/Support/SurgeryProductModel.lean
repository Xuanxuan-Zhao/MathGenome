import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result4_6

noncomputable section
open IndexGeometry.TOP05.BordismSpec
open scoped Classical
namespace IndexGeometry.TOP08.Surgery.Model
open Normal NormalSpec NormalMapSpec PDSpec
set_option maxHeartbeats 1800000
variable {X : TopCat.{0}} {n p r : ℕ} {Y : Set X} {z : H Y n}
  (R : PairMap Y n z) (A : Datum R.rep.M p r) (E : Extension R A)
  {G : Germs A} (P : Presentation A G)

def Aligned {d j : ℕ} {B : Type} [AddCommGroup B] [Module ℝ B]
    (T : Submodule ℝ (Ambient d))
    (F : (T × B × Coord j) ≃ₗ[ℝ] Ambient d) : Prop :=
  (∀ t : T, F (t,0) = t.val) ∧ ∀ v a, ∀ t ∈ T, dot t (F (0,v,a)) = 0

abbrev extra (d : ℕ) := (d+1)+(d+1)

/-- The trace before the exchange of complements. The two comparisons
with the piecewise frames also specify the tangent identifications. -/
structure ProductModel where
  k : ℕ
  m : ℕ
  stage : E.pad + k = m
  even : Even m
  W : Set (Ambient (R.rep.b.ambient+m))
  compact : IsCompact W
  slab : ∀ w : W, w.val.1 ∈ Set.Icc (0 : ℝ) 1
  side : Set W
  closedSide : IsClosed side
  tangent : W → Submodule ℝ (Ambient (R.rep.b.ambient+m))
  smooth : ∀ w : W, Patch W w.val (n+1)
    ((if w.val.1 = 0 ∨ w.val.1 = 1 then 1 else 0) +
      (if w ∈ side then 1 else 0)) (tangent w)
  e : Surgery.Trace A ≃ₜ W
  g : C(W,X)
  glued : Glued R A E (g.comp ⟨e,e.continuous⟩)
  sideEq : e ⁻¹' side = cylinder A '' {u | u.1 ∈ bd R.rep.M}
  bottom : ∀ x, (e (incoming A x)).val = (0,Fin.append (R.rep.b.emb x) (0 : Coord m))
  bottomFull : ∀ w : W, w.val.1 = 0 → ∃ x, e (incoming A x) = w
  old : ∀ x ∈ bd R.rep.M, ∀ t : unitInterval,
    (e (cylinder A (x,t))).val = (t.val,Fin.append (R.rep.b.emb x) (0 : Coord m))
  u : P.N → Coord (R.rep.b.ambient+m)
  embedded : Embedded P.N u
  top : ∀ x, (e (outgoingMap A x)).val = (1,u (P.level x))
  topFull : ∀ w : W, w.val.1 = 1 → ∃ x, e (outgoingMap A x) = w
  topSide : ∀ x, e (outgoingMap A x) ∈ side ↔ P.level x ∈ bd P.N
  topPlane : ∀ x, tangent (e (outgoingMap A x)) =
    Submodule.prod ⊤ (LinearMap.range (derivative P.N u (P.level x)))
  width : ℝ
  small : 0 < width ∧ width < 1/2
  product : ∀ w : W, ∀ t ∈ Set.Icc (0:ℝ) 1,
    (w.val.1 ≤ width ∧ t ≤ width) ∨ (1-width ≤ w.val.1 ∧ 1-width ≤ t) →
    ∃ q : W, q.val = (t,w.val.2) ∧ tangent w = tangent q ∧ (w ∈ side ↔ q ∈ side)
  F : ∀ w, (tangent w × R.ξ.bundle.Fiber (g w) × Coord (R.rep.b.extra+m))
    ≃ₗ[ℝ] Ambient (R.rep.b.ambient+m)
  inverseTangent : Continuous fun b : W × Ambient (R.rep.b.ambient+m) =>
    (((F b.1).symm b.2).1).val
  forwardTangent : Continuous fun b : {q : W × Ambient (R.rep.b.ambient+m) //
      q.2 ∈ tangent q.1} => F b.val.1 (⟨b.val.2,b.property⟩,0)
  columns : Continuous fun y :
      ((stabilized R.ξ ((R.rep.b.extra+m)+extra (R.rep.b.ambient+m))).pullback g).Total =>
    let l := extra (R.rep.b.ambient+m)
    let j := R.rep.b.extra+m
    let B := (stabilized R.ξ (j+l)).pullback g
    let w := B.proj y
    let v := (NormalMapSpec.block R.ξ (j+l) (g w)).symm (B.vector y)
    (F w (0,v.1,v.2 ∘ Fin.castAdd l),v.2 ∘ Fin.natAdd j)
  bottomAligned : ∀ w : W, w.val.1 = 0 → Aligned (tangent w) (F w)
  cylinderFrame : ∀ (x : R.rep.M) (s : unitInterval),
    let w := e (cylinder A (x,s))
    ∃ L : (ℝ × GEO12.Tangent R.rep.M x) ≃ₗ[ℝ] tangent w,
    ∀ t v (b : R.ξ.bundle.Fiber (R.rep.f x)) (a : Coord R.rep.b.extra) (c : Coord m),
      ∃ b' : R.ξ.bundle.Fiber (g w), HEq b' b ∧
        F w (L (t,v),b',Fin.append a c) = (t,Fin.append
          (derivative R.rep.M R.rep.b.emb x v +
            ((R.rep.b.iso x).symm (NormalMapSpec.block R.ξ _ _ (b,a))).val) c)
  handleFrame : ∀ h : Handle p r,
    let w := e (Surgery.block A h)
    ∃ L : Directions p r ≃ₗ[ℝ] tangent w,
    ∀ v (b : R.ξ.bundle.Fiber (E.g h)) (a : Coord R.rep.b.extra) (c : Coord E.pad)
      (d : Coord k), ∃ b' : R.ξ.bundle.Fiber (g w), HEq b' b ∧
        let y := E.frame h (v,NormalMapSpec.block R.ξ _ _ (b,a),c)
        F w (L v,b',Fin.append a (resize stage (Fin.append c d))) =
          (y.1.1,Fin.append y.1.2 (resize stage (Fin.append y.2 d)))
  stationary : ∃ U : Set W, IsOpen U ∧ side ⊆ U ∧
    ∀ w ∈ U, Aligned (tangent w) (F w) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ q ∈ U,
        q.val = (t,w.val.2) ∧ (w ∈ side ↔ q ∈ side) ∧ g q = g w ∧
        ∀ (v : R.ξ.bundle.Fiber (g w)) (a : Coord (R.rep.b.extra+m)),
          ∃ b : R.ξ.bundle.Fiber (g q), HEq b v ∧
            F q (0,b,a) = F w (0,v,a) ∧ (F w (0,v,a)).1 = 0

abbrev ProductModelType := type_of% @ProductModel
def ProductModelValue : ProductModelType := @ProductModel

def existence : Prop :=
  ∀ {X : TopCat.{0}} {n p r : ℕ} {Y : Set X} {z : H Y n}
    (R : PairMap Y n z) (A : Datum R.rep.M p r), p+1 ≤ n-1 →
    ∀ E : Extension R A, ∃ (G : Germs A) (P : Presentation A G),
      Nonempty (Rounding.Ends G P) ∧ Nonempty (ProductModel R A E P)

end IndexGeometry.TOP08.Surgery.Model
