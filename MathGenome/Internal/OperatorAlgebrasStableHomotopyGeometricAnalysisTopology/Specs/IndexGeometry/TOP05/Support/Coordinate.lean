import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result7_1

noncomputable section
namespace IndexGeometry.TOP05.TensorSpec
open JointGeometry.Spectra.Specs JointTopology JointTopology.Bundles
open Cohomology OrientationSpec IncidenceSpec IndexGeometry.TOP05.Multiplicative
open FinitePowersSpec CoordinateSpec SpaceBridge P202.Cellular
open scoped Classical DirectSum
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {M : ProjectiveModel} {E : Theory.{0}} {r : ℕ}
abbrev P := LineSpaces.Infinite ℂ
def projection (Z : ProductSpace r) (i : Fin r) : C(Z.X,P) :=
  ⟨fun z => Z.chart z i,Z.proj i⟩

def Tensor (L : VBundle ℂ P) (Z : ProductSpace 2) (m : C(Z.X,P)) : Prop :=
  Nonempty (((L.pullback (projection Z 0)).tensor (L.pullback (projection Z 1))).Iso
    (L.pullback m))

def Dual (L : VBundle ℂ P) (Z : ProductSpace 1) (d : C(Z.X,P)) : Prop :=
  Nonempty ((L.pullback (projection Z 0)).dual.Iso (L.pullback d))

def basedClass (M : ProjectiveModel) (Z : ProductSpace r) (u : C(Z.X,P)) :
    BasedMap (whole Z).val (infiniteCW M).val :=
  ⟨⟨Sum.elim u (fun _ => (infiniteCW M).val.point),
    u.continuous.sumElim continuous_const⟩,rfl⟩

def times (R : RingData E M.zeroCW) (b : Test (pointCW M) (pointCW M) (pointCW M))
    (i j : ℤ) (a : piece M E i) (c : piece M E j) : piece M E (i+j) :=
  R.prod b (mul_add (2 : ℤ) i j) a c

variable {R : RingData E M.zeroCW} {A : Type} [CommRing A]
  {b : Test (pointCW M) (pointCW M) (pointCW M)}
abbrev Coefs (R : RingData E M.zeroCW) (A : Type) [CommRing A]
    (b : Test (pointCW M) (pointCW M) (pointCW M)) :=
  EvenCoefficients M E A R.one (times R b)

def encode (C : Coefs R A b) (c : Series M E r 2) : MvPowerSeries (Fin r) A :=
  fun d =>
    let k : ℤ := 1 - ∑ i, (d i : ℤ)
    C.assemble (DirectSum.of (piece M E) k
      (cast (congrArg (fun t => ↥(E.H t (pointCW M)))
        (show 2 - weight (fun i => d i) = 2*k by unfold weight; dsimp [k]; omega))
        (c (fun i => d i))))

/-- The coefficients of a class are read by restricting to every finite box. -/
structure Chart (R : RingData E M.zeroCW) (x : ComplexOrientation M E R.one)
    (Z : ProductSpace r) where
  Y : ∀ n : Exp r, Stage n
  T : ∀ n, Term M E (Y n)
  poly : ∀ n, Polynomial R x (T n)
  j : ∀ k, BasedMap (stageObj Y k).val (whole Z).val
  atStage : ∀ k (z : (Y (bound r k)).X.X), j k (.inl z) =
    Sum.inl (Z.chart.symm fun l => ComplexProjectiveSpec.stage k ((Y (bound r k)).chart z l))
  eval : Series M E r 2 ≃+ E.H 2 (whole Z)
  restrict : ∀ k c, E.pull 2 (X := stageObj Y k) (Y := whole Z) (j k) (eval c) =
    evaluate (T (bound r k)) 2 (cut c)

def expansion (C : Coefs R A b) {x : ComplexOrientation M E R.one} {Z : ProductSpace r}
    (D : Chart R x Z) (u : C(Z.X,P)) (y : ComplexOrientation M E R.one) :=
  encode C (D.eval.symm (E.pull 2 (X := whole Z) (Y := infiniteCW M) (basedClass M Z u) y.val))

abbrev Unary (A : Type) [CommRing A] := MvPowerSeries (Fin 1) A
open MvPowerSeries

def Strict (g : Unary A) : Prop :=
  g.constantCoeff = 0 ∧ g.coeff (Finsupp.single 0 1) = 1

def Change (F G : FormalGroup A) (g h : Unary A) : Prop :=
  Strict g ∧ Strict h ∧ g.subst ![h] = X 0 ∧ h.subst ![g] = X 0 ∧
  G.toPowerSeries = g.subst ![F.toPowerSeries.subst
    ![h.subst ![X (0 : Fin 2)], h.subst ![X (1 : Fin 2)]]]

def Laws (C : Coefs R A b) (L : VBundle ℂ P) (U : ProductSpace 1) (V : ProductSpace 2) : Prop :=
  ∃ (D : ∀ x, Chart R x U) (B : ∀ x, Chart R x V)
    (F : ComplexOrientation M E R.one → GradedLaw C),
  (∀ x m, Tensor L V m → (F x).law.toPowerSeries = expansion C (B x) m x) ∧
  (∀ x d, Dual L U d →
    let i := expansion C (D x) d x
    i.constantCoeff = 0 ∧ (F x).law.toPowerSeries.subst ![X 0,i] = 0 ∧
      (F x).law.toPowerSeries.subst ![i,X 0] = 0) ∧
  ∀ x y, Change (F x).law (F y).law
    (expansion C (D x) (projection U 0) y) (expansion C (D y) (projection U 0) x)

def tensorLaw : Prop :=
  ∀ (M : ProjectiveModel) (E : Theory.{0}), Represented E →
  ∀ (R : RingData E M.zeroCW), CommutativeProducts (M := M) R →
  ∃ (b : Test (pointCW M) (pointCW M) (pointCW M)), Diag (pointCW M) b ∧
  ∃ (A : Type) (inst : CommRing A), letI := inst
    ∃ (C : Coefs R A b) (T : VBundle ℂ P), LineClass.Taut T ∧ T.rank = 1 ∧
    ∃ (U : ProductSpace 1) (V : ProductSpace 2),
      Nonempty (CWStructure U.X) ∧ Nonempty (CWStructure V.X) ∧
      (∃ m, Tensor T.dual V m) ∧ (∃ d, Dual T.dual U d) ∧ Laws C T.dual U V

end IndexGeometry.TOP05.TensorSpec
