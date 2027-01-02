import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Hazewinkel

noncomputable section
namespace IndexGeometry.TOP05.Lazard.Cartier.Strict
universe u
open PowerSeries
variable {p : ℕ} (D : Data p) {A : Type u} [CommRing A]

abbrev W := MvPolynomial ℕ D.e.range

def endpoint (a : D.e.range →+* A) : Binary A :=
  MvPowerSeries.map (a.comp D.e.rangeRestrict) (law p)

/-- h goes from b to a. Strictness gives a substitution inverse. -/
def Iso (a b : D.e.range →+* A) (h : PowerSeries A) : Prop :=
  constantCoeff h = 0 ∧ coeff 1 h = 1 ∧
  h.subst (endpoint D b) = MvPowerSeries.subst
    ![h.subst (MvPowerSeries.X (0 : Fin 2)), h.subst (MvPowerSeries.X (1 : Fin 2))]
    (endpoint D a)

/-- t j denotes the parameter conventionally indexed by j+1. -/
def param (t : ℕ → A) : ℕ → A
  | 0 => 1
  | j+1 => t j

def partialCurve {p : ℕ} (F : Binary A) (t : ℕ → A) (N : ℕ) :=
  fold F (fun i => param t i • (X : PowerSeries A)^(p^i)) N

def Expansion (a : D.e.range →+* A) (t : ℕ → A) (h : PowerSeries A) : Prop :=
  ∀ n N : ℕ, n < p^N → coeff n h = coeff n (partialCurve (p := p) (endpoint D a) t N)

def pointsType : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ D : Data p, Construction D →
  ∀ {A : Type u} [CommRing A], localAt p A →
  ∀ (a : D.e.range →+* A) (t : ℕ → A),
    (∃! φ : W D →+* A, φ.comp MvPolynomial.C = a ∧ ∀ j, φ (MvPolynomial.X j) = t j) ∧
    (∃! h : PowerSeries A, Expansion D a t h) ∧
    (∀ h, Expansion D a t h → ∃! b, Iso D a b h) ∧
    (∀ b h, Iso D a b h → ∃! s, Expansion D a s h)

def operationsType : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ D : Data p, Construction D →
  ∀ {A : Type u} [CommRing A], localAt p A →
  ∀ a : D.e.range →+* A,
    (Iso D a a X ∧ Expansion D a 0 X) ∧
    ∀ b c h k t s, Iso D a b h → Iso D b c k →
      Expansion D a t h → Expansion D b s k →
      Iso D a c (h.subst k) ∧ ∃! r, Expansion D a r (h.subst k) ∧ r 0 = t 0 + s 0

/-- Evaluate both rational logarithms in one faithful polynomial chart. -/
def unitsType : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ D : Data p, Construction D →
  ∀ (v : ℕ → D.e.range), recursion D v →
  ∃ (b : D.e.range →+* W D) (h : PowerSeries (W D)),
    Iso D MvPolynomial.C b h ∧ Expansion D MvPolynomial.C MvPolynomial.X h ∧
    b (v 0) - MvPolynomial.C (v 0) = (p : W D) * MvPolynomial.X 0 ∧
    ∃ (i : W D →+* Coordinates ℚ) (l r : Coordinates ℚ →ₐ[ℚ] Coordinates ℚ),
      Function.Injective i ∧
      (∀ x : D.e.range, l (D.chart x) = i (MvPolynomial.C x)) ∧
      (∀ x : D.e.range, r (D.chart x) = i (b x)) ∧
      ∀ n, r (ell p n) = ∑ j ∈ Finset.range (n+1),
        l (ell p j) * i (param (MvPolynomial.X : ℕ → W D) (n-j)) ^ (p^j)

end IndexGeometry.TOP05.Lazard.Cartier.Strict
