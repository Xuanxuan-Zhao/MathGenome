import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DopPointLocalKoszul

noncomputable section
open CategoryTheory TopologicalSpace Classical
namespace GeoVolumeTwo.DopPointFreeResolution
open AnalyticD Spencer.Hol
set_option backward.isDefEq.respectTransparency false
variable {T : TopCat.{0}} {H : Functions T} {n q : ℕ} {U V : Opens T}

def PointBasis (p : U) (b : Fin n → Operator H U) (E : DModule H)
    (v : Sec E.F ⊤) : Prop :=
  (∀ V : Opens T, p.val ∉ V → Subsingleton (Sec E.F V)) ∧
  (∀ V : Opens T, ∀ h : p.val ∈ V, ∀ f : Sec H.F V, H.ev V f ⟨p.val,h⟩ = 0 →
    E.mul f (restrict E.F le_top v) = 0) ∧
  ∀ V : Opens T, ∀ h : V ≤ U, p.val ∈ V →
    ∃ e : Sec E.F V ≃ₗ[ℂ] MvPolynomial (Fin n) ℂ,
      e (restrict E.F le_top v) = 1 ∧
      ∀ i s, e (E.act (cut h (b i)) s) = MvPolynomial.X i * e s

/-- Free sections are the tuples satisfying IsFreeSection. -/
abbrev Tuple (H : Functions T) (n : ℕ) (U : Opens T) (q : ℕ) := Index n q → Operator H U
def IsFreeSection (s : Tuple H n U q) := ∀ I, DifferentialOperator (s I)
def res (h : V ≤ U) (s : Tuple H n U q) : Tuple H n V q := fun I => cut h (s I)
def left (P : Operator H U) (s : Tuple H n U q) : Tuple H n U q := fun I => P * s I
def basis (H : Functions T) (U : Opens T) (I : Index n q) : Tuple H n U q := Pi.single I 1
def empty (n : ℕ) : Index n 0 := OrderEmbedding.ofStrictMono Fin.elim0 (by intro i; exact Fin.elim0 i)
def boundary (y : Fin n → Sec H.F U) (s : Tuple H n U (q+1)) : Tuple H n U q :=
  ∑ I : Index n (q+1), ∑ j : Fin (q+1),
    (-1 : ℤ)^j.val • Pi.single (DopPointLocalKoszul.delete I j) (s I * times H (y (I j)))
def aug (E : DModule H) (v : Sec E.F ⊤) (s : Tuple H n U 0) :=
  E.act (s (empty n)) (restrict E.F le_top v)

def LocalImage (y : Fin n → Sec H.F U) (s : Tuple H n U q) (z : U) : Prop :=
  ∃ W : Opens T, ∃ k : W ≤ U, z.val ∈ W ∧ ∃ t : Tuple H n W (q+1),
    IsFreeSection t ∧ boundary (DopPointLocalKoszul.cut H k y) t = res k s

structure PointResolution (y : Fin n → Sec H.F U) (E : DModule H)
    (v : Sec E.F ⊤) : Prop where
  free : ∀ q (I : Index n q), IsFreeSection (basis H U I)
  expand : ∀ q (s : Tuple H n U q), (∑ I, left (s I) (basis H U I)) = s
  valid : ∀ q (s : Tuple H n U (q+1)), IsFreeSection s → IsFreeSection (boundary y s)
  add : ∀ q (s t : Tuple H n U (q+1)), boundary y (s+t) = boundary y s + boundary y t
  linear : ∀ q P (s : Tuple H n U (q+1)), boundary y (left P s) = left P (boundary y s)
  natural : ∀ V (h : V ≤ U) q (s : Tuple H n U (q+1)),
    boundary (DopPointLocalKoszul.cut H h y) (res h s) = res h (boundary y s)
  augAdd : ∀ s t : Tuple H n U 0, IsFreeSection s → IsFreeSection t →
    aug E v (s+t) = aug E v s + aug E v t
  augLinear : ∀ P, DifferentialOperator P → ∀ s : Tuple H n U 0, IsFreeSection s →
    aug E v (left P s) = E.act P (aug E v s)
  augNatural : ∀ V (h : V ≤ U) (s : Tuple H n U 0), IsFreeSection s →
    aug E v (res h s) = restrict E.F h (aug E v s)
  square : ∀ q (s : Tuple H n U (q+2)), IsFreeSection s → boundary y (boundary y s) = 0
  augD : ∀ s : Tuple H n U 1, IsFreeSection s → aug E v (boundary y s) = 0
  positive : ∀ q (s : Tuple H n U (q+1)), IsFreeSection s → boundary y s = 0 → ∀ z, LocalImage y s z
  zero : ∀ s : Tuple H n U 0, IsFreeSection s → aug E v s = 0 → ∀ z, LocalImage y s z
  onto : ∀ w : Sec E.F U, ∃ s : Tuple H n U 0, IsFreeSection s ∧ aug E v s = w

def Statement : Prop :=
  ∀ {T : TopCat.{0}} {H : Functions T} {n : ℕ} (e : OpenPartialHomeomorph T (Fin n → ℂ)),
    (∀ V : Opens T, (V : Set T) ⊆ e.source → ∀ f : (Fin n → ℂ) → ℂ,
      (∃ s : Sec H.F V, ∀ z : V, H.ev V s z = f (e z.val)) ↔ ∀ z : V, AnalyticAt ℂ f (e z.val)) →
    let U : Opens T := ⟨e.source,e.open_source⟩
    ∀ (x : Fin n → Sec H.F U) (b : Fin n → Operator H U),
    (∀ i (z : U), H.ev U (x i) z = e z.val i) →
    (∀ i, VectorField (b i)) →
    (∀ i j, b i * times H (x j) - times H (x j) * b i = if i = j then 1 else 0) →
    (∀ V (h : V ≤ U) (A : Operator H V), Natural A → orderTest 2 A →
      (∀ i, A * times H (restrict H.F h (x i)) - times H (restrict H.F h (x i)) * A = 0) →
      orderTest 1 A) →
    ∀ (p : U) (E : DModule H) (v : Sec E.F ⊤), PointBasis p b E v →
    ∀ V (h : V ≤ U), PointResolution
      (DopPointLocalKoszul.cut H h (DopPointLocalKoszul.centered H x p)) E v
end GeoVolumeTwo.DopPointFreeResolution
