import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RhMonodromy
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RhStalk
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
open Module
namespace GeoVolumeTwo.RhPeriod
open RhBlocks AnalyticD
def τ : ℂ := 2 * Real.pi * Complex.I
variable {X : Type} [AddCommGroup X] [Module ℂ X]

/-- Integrated exponential, truncated only above the nilpotence bound. -/
def P (N : End ℂ X) (z : ℂ) : End ℂ X :=
  ∑ i ∈ Finset.range (nilpotencyClass N),
    (z^(i+1) / ((i+1).factorial : ℂ)) • N^i

def E (N : End ℂ X) (z : ℂ) : End ℂ X :=
  ∑ i ∈ Finset.range (nilpotencyClass N), (z^i / (i.factorial : ℂ)) • N^i
def T (N : End ℂ X) := E N (-τ)
def Q (N : End ℂ X) := P N (-τ)

/-- Horizontal coordinates along z = r exp(sτ). Pairing against every
functional avoids choosing any norm on the finite dimensional fiber. -/
def Form (v : ℝ → X) : Prop := ∀ l : Dual ℂ X, Continuous fun s => l (v s)

def Primitive (f v : ℝ → X) : Prop :=
  ∀ (l : Dual ℂ X) (s : ℝ), HasDerivAt (fun t => l (f t)) (τ * l (v s)) s

def Period (N : End ℂ X) (v : ℝ → X) (y : X) : Prop :=
  ∀ l : Dual ℂ X, l y = -(∫ s : ℝ in (0)..1, τ * l (T N (v s)))

def twist (N : End ℂ X) (v : ℝ → X) (s : ℝ) := E N (s * τ) (v s)

/-- Cut the circle at the basepoint. Sections in the flat frame have
twisted endpoint values. The two iff clauses compute kernel and cokernel. -/
def IntervalComparison (N : End ℂ X) : Prop :=
  (∀ v, Form v → ∃! y, Period N v y) ∧
  (∀ f v, Form v → Primitive f v → T N (f 1) = f 0 →
    Period N v (T N (f 0) - f 0)) ∧
  (∀ v y, Form v → Period N v y →
    ((∃ f, Primitive f v ∧ T N (f 1) = f 0) ↔ ∃ x, T N x - x = y)) ∧
  (∀ f, (Primitive f 0 ∧ T N (f 1) = f 0) ↔
    (∀ s, f s = f 0) ∧ T N (f 0) = f 0) ∧
  ∀ y, ∃ v, Form v ∧ Period N v y

/-- Explicit Čech homotopy on the two log strips of RhMonodromy.
The log coordinate is relative to the chosen starting radius. The
same primitive is used on both strips. On the upper overlap their
difference is zero, on the lower the A lift is z+τ in the B chart.
Subtracting the total coboundary leaves the cellular cochain (0,Qw). -/
def Descent (D : Diagram) : Prop :=
  let N := D.b.comp D.a
  (∀ z x, E N z x = x + P N z (D.b (D.a x))) ∧
  (∀ z x, T N (E N (z+τ) x) = E N z x) ∧
  (∀ w (l : Dual ℂ D.U) z, HasDerivAt (fun t => l (P N t (D.b w)))
    (l (E N z (D.b w))) z) ∧
  (∀ z w, P N z (D.b w) - T N (P N (z+τ) (D.b w)) = Q N (D.b w)) ∧
  (∀ x, twist N (fun _ => x) 0 = x) ∧
  (∀ x, Form (twist N (fun _ => x)) ∧ Period N (twist N (fun _ => x)) (Q N x))

def variation (D : Diagram) := (Q (D.b.comp D.a)).comp D.b
end GeoVolumeTwo.RhPeriod

namespace Specs.GeoVolumeTwo.RhPeriod
open _root_.GeoVolumeTwo _root_.GeoVolumeTwo.RhPeriod RhBlocks AnalyticD

def interval : Prop := ∀ (X : Vec) [FiniteDimensional ℂ X] (N : End ℂ X),
  IsNilpotent N → IntervalComparison N

def restriction : Prop := ∀ D : Diagram, Descent D ∧
  (∀ x, x + variation D (D.a x) = T (D.b.comp D.a) x) ∧
  IsUnit (Q (D.b.comp D.a)) ∧ IsUnit (T (D.b.comp D.a))

def atZero : Prop := τ ≠ 0 ∧ ∀ X : Vec, Q (0 : End ℂ X) = (-τ) • (1 : End ℂ X)

def natural : Prop := ∀ (D B : Diagram) (f : Arrow D B),
  (∀ x, f.w (D.a x) = B.a (f.u x)) ∧
  (∀ w, f.u (variation D w) = variation B (f.w w)) ∧
  (∀ z x, f.u (E (D.b.comp D.a) z x) = E (B.b.comp B.a) z (f.u x)) ∧
  ∀ z x, f.u (P (D.b.comp D.a) z x) = P (B.b.comp B.a) z (f.u x)
end Specs.GeoVolumeTwo.RhPeriod

namespace Specs.GeoVolumeTwo.RhPeriod
open _root_.GeoVolumeTwo _root_.GeoVolumeTwo.RhPeriod RhBlocks AnalyticD
open CategoryTheory HomologicalComplex
set_option backward.isDefEq.respectTransparency false

/-- The reduced analytic stalk maps into the cellular model of the
derived boundary. The identification with the boundary is uniform in
the local system and independent of the diagram giving its residue. -/
def derived : Prop :=
  (∀ (L : Rh.LS) (S : Rh.fiber L ≅ Rh.fiber L), Rh.Positive L S →
    ∃ (R : Rh.Resolution L) (u : Rh.cell S ⟶ Rh.B.obj R.I), QuasiIso u) ∧
  ∀ D : Diagram, ∃ (L : Rh.LS) (S : Rh.fiber L ≅ Rh.fiber L) (e : D.U ≅ Rh.fiber L),
    Rh.Positive L S ∧ (∀ x, S.hom (e.hom x) = e.hom (T (D.b.comp D.a) x)) ∧
    ∃ g : double (ModuleCat.ofHom D.a) Rh.step ⟶ Rh.cell S,
      g.f (-1) ≫ (doubleXIso₀ _ Rh.step).hom = (doubleXIso₀ _ Rh.step).hom ≫ e.hom ∧
      g.f 0 ≫ (doubleXIso₁ _ Rh.step (by decide)).hom =
        (doubleXIso₁ _ Rh.step (by decide)).hom ≫ ModuleCat.ofHom (variation D) ≫ e.hom
end Specs.GeoVolumeTwo.RhPeriod

namespace Specs.GeoVolumeTwo.RhPeriod
open _root_.GeoVolumeTwo _root_.GeoVolumeTwo.RhPeriod AnalyticD
def horizontal : Prop := ∀ (X : Vec) (N : End ℂ X), IsNilpotent N →
  (∀ v, Form v → Form (twist N v)) ∧
  ∀ f v, Primitive f v → f 1 = f 0 →
    Primitive (twist N f) (twist N (fun s => v s + N (f s))) ∧
    T N (twist N f 1) = twist N f 0
end Specs.GeoVolumeTwo.RhPeriod

namespace GeoVolumeTwo.RhPeriod
open CategoryTheory HomologicalComplex AnalyticD TopologicalSpace Opposite RhBlocks
set_option backward.isDefEq.respectTransparency false
abbrev disk : Opens Rh.line := ⟨Metric.ball (0 : ℂ) (Real.exp 1), Metric.isOpen_ball⟩
abbrev punct := (Opens.map Rh.j).obj disk
abbrev cut (a b : ℝ) : Set Rh.torus :=
  (fun z : ℂ => (⟨Complex.exp z, Complex.exp_ne_zero z⟩ : Rh.torus)) ''
    {z | z.re < 1 ∧ a < z.im ∧ z.im < b}

structure Cover where
  A : Opens Rh.torus
  B : Opens Rh.torus
  U : Opens Rh.torus
  V : Opens Rh.torus
  a : A.carrier = cut 0 (2*Real.pi)
  b : B.carrier = cut (-Real.pi) Real.pi
  u : U.carrier = cut 0 Real.pi
  v : V.carrier = cut (-Real.pi) 0
  i : A ≤ punct
  j : B ≤ punct
  ua : U ≤ A
  ub : U ≤ B
  va : V ≤ A
  vb : V ≤ B
  base : Rh.base ∈ B

variable (C : Cover)
abbrev Pairs (F : Sh Rh.torus) := Sec F C.A × Sec F C.B
abbrev Edges (F : Sh Rh.torus) := Sec F C.U × Sec F C.V
def cuts (F : Sh Rh.torus) (x : Sec F punct) : Pairs C F :=
  (restrict F C.i x, restrict F C.j x)
def diff (F : Sh Rh.torus) (x : Pairs C F) : Edges C F :=
  (restrict F C.ub x.2 - restrict F C.ua x.1, restrict F C.va x.1 - restrict F C.vb x.2)
abbrev atPair {F G : Sh Rh.torus} (f : F ⟶ G) (x : Pairs C F) : Pairs C G :=
  (f.hom.app (op C.A) x.1, f.hom.app (op C.B) x.2)
abbrev atEdge {F G : Sh Rh.torus} (f : F ⟶ G) (x : Edges C F) : Edges C G :=
  (f.hom.app (op C.U) x.1, f.hom.app (op C.V) x.2)
abbrev germ (F : Sh Rh.torus) := TopCat.Presheaf.germ
  ((TopCat.Presheaf.pushforward Vec Rh.j).obj F.obj) disk (0 : ℂ)
  (Metric.mem_ball_self (Real.exp_pos _))
variable {L : Rh.LS} {S : Rh.fiber L ≅ Rh.fiber L}
abbrev augment (R : Rh.Resolution L) : L.val ⟶ R.I.X (-1) :=
  (singleObjXSelf (ComplexShape.up ℤ) (-1) L.val).inv ≫ R.aug.f (-1)

/-- Horizontal frames on the log charts, normalized at log 1 = 0. -/
structure Frames (L : Rh.LS) (S : Rh.fiber L ≅ Rh.fiber L) where
  a : Sec L.val C.A ≃ₗ[ℂ] Rh.fiber L
  b : Sec L.val C.B ≃ₗ[ℂ] Rh.fiber L
  u : Sec L.val C.U ≃ₗ[ℂ] Rh.fiber L
  v : Sec L.val C.V ≃ₗ[ℂ] Rh.fiber L
  norm : ∀ y, b y = TopCat.Presheaf.germ L.val.obj C.B Rh.base C.base y
  transition : ∀ x y, (u (restrict L.val C.ub y - restrict L.val C.ua x),
    v (restrict L.val C.va x - restrict L.val C.vb y)) =
    (b y - a x, S.hom (a x) - b y)

variable {C}
/-- A homotopy in the Čech complex of I from the augmentation of
horizontal cochains to global representatives of the boundary map. -/
def Lifted (F : Frames C L S) (R : Rh.Resolution L)
    {X Y : Vec} (d : X →ₗ[ℂ] Y) (p : X →ₗ[ℂ] Rh.fiber L) (q : Y →ₗ[ℂ] Rh.fiber L)
    (k : double (ModuleCat.ofHom d) Rh.step ⟶ Rh.B.obj R.I) : Prop :=
  ∃ (s : Y →ₗ[ℂ] Pairs C (R.I.X (-1))) (l : X →ₗ[ℂ] Sec (R.I.X (-1)) punct)
      (m : Y →ₗ[ℂ] Sec (R.I.X 0) punct),
    (∀ y, diff C _ (s y) = atEdge C (augment R) (F.u.symm 0,F.v.symm (q y))) ∧
    (∀ x, cuts C _ (l x) = atPair C (augment R) (F.a.symm (p x),F.b.symm (p x)) - s (d x)) ∧
    (∀ y, cuts C _ (m y) = -atPair C (R.I.d (-1) 0) (s y)) ∧
    (∀ x, k.f (-1) ((doubleXIso₀ (ModuleCat.ofHom d) Rh.step).inv x) = germ _ (l x)) ∧
    ∀ y, k.f 0 ((doubleXIso₁ (ModuleCat.ofHom d) Rh.step (by decide)).inv y) = germ _ (m y)

abbrev Calibrated (F : Frames C L S) (R : Rh.Resolution L) (u : Rh.cell S ⟶ Rh.B.obj R.I) :=
  Lifted F R (X := Rh.fiber L) (Y := Rh.fiber L) (S.hom - 𝟙 _).hom LinearMap.id LinearMap.id u

/-- In the original Laurent frame, pull back along exp. The restricted
section is x, and the restricted one-form is b(w) dz/z. The horizontal
inclusion on each chart is exp(-zN). These are the two components
of the total Čech homotopy, including the shifted lift on the lower overlap. -/
def AnalyticHomotopy (D : Diagram) (e : D.U ≅ Rh.fiber L)
    (F : Frames C L S) (R : Rh.Resolution L)
    (k : double (ModuleCat.ofHom D.a) Rh.step ⟶ Rh.B.obj R.I) : Prop :=
  let N := D.b.comp D.a
  let loc : RhStalk.Sections D.U D.W →ₗ[ℂ] RhStalk.Sections D.U D.U :=
    LinearMap.prodMap LinearMap.id (Finsupp.mapRange.linearMap D.b)
  ∃ (p : D.U →ₗ[ℂ] Rh.fiber L) (q : D.W →ₗ[ℂ] Rh.fiber L) (H : ℂ → D.W →ₗ[ℂ] D.U),
    Lifted F R D.a p q k ∧
    (∀ x, p x = e.hom x) ∧ (∀ w, q w = e.hom (variation D w)) ∧
    (∀ z x (l : Dual ℂ D.U), HasDerivAt (fun t => l (E N (-t) x)) (-l (N (E N (-z) x))) z) ∧
    (∀ x, ∃ c : RhStalk.Germ D.U, c.val 0 = x ∧ (∀ n : ℕ, c.val (n+1) = 0) ∧
      ∀ z, E N (-z) (e.inv (p x)) + H z (D.a x) = (loc (c,0)).1.val 0) ∧
    (∀ z w (l : Dual ℂ D.U), HasDerivAt (fun t => l (H t w))
      (l ((loc (0,Finsupp.single 0 w)).2 0 - N (H z w))) z) ∧
    (∀ z w, H z w - H z w = E N (-z) (e.inv 0) ∧
      H z w - H (z+τ) w = E N (-z) (e.inv (q w))) ∧
    ∀ z x, E N (-(z+τ)) x = E N (-z) (e.inv (S.hom (e.hom x)))

end GeoVolumeTwo.RhPeriod

namespace Specs.GeoVolumeTwo.RhPeriod
open _root_.GeoVolumeTwo _root_.GeoVolumeTwo.RhPeriod RhBlocks CategoryTheory HomologicalComplex
set_option backward.isDefEq.respectTransparency false
def gluing : Prop := ∀ (D : Diagram) (L : Rh.LS) (S : Rh.fiber L ≅ Rh.fiber L)
    (e : D.U ≅ Rh.fiber L), Rh.Positive L S →
    (∀ x, S.hom (e.hom x) = e.hom (T (D.b.comp D.a) x)) →
    ∃ g : double (ModuleCat.ofHom D.a) Rh.step ⟶ Rh.cell S,
      g.f (-1) ≫ (doubleXIso₀ _ Rh.step).hom = (doubleXIso₀ _ Rh.step).hom ≫ e.hom ∧
      g.f 0 ≫ (doubleXIso₁ _ Rh.step (by decide)).hom =
        (doubleXIso₁ _ Rh.step (by decide)).hom ≫ ModuleCat.ofHom (variation D) ≫ e.hom ∧
      ∀ (C : Cover) (F : Frames C L S) (R : Rh.Resolution L) (u : Rh.cell S ⟶ Rh.B.obj R.I),
        Calibrated F R u → AnalyticHomotopy D e F R (g ≫ u)

def functorial : Prop :=
  ∃ (C : Cover) (R : ∀ L : Rh.LS, Rh.Resolution L)
    (u : ∀ (L : Rh.LS) (S : Rh.fiber L ≅ Rh.fiber L), Rh.Positive L S → (Rh.cell S ⟶ Rh.B.obj (R L).I)),
    (∀ L S h, QuasiIso (u L S h) ∧ ∃ F : Frames C L S, Calibrated F (R L) (u L S h)) ∧
    ∀ (L M : Rh.LS) S T h k (f : L.val ⟶ M.val),
      ∃ a : (R L).I ⟶ (R M).I, Nonempty (Homotopy ((R L).aug ≫ a) (Rh.single.map f ≫ (R M).aug)) ∧
      ∀ b : Rh.cell S ⟶ Rh.cell T, Rh.OnCells (Rh.action (L := L) (M := M) f) b →
        Nonempty (Homotopy (u L S h ≫ Rh.B.map a) (b ≫ u M T k))
end Specs.GeoVolumeTwo.RhPeriod
