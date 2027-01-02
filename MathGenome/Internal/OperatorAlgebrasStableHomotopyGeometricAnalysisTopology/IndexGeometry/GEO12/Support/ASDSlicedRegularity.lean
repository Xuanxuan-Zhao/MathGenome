import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDSemilinearInterior
import MathGenome.Internal.FourierSobolev.P102.Sobolev.SubcriticalEmbeddings
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ASDSlicedRegularity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDSlice
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Filter P102.U4 P102.Sobolev
open scoped ENNReal NNReal Topology Manifold ContDiff Matrix Matrix.Norms.Operator
namespace IndexGeometry.GEO12.ASD.Moduli
open Geometry Gauge GaugeSpaces GaugeBundleAtlas ASDSlice
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

namespace GaugeEquation
open GaugeSpaces.Change
open private Jet Jet.add Jet.mul Jet.unique Jet.congr coeffJet smoothJet pd smoothPart
  from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeSpaces
variable {r : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

def first (u : Coeff Ω p r 2) (j : I) : Coeff Ω p r 1 :=
  fun s t => jetPart Ω p (firstIndex j) (u s t)

theorem first_entry (u : Coeff Ω p r 2) (j : I) (x : X) (s t : Fin r) :
    value (first u j) x s t =
      sobolevDerivative (u s t) (⟨{j}, by simp⟩ : SobolevIndex 4 2) x := by
  change sobolevUnderlying (jetPart Ω p (firstIndex j) (u s t)) x = _
  rw [jetPart_value]
  rfl

private theorem gaugeJet (u : Coeff Ω p r 2) (j : I) :
    Jet Ω j (value u) (value (first u j)) := by
  let w : Coeff Ω p r 1 := fun s t => jetPart Ω p (zeroSobolevIndex 4 1) (u s t)
  apply Jet.congr (coeffJet w j)
  · exact .of_forall fun x => Matrix.ext fun s t => by
      change sobolevUnderlying (jetPart Ω p (zeroSobolevIndex 4 1) (u s t)) x = _
      rw [jetPart_value]
      rfl
  · exact .of_forall fun x => Matrix.ext fun s t => by
      rw [first_entry]
      change sobolevDerivative (u s t) (jetSum (firstIndex j) (zeroSobolevIndex 4 1)) x = _
      simp [jetSum,firstIndex,zeroSobolevIndex]

def diff (a : X → Mat r) (k : I) (x : X) :=
  fderiv ℝ a x (coordinateVector 4 k)

variable (u : Coeff Ω p r 2) (z : I → Coeff Ω p r 1)
  (A C : I → X → Mat r)

/-- Differentiate ∂ⱼu + Cⱼu = u(Aⱼ + zⱼ) on coordinate lines. -/
theorem differentiate (sA : ∀ j, ContDiffOn ℝ ∞ (A j) Ω)
    (sC : ∀ j, ContDiffOn ℝ ∞ (C j) Ω)
    (tr : ∀ j, ∀ᵐ x ∂ASDSlice.μ, value (first u j) x + C j x * value u x =
      value u x * (A j x + value (z j) x)) (j k : I) :
    ∀ᵐ x ∂ASDSlice.μ, partialAt (first u j) k x +
        (diff (C j) k x * value u x + C j x * value (first u k) x) =
      value (first u k) x * (A j x + value (z j) x) +
        value u x * (diff (A j) k x + partialAt (z j) k x) :=
  Jet.unique (Jet.add (coeffJet (first u j) k)
    (Jet.mul (smoothJet (Ω := Ω) (sC j) k) (gaugeJet u k)))
    (Jet.mul (gaugeJet u k) (Jet.add (smoothJet (Ω := Ω) (sA j) k) (coeffJet (z j) k))) (tr j)

def perturb (U V A C : Mat r) : Mat r :=
  Uᴴ * C * U + Uᴴ * V - A

theorem solveFirst {U V A C Z : Mat r} (hu : Uᴴ * U = 1)
    (h : V + C * U = U * (A + Z)) : Z = perturb U V A C := by
  have e := congrArg (Uᴴ * ·) h
  simp only [mul_add, ← mul_assoc, hu, one_mul] at e
  unfold perturb
  rw [add_comm (Uᴴ * C * U), e]
  abel

/-- Right hand side of the gauge equation, polynomial in the value and first jet. -/
def source (W L : I → I → X → ℝ) (x : X) (U : Mat r) (V : I → Mat r) :=
  ∑ j, ∑ k,
    let Z := perturb U (V j) (A j x) (C j x)
    W j k x • (V k * (A j x + Z) + U * diff (A j) k x -
      (diff (C j) k x * U + C j x * V k)) -
    U * (W j k x • (A k x * Z - Z * A k x) + L j k x • Z)

theorem contract (sA : ∀ j, ContDiffOn ℝ ∞ (A j) Ω)
    (sC : ∀ j, ContDiffOn ℝ ∞ (C j) Ω)
    (tr : ∀ j, ∀ᵐ x ∂ASDSlice.μ, value (first u j) x + C j x * value u x =
      value u x * (A j x + value (z j) x))
    (unit : ∀ᵐ x ∂ASDSlice.μ, (value u x)ᴴ * value u x = 1)
    (W L : I → I → X → ℝ)
    (div : ∀ᵐ x ∂ASDSlice.μ, (∑ j, ∑ k, (W j k x • (partialAt (z j) k x +
      (A k x * value (z j) x - value (z j) x * A k x)) +
      L j k x • value (z j) x)) = 0) :
    ∀ᵐ x ∂ASDSlice.μ, (∑ j, ∑ k, W j k x • partialAt (first u j) k x) =
      source A C W L x (value u x) (fun k => value (first u k) x) := by
  filter_upwards [unit,div,ae_all_iff.mpr tr,ae_all_iff.mpr fun j =>
    ae_all_iff.mpr (differentiate u z A C sA sC tr j)] with x hu hd ht he
  rw [← sub_zero (∑ j, ∑ k, W j k x • partialAt (first u j) k x),
    ← mul_zero (value u x), ← hd]
  simp only [source, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← solveFirst hu (ht j), eq_sub_iff_add_eq.mpr (he j k)]
  simp only [smul_add, smul_sub, mul_add, mul_smul_comm]
  abel

theorem recover (sA : ∀ j, ContDiffOn ℝ ∞ (A j) Ω)
    (sC : ∀ j, ContDiffOn ℝ ∞ (C j) Ω)
    (tr : ∀ j, ∀ᵐ x ∂ASDSlice.μ, value (first u j) x + C j x * value u x =
      value u x * (A j x + value (z j) x))
    (unit : ∀ᵐ x ∂ASDSlice.μ, (value u x)ᴴ * value u x = 1)
    (f : X → Mat r) (sf : ContDiffOn ℝ ∞ f Ω) (ef : value u =ᵐ[ASDSlice.μ] f) (j : I) :
    ∃ b : X → Mat r, ContDiffOn ℝ ∞ b Ω ∧ value (z j) =ᵐ[ASDSlice.μ] b := by
  let H : Mat r →ₗ[ℝ] Mat r :=
    { toFun := fun m => mᴴ
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  have sh : ContDiffOn ℝ ∞ (fun x => (f x)ᴴ) Ω :=
    H.toContinuousLinearMap.contDiff.comp_contDiffOn sf
  have sd : ContDiffOn ℝ ∞ (diff f j) Ω :=
    (sf.fderiv_of_isOpen (m := ∞) Ω.isOpen (by simp)).clm_apply contDiffOn_const
  refine ⟨fun x => perturb (f x) (diff f j x) (A j x) (C j x),
    ((((sh.mul (sC j)).mul sf).add (sh.mul sd)).sub (sA j)), ?_⟩
  have d : value (first u j) =ᵐ[ASDSlice.μ] diff f j :=
    Jet.unique (gaugeJet u j) (smoothJet (Ω := Ω) sf j) ef
  filter_upwards [unit, tr j, ef, d] with x hu ht he hd
  rw [← he, ← hd]
  exact solveFirst hu ht

theorem smoothCoefficient {M : Manifold} {G : StructureGroup r} {B : Principal M G}
    {D : Loc M r 1} (hD : PrincipalConnection B D) (b : Patch B) (j : I) :
    ContDiffOn ℝ ∞ (localCoefficient D b j) Ω := by
  let H : (Fin r → Fin r → ℂ) ≃L[ℝ] Mat r :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  have h : ContDiffOn ℝ ∞ (fun x l m => localCoefficient D b j x l m) Ω :=
    contDiffOn_pi.mpr fun l => contDiffOn_pi.mpr fun m =>
      (smoothPart D b hD j l m).mono (Metric.ball_subset_closedBall.trans b.large)
  exact H.contDiff.comp_contDiffOn h

open private inModel from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeSpaces
open private value_add_ae from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDSliceAdjoint

variable {M : Manifold} {G : StructureGroup r} {B : Principal M G}
  {g : RiemannianMetric M} {o : Orientation M} {dim : M.dim = 4}
  {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] {P : Presentation B q}
  {a v b : Forms P} {D E : Loc M r 1} {w : Maps P}

theorem outputConnection (hq : 2 < q) (h4 : q < 4)
    (hE : PrincipalConnection B E)
    (hv : ∀ i j, value ((a+v) i j) =ᵐ[ASDSlice.μ] localCoefficient E (P.patch i) j)
    (tr : Transports P (a+v) (a+b) w) : Connections P.pieces (a+b) := by
  obtain ⟨c,hc,ec⟩ := inModel E P hE
  have e : a+v = c := by
    funext i j
    exact coeff_ext ((hv i j).trans (show value (c i j) =ᵐ[ASDSlice.μ] localCoefficient E (P.patch i) j from ec i j).symm)
  obtain ⟨act,_,_⟩ := ballModel 0 1 one_pos q hq h4 r P.n G P.pieces
  obtain ⟨_,_,_,T,_,_,_,_,_,_,action,_,_,_,_,law⟩ := act
  have et : a+b = T (a+v,w) := funext fun i => (tr.2 i).unique (action _ _ i)
  rw [et,e]
  exact (law w tr.1).2.2.2.1 c hc

theorem divergenceZero (hc : Closed M) (hD : AntiSelfDual B g o dim D)
    (hq : 2 < q) (h4 : q < 4)
    (hm : ∀ i j k, ContDiffOn ℝ ∞ (fun x => metric P g i x j k) (P.patch i).D)
    (hp : ∀ i {x}, x ∈ (P.patch i).D → (metric P g i x).PosDef)
    (ha : Background P D a) (hb : Connections P.pieces (a+b))
    (adj : Adjoint P g a b 0) (i : Fin P.n) :
    ∀ᵐ x ∂ASDSlice.μ, localAdjoint P g a b i x = 0 := by
  obtain ⟨S,hS⟩ := localAdjoint_operator P g hm hp D hD.1 a ha
  have test := localAdjoint_weak P g hm hp a b ha.1 hb _ (hS b)
  have zero (j) : ∀ᵐ x ∂ASDSlice.μ, readData P 0 j x = 0 := by
    filter_upwards [Lp.coeFn_zero ℂ (q : ℝ≥0∞) ASDSlice.μ] with x hx
    exact Matrix.ext fun _ _ => hx
  have target (y : Data P) (hy : Adjoint P g a b y)
      (hl : ∀ j, ∀ᵐ x ∂ASDSlice.μ, readData P y j x ∈ G.lie) : Target P g a y :=
    ⟨hl, adjoint_overlap P g hp a b ha.1 hb y hy hl,
      adjoint_perp hc g o dim D hD hq h4 P hp a b ha hb y hy hl⟩
  have tt := target (S b) test fun j => by
    filter_upwards [hS b j,localAdjoint_lie P g a b ha.1 hb j] with x he hx
    rwa [he]
  have tz := target 0 adj fun j => by
    filter_upwards [zero j] with x hx
    rw [hx]
    exact G.lie.zero_mem
  have eq := hS b i
  rw [adjoint_unique P g hm hp a b _ _ tt tz test adj] at eq
  filter_upwards [eq,zero i] with x he hx using he.symm.trans hx

theorem transportFirst (ha : Background P D a)
    (hv : ∀ i j, value ((a+v) i j) =ᵐ[ASDSlice.μ] localCoefficient E (P.patch i) j)
    (tr : Transports P (a+v) (a+b) w) (i : Fin P.n) (j : I) :
    ∀ᵐ x ∂ASDSlice.μ, value (first (w i) j) x +
      localCoefficient E (P.patch i) j x * value (w i) x =
      value (w i) x * (localCoefficient D (P.patch i) j x + value (b i j) x) := by
  have eb : value ((a+b) i j) =ᵐ[ASDSlice.μ]
      fun x => localCoefficient D (P.patch i) j x + value (b i j) x := by
    filter_upwards [value_add_ae (a i j) (b i j),ha.2 i j] with x he hx
    exact he.trans (congrArg (· + value (b i j) x) hx)
  filter_upwards [tr.1.1 i,tr.2 i,hv i j,eb] with x hx ht he hb
  rw [← hb, ← he, ht j, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    (G.unitary _ hx).2, one_mul, one_mul, add_comm]
  exact congrArg (_ + ·) (Matrix.ext (first_entry (w i) j x))

def InteriorRegularity : Prop :=
  ∀ {r : ℕ} (q : ℝ≥0) [Fact (1 ≤ (q : ℝ≥0∞))], 2 < q → q < 4 →
    ∀ (u : Coeff Ω q r 2) (f : X → Mat r), ContinuousOn f (closure (Ω : Set X)) →
    value u =ᵐ[ASDSlice.μ] f →
    ∀ (A C : I → X → Mat r) (W L : I → I → X → ℝ),
    (∀ j, ContDiffOn ℝ ∞ (A j) Ω) → (∀ j, ContDiffOn ℝ ∞ (C j) Ω) →
    (∀ j k, ContDiffOn ℝ ∞ (W j k) Ω) → (∀ j k, ContDiffOn ℝ ∞ (L j k) Ω) →
    (∀ x ∈ (Ω : Set X), (Matrix.of fun j k => -W j k x).PosDef) →
    (∀ᵐ x ∂ASDSlice.μ, (∑ j, ∑ k, W j k x • partialAt (first u j) k x) =
      source A C W L x (value u x) (fun k => value (first u k) x)) →
    ContDiffOn ℝ ∞ f Ω

theorem onCharts (reg : InteriorRegularity)
    (hc : Closed M) (hD : AntiSelfDual B g o dim D)
    (hq : 2 < q) (h4 : q < 4)
    (hm : ∀ i j k, ContDiffOn ℝ ∞ (fun x => metric P g i x j k) (P.patch i).D)
    (hp : ∀ i {x}, x ∈ (P.patch i).D → (metric P g i x).PosDef)
    (ha : Background P D a) (hE : PrincipalConnection B E)
    (hv : ∀ i j, value ((a+v) i j) =ᵐ[ASDSlice.μ] localCoefficient E (P.patch i) j)
    (adj : Adjoint P g a b 0) (tr : Transports P (a+v) (a+b) w) (i : Fin P.n) (j : I) :
    ∃ f : X → Mat r, ContDiffOn ℝ ∞ f Ω ∧ value (b i j) =ᵐ[ASDSlice.μ] f := by
  have hb := outputConnection hq h4 hE hv tr
  have hz := divergenceZero hc hD hq h4 hm hp ha hb adj i
  have ht := transportFirst ha hv tr i
  have unit : ∀ᵐ x ∂ASDSlice.μ, (value (w i) x)ᴴ * value (w i) x = 1 :=
    (tr.1.1 i).mono fun _ hx => (G.unitary _ hx).1
  have sA := smoothCoefficient hD.1 (P.patch i)
  have sC := smoothCoefficient hE (P.patch i)
  have eq := contract _ _ _ _ sA sC ht unit (principalWeight P g i) (lowerWeight P g i)
    (by
      filter_upwards [hz,ae_all_iff.mpr (ha.2 i)] with x hx ex
      simpa only [localAdjoint, divergenceExpression, localCoefficient, ex] using hx)
  obtain ⟨e,h⟩ := GaugeBallGeometry.ballGeometry 0 1 one_pos
  obtain ⟨f,cf,_,ef⟩ := GaugeMap.continuousRepresentative (tr.1.1 i) e h hq h4
  have sub : (Ω : Set X) ⊆ (P.patch i).D :=
    Metric.ball_subset_closedBall.trans (P.patch i).large
  obtain ⟨sr,pr,si⟩ := metric_coefficients (m := metric P g i) (hm i) (fun _ hx => hp i hx)
  have sw (j k) : ContDiffOn ℝ ∞ (principalWeight P g i j k) Ω := ((si j k).neg).mono sub
  have sl (j k) : ContDiffOn ℝ ∞ (lowerWeight P g i j k) Ω :=
    ((sr.inv (fun x hx => (pr x hx).ne')).mono sub).mul
      ((((sr.mono sub).mul (sw j k)).fderiv_of_isOpen (m := ∞) Ω.isOpen (by simp)).clm_apply
        contDiffOn_const)
  refine recover _ _ _ _ sA sC ht unit f (reg q hq h4 _ f cf ef _ _ _ _ sA sC sw sl ?_ eq) ef j
  intro x hx
  simp only [principalWeight, neg_neg]
  exact (hp i (sub hx)).inv

end GaugeEquation

namespace GaugeEquation
open Obstruction.Bootstrap.Interior P201Specs.Elliptic.LocalW2p

section
/- The source has at most two factors involving first derivatives. The same calculation works for Hölder estimates and for the higher Sobolev algebra. -/

abbrev Pred := (X → ℝ) → Prop
structure Rules (R : Pred) : Prop where
  smooth : ∀ {f}, ContDiffOn ℝ ∞ f Ω → R f
  sub : ∀ {f g}, R f → R g → R (fun x => f x - g x)
  sum : ∀ {m : ℕ} {f : Fin m → X → ℝ}, (∀ i, R (f i)) → R (fun x => ∑ i, f i x)

def Times (P Q R : Pred) := ∀ {f g}, P f → Q g → R (fun x => f x * g x)
variable {r : ℕ} {P Q R : Pred} {F H : X → Mat r}

theorem Rules.neg (h : Rules R) {f} (hf : R f) : R (fun x => -f x) := by
  simpa using h.sub (h.smooth (contDiffOn_const (c := 0))) hf

theorem Rules.add (h : Rules R) {f g} (hf : R f) (hg : R g) : R (fun x => f x + g x) := by
  simpa using h.sub hf (h.neg hg)

def Entries (R : Pred) (F : X → Mat r) := ∀ i j,
  R (fun x => (F x i j).re) ∧ R (fun x => (F x i j).im)

theorem Rules.mat (h : Rules R) (hf : ContDiffOn ℝ ∞ F Ω) : Entries R F := by
  intro i j
  have c := (Matrix.entryLinearMap ℝ ℂ i j : Mat r →ₗ[ℝ] ℂ).toContinuousLinearMap.contDiff.comp_contDiffOn hf
  exact ⟨h.smooth (Complex.reCLM.contDiff.comp_contDiffOn c),
    h.smooth (Complex.imCLM.contDiff.comp_contDiffOn c)⟩

theorem Rules.plus (h : Rules R) (a : Entries R F) (b : Entries R H) :
    Entries R (fun x => F x + H x) :=
  fun i j => ⟨h.add (a i j).1 (b i j).1,h.add (a i j).2 (b i j).2⟩
theorem Rules.minus (h : Rules R) (a : Entries R F) (b : Entries R H) :
    Entries R (fun x => F x - H x) :=
  fun i j => ⟨h.sub (a i j).1 (b i j).1,h.sub (a i j).2 (b i j).2⟩
theorem Rules.star (h : Rules R) (a : Entries R F) :
    Entries R (fun x => (F x)ᴴ) :=
  fun i j => ⟨(a j i).1, h.neg (a j i).2⟩

theorem Rules.prod (h : Rules R) (t : Times P Q R) (a : Entries P F) (b : Entries Q H) :
    Entries R (fun x => F x * H x) := by
  intro i j
  simp only [Matrix.mul_apply,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im]
  exact ⟨h.sum fun k => h.sub (t (a i k).1 (b k j).1) (t (a i k).2 (b k j).2),
    h.sum fun k => h.add (t (a i k).1 (b k j).2) (t (a i k).2 (b k j).1)⟩

theorem scaleEntries (t : Times P Q R) {f} (a : P f) (b : Entries Q H) :
    Entries R (fun x => f x • H x) := by
  intro i j
  simp only [Matrix.smul_apply,Complex.real_smul,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  exact ⟨t a (b i j).1,t a (b i j).2⟩

theorem Rules.total (h : Rules R) {m : ℕ} {F : Fin m → X → Mat r} (a : ∀ i, Entries R (F i)) :
    Entries R (fun x => ∑ i, F i x) := by
  intro i j
  simp only [Matrix.sum_apply,Complex.re_sum,Complex.im_sum]
  exact ⟨h.sum fun k => (a k i j).1,h.sum fun k => (a k i j).2⟩

theorem Entries.weaken (h : ∀ f, P f → Q f) (a : Entries P F) : Entries Q F :=
  fun i j => ⟨h _ (a i j).1,h _ (a i j).2⟩

theorem sourceEntries (b : Rules P) (d : Rules Q) (e : Rules R)
    (bd : ∀ f, P f → Q f) (de : ∀ f, Q f → R f)
    (pd : Times P Q Q) (dp : Times Q P Q) (dd : Times Q Q R) (pe : Times P R R)
    {A C : I → X → Mat r} {W L : I → I → X → ℝ}
    (sa : ∀ j, ContDiffOn ℝ ∞ (A j) Ω) (sc : ∀ j, ContDiffOn ℝ ∞ (C j) Ω)
    (sw : ∀ j k, ContDiffOn ℝ ∞ (W j k) Ω) (sl : ∀ j k, ContDiffOn ℝ ∞ (L j k) Ω)
    {U : X → Mat r} {V : I → X → Mat r} (u : Entries P U) (v : ∀ j, Entries Q (V j)) :
    Entries R (fun x => source A C W L x (U x) (fun k => V k x)) := by
  have sm {a : X → Mat r} (h : ContDiffOn ℝ ∞ a Ω) (k) : Entries P (diff a k) :=
    b.mat ((h.fderiv_of_isOpen (m := ∞) Ω.isOpen (by simp)).clm_apply contDiffOn_const)
  unfold source
  refine e.total fun j => e.total fun k => ?_
  have z : Entries Q (fun x => perturb (U x) (V j x) (A j x) (C j x)) :=
    d.minus (d.plus (d.prod dp (d.prod pd (b.star u) (d.mat (sc j))) u)
      (d.prod pd (b.star u) (v j))) (d.mat (sa j))
  exact e.minus (scaleEntries pe (b.smooth (sw j k))
    (e.minus (e.plus (e.prod dd (v k) (d.plus (d.mat (sa j)) z))
      (e.prod pe u ((sm (sa j) k).weaken bd |>.weaken de)))
      ((d.plus (d.prod pd (sm (sc j) k) (u.weaken bd))
        (d.prod pd (b.mat (sc j)) (v k))).weaken de)))
    (e.prod pe u ((d.plus (scaleEntries pd (b.smooth (sw j k))
      (d.minus (d.prod pd (b.mat (sa k)) z) (d.prod dp z (b.mat (sa k)))))
      (scaleEntries pd (b.smooth (sl j k)) z)).weaken de))
end

section
/- Local Sobolev regularity as a constant family on the real line. -/
abbrev LP (p : ℝ≥0∞) : Pred := LocallyMemLp Ω p
abbrev O := (Set.univ : Set ℝ)
abbrev distF (f : X → ℝ) := induced (fun _ : ℝ => f) Ω
def Reg (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) : Pred :=
  fun f => LP p f ∧ Regular O p (distF f) n

variable {p t : ℝ≥0∞} {f g : X → ℝ} {n : ℕ}

theorem finiteOn {D : P201Specs.Domain 4} (h : RelativelyCompactIn D Ω) :
    IsFiniteMeasure (P201Specs.domainMeasure D) :=
  isFiniteMeasure_restrict.mpr (h.1.isBounded.subset subset_closure).measure_lt_top.ne

theorem downgrade (h : p ≤ t) (f) (hf : LP t f) : LP p f := by
  intro D hc
  have finite := finiteOn hc
  exact (hf D hc).mono_exponent h

theorem smoothLP (p : ℝ≥0∞) (hf : ContDiffOn ℝ ∞ f Ω) : LP p f := by
  intro D h
  have finite := finiteOn h
  obtain ⟨B,hB⟩ := h.1.exists_bound_of_continuousOn (hf.continuousOn.mono h.2)
  exact (memLp_top_of_bound ((hf.continuousOn.mono (subset_closure.trans h.2)).aestronglyMeasurable
    D.isOpen.measurableSet) B ((ae_restrict_mem D.isOpen.measurableSet).mono
      fun x hx => hB x (subset_closure hx))).mono_exponent le_top

theorem lpRules (p : ℝ≥0∞) : Rules (LP p) where
  smooth := smoothLP p
  sub a b D h := (a D h).sub (b D h)
  sum a D h := memLp_finsetSum _ fun i _ => a i D h

theorem lpTimes {s : ℝ≥0∞} [p.HolderTriple t s] : Times (LP p) (LP t) (LP s) :=
  fun a b D h => (a D h).fun_mul (b D h)

variable [Fact (1 ≤ p)]

theorem ofLocal (a : LP p f) : LocalLp O p (distF f) := by
  intro D h
  have s : D ≤ Ω := fun _ hx => h.2 (subset_closure hx)
  refine ⟨fun _ => (a D h).toLp f,contDiffOn_const,fun _ _ => ?_⟩
  exact (P201.Weyl.regular_restriction s _ (a.locallyIntegrableOn Fact.out)).trans
    (sameDistribution (p := p) (a D h) (a D h).coeFn_toLp.symm)

theorem toLocal (hf : LocallyIntegrableOn f Ω volume) (a : LocalLp O p (distF f)) :
    LP p f := by
  intro D h
  obtain ⟨v,_,e⟩ := represented (f := fun _ : ℝ => f) (fun _ _ => hf) a h
  exact (Lp.memLp (v 0)).ae_eq (e 0 trivial)

theorem smoothReg (hf : ContDiffOn ℝ ∞ f Ω) : Reg p n f := by
  refine ⟨smoothLP p hf,fun α _ => ?_⟩
  have sm (l : List I) : ContDiffOn ℝ ∞ (partialWord f l) Ω := by
    induction l with
    | nil => exact hf
    | cons j l ih =>
      exact (ih.fderiv_of_isOpen (m := ∞) Ω.isOpen (by simp)).clm_apply contDiffOn_const
  change LocalLp O p (fun _ => distributionPartial α (regularDistribution Ω f))
  rw [derivative_classicalCompatibility 4 ℝ Ω α f (hf.of_le (by simp))]
  exact ofLocal (smoothLP p (sm (α.sort (· ≤ ·))))

theorem regRules (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) : Rules (Reg p n) where
  smooth := smoothReg
  sub := by
    intro f g a b
    refine ⟨(lpRules p).sub a.1 b.1,(a.2.sub b.2).congr fun _ _ => ?_⟩
    exact (P201.Heat.regularDistribution_sub (a.1.locallyIntegrableOn Fact.out)
      (b.1.locallyIntegrableOn Fact.out)).symm
  sum := by
    intro m f a
    refine ⟨(lpRules p).sum (fun i => (a i).1),
      (regularSum (fun i => distF (f i)) (fun i => (a i).2)).congr fun _ _ => ?_⟩
    have e : (fun x => ∑ i, f i x) = ∑ i, f i := by ext; simp
    rw [e]
    exact (P201.Heat.regularDistribution_sum Finset.univ f
      (fun i _ => (a i).1.locallyIntegrableOn Fact.out)).symm

theorem regTimes (hp : 4 < p.toReal) : Times (Reg p (n+1)) (Reg p (n+1)) (Reg p (n+1)) := by
  intro f g a b
  have hf : IntegrableFamily O Ω (fun _ => f) := fun _ _ => a.1.locallyIntegrableOn Fact.out
  have hg : IntegrableFamily O Ω (fun _ => g) := fun _ _ => b.1.locallyIntegrableOn Fact.out
  have inf := (a.2.mono (show 1 ≤ n+1 by omega)).infinity isOpen_univ hp
  exact ⟨lpTimes (toLocal (hf 0 trivial) inf) b.1,
    regularProduct isOpen_univ hp hf hg inf a.2 b.2⟩
end

section
/- The first gain uses the subcritical embedding on a cutoff of the derivative. -/
open P201Specs
theorem raiseLocal {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 2 < p) (h4 : p < 4)
    {f : X → ℝ} (hf : Reg p 1 f) : LP (criticalExponent 4 p) f := by
  intro V hV
  obtain ⟨D,hD,hVD⟩ := DifferenceQuotient.exists_relativelyCompact_open hV.1 hV.2
  have sub : D ≤ Ω := fun _ hx => hD.2 (subset_closure hx)
  obtain ⟨w,_,ew⟩ := hf.2.sobolev isOpen_univ hD
  have rep : (sobolevUnderlying (w 0) : X → ℝ) =ᵐ[domainMeasure D] f :=
    (regular_injectivity 4 ℝ D _ _ (domainLp_locallyIntegrable D p _)
      ((hf.1.locallyIntegrableOn Fact.out).mono_set sub)).mp
      ((ew 0 trivial).symm.trans (P201.Weyl.regular_restriction sub _
        (hf.1.locallyIntegrableOn Fact.out)))
  obtain ⟨a,_,K,hK,_,ha⟩ := P102.U4.cutoff 4 D ⟨_,hV.1⟩ hVD
  let b : P201Specs.Test ℝ (⊤ : Domain 4) := zeroExtension ℝ le_top a
  have eb : (b : X → ℝ) = a := funext (zeroExtensionProperties 4 ℝ D ⊤ le_top a).1
  have s : tsupport b ∩ ((⊤ : Domain 4) : Set X) ⊆ D := by
    rw [eb]
    exact Set.inter_subset_left.trans a.tsupport_subset
  let l := Extension.relativeCutoffSobolev D ⊤ p b s
  have e := Extension.relativeCutoffSobolev_underlying_ae D ⊤ p b s (w 0)
  obtain ⟨T,_,hT⟩ := subcritical_whole.2 4 (by decide) p (by exact le_trans (by norm_num) hp.le)
    (by norm_num; exact h4) ℝ
  have le : domainMeasure V ≤ domainMeasure (⊤ : Domain 4) :=
    Measure.restrict_mono (show V ≤ ⊤ from le_top) le_rfl
  have le' : domainMeasure V ≤ domainMeasure D :=
    Measure.restrict_mono (subset_closure.trans hVD) le_rfl
  refine ((Lp.memLp (T (l (w 0)))).mono_measure le).ae_eq ?_
  filter_upwards [ae_mono le (hT (l (w 0))),ae_mono le e,ae_mono le' rep,
    ae_restrict_mem V.isOpen.measurableSet] with x hx ex rx vx
  have eq : sobolevUnderlying (l (w 0)) x = b x * sobolevUnderlying (w 0) x := ex
  exact hx.trans (eq.trans (by rw [eb,ha x (hK (subset_closure vx)),one_mul,rx]))

theorem reachFive (R : ℝ≥0 → Prop) {q : ℝ≥0} (hq : 2 < q) (h4 : q < 4) (h : R q)
    (step : ∀ p t : ℝ≥0, 2 < p → p < 4 → 2 < t → 2*t ≤ criticalExponent 4 p →
      R p → R t) : R 5 := by
  have reach (n : ℕ) : ∃ p : ℝ≥0, 2 < p ∧ p < 4 ∧
      (3 ≤ p ∨ (q : ℝ) + n * (q-2 : ℝ) ≤ p) ∧ R p := by
    induction n with
    | zero => exact ⟨q,hq,h4,Or.inr (by simp),h⟩
    | succ n ih =>
      obtain ⟨p,hp,hp4,hp',r⟩ := ih
      by_cases h3 : 3 ≤ p
      · exact ⟨p,hp,hp4,.inl h3,r⟩
      have hpR : 2 < (p : ℝ) := by exact_mod_cast hp
      let t : ℝ≥0 := ⟨min 3 (2*(p:ℝ)-2),by exact le_min (by norm_num) (by linarith)⟩
      have et : (t : ℝ) = min 3 (2*(p:ℝ)-2) := rfl
      have ht : 2 < t := by
        apply NNReal.coe_lt_coe.mp
        rw [et,NNReal.coe_ofNat]
        exact lt_min (by norm_num) (by linarith)
      refine ⟨t,ht,?_,?_,step p t hp hp4 ht ?_ r⟩
      · apply NNReal.coe_lt_coe.mp
        rw [et,NNReal.coe_ofNat]
        exact lt_of_le_of_lt (min_le_left ..) (by norm_num)
      · rw [Nat.cast_succ]
        have b := hp'.resolve_left h3
        have a : (q : ℝ) ≤ p := by
          have eq : 2 < (q : ℝ) := by exact_mod_cast hq
          nlinarith [(show (0:ℝ) ≤ n by positivity)]
        rw [et]
        rcases le_total 3 (2*(p:ℝ)-2) with e|e
        · left
          apply NNReal.coe_le_coe.mp
          rw [et,NNReal.coe_ofNat,min_eq_left e]
        · right
          rw [min_eq_right e]
          linarith
      · norm_num [criticalExponent]
        rw [le_div_iff₀ (tsub_pos_iff_lt.mpr hp4)]
        apply NNReal.coe_le_coe.mp
        simp only [NNReal.coe_mul,NNReal.coe_sub hp4.le,NNReal.coe_ofNat]
        have hpr : (p : ℝ) < 4 := by exact_mod_cast hp4
        have b : (t:ℝ) ≤ 2*p-2 := min_le_right ..
        nlinarith [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr hpr.le),sq_nonneg ((p:ℝ)-2)]
  obtain ⟨n,hn⟩ := exists_nat_gt (3 / ((q:ℝ)-2))
  obtain ⟨p,hp,hp4,b,r⟩ := reach n
  have hq' : 2 < (q:ℝ) := by exact_mod_cast hq
  have h3 : (3:ℝ) ≤ p := by
    rcases b with b|b
    · exact_mod_cast b
    · linarith [(div_lt_iff₀ (by linarith : 0 < (q:ℝ)-2)).mp hn]
  refine step p 5 hp hp4 (by norm_num) ?_ r
  norm_num [criticalExponent]
  rw [le_div_iff₀ (tsub_pos_iff_lt.mpr hp4)]
  apply NNReal.coe_le_coe.mp
  norm_num [NNReal.coe_sub hp4.le]
  linarith
end

section
/- Pass the almost everywhere matrix identity to scalar distributions. -/
variable {W : I → I → X → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable {r : ℕ} {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

def scalarSystem (sw : ∀ j k, ContDiffOn ℝ ∞ (W j k) Ω) : InteriorLp.System Ω 1 where
  a j k := ⟨_,(sw j k).neg⟩
  b _ _ _ := Divergence.con Ω 0
  c _ _ := Divergence.con Ω 0

theorem elliptic (sw : ∀ j k, ContDiffOn ℝ ∞ (W j k) Ω)
    (pos : ∀ x ∈ (Ω : Set X), (Matrix.of fun j k => -W j k x).PosDef) :
    LocalElliptic (scalarSystem sw) := by
  intro U h
  by_cases ne : (U : Set X).Nonempty
  · exact elliptic_of_positive h ne _ pos
  exact ⟨1,one_pos,fun x hx => (ne ⟨x,hx⟩).elim⟩

omit [Fact (1 ≤ p)] in
theorem lpOfMem {f : X → ℝ} (hf : MemLp f p ASDSlice.μ) : LP p f :=
  fun _ h => hf.mono_measure (Measure.restrict_mono (subset_closure.trans h.2) le_rfl)

theorem scalarApply (sw : ∀ j k, ContDiffOn ℝ ∞ (W j k) Ω)
    (u : Coeff Ω q r 2) (s t : Fin r) (π : ℂ →L[ℝ] ℝ)
    (F : X → Mat r)
    (eq : ∀ᵐ x ∂ASDSlice.μ, (∑ j, ∑ k, W j k x • partialAt (first u j) k x) = F x) :
    (scalarSystem sw).apply (fun _ => regularDistribution Ω
      (fun x => π (value u x s t))) 0 =
      regularDistribution Ω (fun x => π (F x s t)) := by
  let h := fun j k x => π (partialAt (first u j) k x s t)
  have lh (j k) : LP q (h j k) :=
    lpOfMem (π.comp_memLp (sobolevDerivative (first u j s t) (firstIndex k)))
  let T := regularDistribution Ω (fun x => π (value u x s t))
  have jet (j k : I) : P201Specs.distributionDerivative {j,k} T =
      regularDistribution Ω (h j k) := by
    let α := jetSum (firstIndex k) (firstIndex j)
    have e : ({j,k} : MultiIndex 4) = α.val := by
      exact (Multiset.singleton_add j ({k} : MultiIndex 4)).symm.trans (add_comm _ _)
    rw [e]
    exact component_distribution (le_refl Ω) π (u s t) α
  let H := fun j k x => W j k x * h j k x
  have lH (j k) : LP q (H j k) :=
    (InteriorLp.localProduct Fact.out ⟨_,sw j k⟩ (lh j k)).1
  have term (j k : I) :
      -P201Specs.distributionMultiply ((scalarSystem sw).a j k)
        (P201Specs.distributionDerivative {j,k} T) = regularDistribution Ω (H j k) := by
    rw [jet]
    refine Eq.trans ?_ (InteriorLp.localProduct Fact.out ⟨_,sw j k⟩ (lh j k)).2.symm
    ext φ
    change -regularDistribution Ω (h j k)
      (testMultiplier ((scalarSystem sw).a j k) φ) =
      regularDistribution Ω (h j k) (testMultiplier ⟨_,sw j k⟩ φ)
    rw [← map_neg]
    congr 1
    ext x
    change -(-W j k x * φ x) = W j k x * φ x
    simp
  have regSum (f : I → X → ℝ) (a : ∀ i, LP q (f i)) :
      regularDistribution Ω (fun x => ∑ i, f i x) = ∑ i, regularDistribution Ω (f i) := by
    rw [show (fun x => ∑ i, f i x) = ∑ i, f i by ext; simp]
    exact P201.Heat.regularDistribution_sum _ f (fun i _ => (a i).locallyIntegrableOn Fact.out)
  have zero (T : DistributionSpace ℝ Ω) :
      P201Specs.distributionMultiply (Divergence.con Ω 0) T = 0 :=
    (Divergence.mcon 0 T).trans (zero_smul ..)
  have e : (fun x => ∑ j, ∑ k, H j k x) =ᵐ[ASDSlice.μ] fun x => π (F x s t) := by
    filter_upwards [eq] with x hx
    simp only [← hx,Matrix.sum_apply,Matrix.smul_apply,map_sum,map_smul,smul_eq_mul,H,h]
  have lh' j := (lpRules q).sum (lH j)
  have l := (lpRules q).sum lh'
  have l' : LP q (fun x => π (F x s t)) := fun D hc =>
    (l D hc).ae_eq (ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hc.2) e)
  have ee := (regular_injectivity 4 ℝ Ω _ _ (l.locallyIntegrableOn Fact.out)
    (l'.locallyIntegrableOn Fact.out)).mpr e
  rw [← ee,regSum _ lh']
  unfold InteriorLp.System.apply
  change -(∑ j, ∑ k, P201Specs.distributionMultiply ((scalarSystem sw).a j k)
    (P201Specs.distributionDerivative {j,k} T)) +
    (∑ _ : Fin 1, ((∑ i : I, P201Specs.distributionMultiply (Divergence.con Ω 0)
      (P201Specs.distributionDerivative {i} T)) + P201Specs.distributionMultiply
        (Divergence.con Ω 0) T)) = _
  simp only [zero, Finset.sum_const_zero, add_zero, ← Finset.sum_neg_distrib,term]
  exact Finset.sum_congr rfl fun j _ => (regSum _ (lH j)).symm
end

section
/- Recover the weak first jet at each improved exponent by distributional uniqueness. -/
variable {W : I → I → X → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable {r n : ℕ} {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

theorem scalarBase (u : Coeff Ω q r 2) (s t : Fin r) (π : ℂ →L[ℝ] ℝ) :
    Reg q 2 (fun x => π (value u x s t)) := by
  refine ⟨lpOfMem (π.comp_memLp (sobolevUnderlying (u s t))),fun α h => ?_⟩
  change LocalLp O q (fun _ => distributionPartial α (regularDistribution Ω
    (π ∘ sobolevUnderlying (u s t))))
  have e := component_distribution (le_refl Ω) π (u s t) (⟨α,h⟩ : SobolevIndex 4 2)
  change distributionPartial α _ = _ at e
  rw [e]
  exact ofLocal (lpOfMem (π.comp_memLp _))

theorem scalarFirst (u : Coeff Ω q r 2) (s t : Fin r) (π : ℂ →L[ℝ] ℝ)
    (a : Reg p (n+1) (fun x => π (value u x s t))) (i : I) :
    Reg p n (fun x => π (value (first u i) x s t)) := by
  have d := a.2.diff i
  have b : Regular O p (distF (fun x => π (value (first u i) x s t))) n := by
    refine d.congr fun _ _ => ?_
    simp only [first_entry]
    exact component_distribution (le_refl Ω) π (u s t) (⟨{i},by simp⟩ : SobolevIndex 4 2)
  exact ⟨toLocal (locallyIntegrableOn_of_locallyIntegrable_restrict
    ((π.comp_memLp (sobolevUnderlying (first u i s t))).locallyIntegrable Fact.out)) b.base,b⟩

theorem matFirst {u : Coeff Ω q r 2} (a : Entries (Reg p (n+1)) (value u)) (i : I) :
    Entries (Reg p n) (value (first u i)) :=
  fun s t => ⟨scalarFirst u s t Complex.reCLM (a s t).1 i,
    scalarFirst u s t Complex.imCLM (a s t).2 i⟩

theorem matGain (sw : ∀ j k, ContDiffOn ℝ ∞ (W j k) Ω)
    (pos : ∀ x ∈ (Ω : Set X), (Matrix.of fun j k => -W j k x).PosDef)
    {u : Coeff Ω q r 2} {F : X → Mat r}
    (eq : ∀ᵐ x ∂ASDSlice.μ, (∑ j, ∑ k, W j k x • partialAt (first u j) k x) = F x)
    (hp : 1 < p.toReal)
    (hu : Entries (LP p) (value u)) (hf : Entries (Reg p n) F) :
    Entries (Reg p (n+2)) (value u) := by
  intro s t
  have gain (π : ℂ →L[ℝ] ℝ) (a : LP p (fun x => π (value u x s t)))
      (b : Reg p n (fun x => π (F x s t))) : Reg p (n+2) (fun x => π (value u x s t)) := by
    refine ⟨a,higherGain _ (elliptic sw pos) hp isOpen_univ
      (fun _ => distF (fun x => π (value u x s t))) (fun _ => ofLocal a) ?_ 0⟩
    intro j
    have ej : j = 0 := Subsingleton.elim ..
    subst j
    exact b.2.congr fun _ _ => (scalarApply sw u s t π F eq).symm
  exact ⟨gain Complex.reCLM (hu s t).1 (hf s t).1,
    gain Complex.imCLM (hu s t).2 (hf s t).2⟩

theorem regZero (f) (hf : LP p f) : Reg p 0 f := by
  refine ⟨hf,fun α h => ?_⟩
  rw [Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)]
  change LocalLp O p (Obstruction.Bootstrap.Interior.deriv 0 _)
  rw [Obstruction.Bootstrap.Interior.deriv_zero]
  exact ofLocal hf

theorem bounded {u : Coeff Ω q r 2} {f : X → Mat r}
    (cf : ContinuousOn f (closure (Ω : Set X))) (ef : value u =ᵐ[ASDSlice.μ] f) :
    Entries (LP ⊤) (value u) := by
  intro s t
  have aux (π : ℂ →L[ℝ] ℝ) : LP ⊤ (fun x => π (value u x s t)) := by
    have c : ContinuousOn (fun x => π (f x s t)) (closure (Ω : Set X)) :=
      π.continuous.comp_continuousOn
        ((Matrix.entryLinearMap ℝ ℂ s t : Mat r →ₗ[ℝ] ℂ).toContinuousLinearMap.continuous.comp_continuousOn cf)
    have co : IsCompact (closure (Ω : Set X)) := Metric.isBounded_ball.isCompact_closure
    obtain ⟨C,hC⟩ := co.exists_bound_of_continuousOn c
    refine lpOfMem (memLp_top_of_bound
      (π.comp_memLp (sobolevUnderlying (u s t))).aestronglyMeasurable C ?_)
    filter_upwards [ef,ae_restrict_mem Ω.isOpen.measurableSet] with x hx ex
    change ‖π (value u x s t)‖ ≤ C
    rw [hx]
    exact hC _ (subset_closure ex)
  exact ⟨aux Complex.reCLM,aux Complex.imCLM⟩
end

section
/- After reaching exponent five, gain one derivative per iteration. -/
local instance fiveFact : Fact (1 ≤ (5 : ℝ≥0∞)) := ⟨by norm_num⟩
open private doubleHolder from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeSpaces
variable {r : ℕ} {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]
theorem smoothEntry {u : Coeff Ω q r 2} {f : X → Mat r}
    (cf : ContinuousOn f (closure (Ω : Set X))) (ef : value u =ᵐ[ASDSlice.μ] f)
    (s t : Fin r) (π : ℂ →L[ℝ] ℝ)
    (all : ∀ n, Reg 5 (n+2) (fun x => π (value u x s t))) :
    ContDiffOn ℝ ∞ (fun x => π (f x s t)) Ω := by
  have c : ContinuousOn (fun x => π (f x s t)) Ω :=
    π.continuous.comp_continuousOn
      ((Matrix.entryLinearMap ℝ ℂ s t : Mat r →ₗ[ℝ] ℂ).toContinuousLinearMap.continuous.comp_continuousOn
        (cf.mono subset_closure))
  have e : (fun x => π (value u x s t)) =ᵐ[ASDSlice.μ] (fun x => π (f x s t)) :=
    ef.mono fun x hx => congrArg (fun m : Mat r => π (m s t)) hx
  have h := joint (p := 5) (f := fun _ : ℝ => fun x => π (f x s t)) (Ω := Ω)
    (by norm_num) (O := O) isOpen_univ (fun _ _ => c) (fun n =>
      (all n).2.lower.congr fun _ _ =>
        sameDistribution (π.comp_memLp (sobolevUnderlying (u s t))) e)
  exact h.comp ((contDiffOn_const (c := (0:ℝ))).prodMk contDiffOn_id)
    (fun _ hx => ⟨trivial,hx⟩)

theorem interior : InteriorRegularity := by
  intro r q inst hq h4 u f cf ef A C W L sa sc sw sl pos eq
  have b := bounded cf ef
  let Reach (p : ℝ≥0) := ∃ h : Fact (1 ≤ (p : ℝ≥0∞)),
    Entries (Reg p 2) (value u)
  have base : Reach q := ⟨inst,fun s t =>
    ⟨scalarBase u s t Complex.reCLM,scalarBase u s t Complex.imCLM⟩⟩
  have step (p t : ℝ≥0) (hp : 2 < p) (hp4 : p < 4) (ht : 2 < t)
      (le : 2*t ≤ criticalExponent 4 p) (a : Reach p) : Reach t := by
    obtain ⟨ip,a⟩ := a
    have ht' : 1 < t := lt_trans (by norm_num) ht
    have it : Fact (1 ≤ (t : ℝ≥0∞)) := ⟨by exact_mod_cast ht'.le⟩
    have hh := doubleHolder t
    let d : ℝ≥0∞ := ((2*t : ℝ≥0) : ℝ≥0∞)
    have dv (j) : Entries (LP d) (value (first u j)) :=
      (matFirst a j).weaken fun _ h =>
        downgrade (ENNReal.coe_le_coe.mpr le) _ (raiseLocal hp hp4 h)
    have td : (t : ℝ≥0∞) ≤ d :=
      ENNReal.coe_le_coe.mpr (by rw [two_mul]; exact le_self_add)
    have src := sourceEntries (lpRules ⊤) (lpRules d) (lpRules t) (downgrade le_top)
      (downgrade td) lpTimes lpTimes lpTimes lpTimes sa sc sw sl b dv
    exact ⟨it,matGain sw pos eq (by rw [ENNReal.coe_toReal]; exact_mod_cast ht')
      (b.weaken (downgrade le_top)) (src.weaken regZero)⟩
  obtain ⟨i5,h5⟩ := reachFive Reach hq h4 base step
  have high : Entries (Reg 5 2) (value u) := by simpa using h5
  have all (n : ℕ) : Entries (Reg 5 (n+2)) (value u) := by
    induction n with
    | zero => exact high
    | succ n ih =>
      have rules := regRules 5 (n+1)
      have times : Times (Reg 5 (n+1)) (Reg 5 (n+1)) (Reg 5 (n+1)) :=
        regTimes (by norm_num)
      have src := sourceEntries rules rules rules (fun _ h => h) (fun _ h => h)
        times times times times sa sc sw sl (ih.weaken (fun _ h => ⟨h.1,h.2.lower⟩)) (matFirst ih)
      exact matGain sw pos eq (by norm_num) (b.weaken (downgrade le_top)) src
  have entry (s t : Fin r) : ContDiffOn ℝ ∞ (fun x => f x s t) Ω := by
    have re := smoothEntry cf ef s t Complex.reCLM (fun n => (all n s t).1)
    have im := smoothEntry cf ef s t Complex.imCLM (fun n => (all n s t).2)
    have h := (Complex.ofRealCLM.contDiff.comp_contDiffOn re).add
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn im).mul (contDiffOn_const (c := Complex.I)))
    exact h.congr fun x _ => (Complex.re_add_im (f x s t)).symm
  let H : (Fin r → Fin r → ℂ) ≃L[ℝ] Mat r :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  exact H.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun s => contDiffOn_pi.mpr (entry s))
end

end GaugeEquation

open private value_add_ae from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDSliceAdjoint

/-- Interior smoothness of the Coulomb representative of a smooth ASD
connection. Only the gauge equation and the relative adjoint condition
are needed once the two input connections are smooth. -/
theorem slicedRegularity : Spec.slicedRegularity := by
  intro M hc r G B g o dim A asd _ q inst hq h4 Z a ha b _ v z hv ab adj u tr
  have e (i j) : value ((a+v) i j) =ᵐ[ASDSlice.μ] localCoefficient (A+b) (Z.patch i) j := by
    filter_upwards [value_add_ae (a i j) (v i j),ha.2 i j,hv i j] with x hx ax vx
    exact hx.trans (congrArg₂ (· + ·) ax vx)
  exact GaugeEquation.onCharts GaugeEquation.interior hc asd hq h4
    (metricSmooth (P := Z) g) (metricPositive (P := Z) g) ha ab.1 e adj tr

end IndexGeometry.GEO12.ASD.Moduli
