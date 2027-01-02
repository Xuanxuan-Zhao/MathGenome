import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.VBundle
import Mathlib.Analysis.Calculus.Deriv.Slope
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MonoAdaptedCells
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MonoFundamentalCycle
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MonoDiskTransport
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Normed.Module.Normalize
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C3_10
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C4_3

open scoped Topology
noncomputable section
namespace IndexGeometry.TOP08.MonoSpec
open JointTopology.Bundles.Stages FirstGroup JointTopology.Homotopy
open P202.Cellular P202Specs.Topology HObCo.Spec HCellularCover HCover.Spec
open C1_5.Spec HCG.Spec C3_10.Spec


/-- Linear injections from the coordinate plane, in column coordinates.
The represented map sends a coefficient tuple c to ∑ i, c i • v i. -/
abbrev Injections (N j : ℕ) :=
  {v : Fin (j+1) → Ambient ℝ N // Function.Injective (Fintype.linearCombination ℝ v)}

/-- Reduction is performed separately on each fibre to read its homotopy
groups. No global moving frame or choice of basis on the base is required. -/
structure Reduction (Y : Type) [TopologicalSpace Y] (N j : ℕ) where
  read : C(Y,Frames N j)
  includeFrame : C(Frames N j,Y)
  retract : Function.LeftInverse read includeFrame
  deform : (ContinuousMap.id Y).Homotopy (includeFrame.comp read)

open InnerProductSpace
def gram : Prop :=
  ∀ N j, ∃ R : Reduction (Injections N j) N j,
    (∀ v, (R.read v).val = gramSchmidtNormed ℝ v.val) ∧
    (∀ x, (R.includeFrame x).val = x.val) ∧
    (∀ t x, R.deform (t,R.includeFrame x) = R.includeFrame x) ∧
    ∀ t v i, (R.deform (t,v)).val i =
      (1 - (t : ℝ)) • v.val i + (t : ℝ) • gramSchmidtNormed ℝ v.val i

/-- Dimension of the first group is r+2. The degree parameter stays integral. -/
def degrees : Prop :=
  ∀ N j r : ℕ, N = j + (r+3) → ∀ x : Frames N j,
    Nonempty (DegreeCoord (r+1) x) ∧
    ∀ d : DegreeCoord (r+1) x, ∀ z : GroupAt (r+1) x,
      ∃ m : ℤ, inclusion (r+1) x (d.symm (Multiplicative.ofAdd 1)) ^ m = z

/-- A relative cellular criterion for a Stiefel fibration. The cochain reads
the attaching maps in the fibres, with transport recorded on every sheet. -/
def cellular : Prop :=
  ∀ (N j r : ℕ), N = j + (r+3) →
  ∀ {X E B : Type} [TopologicalSpace X] [CWStructure X] [ConnectedSpace X]
    [TopologicalSpace E] [TopologicalSpace B] [Generated E] [Generated B]
    (f : C(X,B)) (p : C(E,B)), IsHurewiczFibration.{0,0,0} p →
    (∀ y, Nonempty (Reduction (HTransport.Spec.Fiber p y) N j)) →
    (∀ m, Nonempty (Cell X m) → m ≤ r+3) →
    ∀ (A : Subcomplex X) (b : X),
    ∃ (L : System f p r) (a : Points f p) (_ : CWStructure (Total b))
      (R : Lifted A b) (W : C3_7.Model R (coeff L a))
      (Q : HObChange.Spec.Orientation (r+2)) (e : Ori.{0} (r+3)),
      Result W Q e ∧
      ∀ s₀ : LiftOn f p A.carrier, ∀ s z, Extends s₀ s → Realizes W Q e s z →
      ((∃ g : C(X,E), (∀ x, p (g x) = f x) ∧ (∀ x : A.carrier, g x.val = s₀.map x)) ↔
        ∃ y, W.dual.d (r+2) (r+3) y = z)

/-- For a quotient column with a transverse zero, use the derivative
as source coordinates. This fixes the orientation of the linking sphere. -/
def transverse : Prop :=
  ∀ n (g : Ambient ℝ n → Ambient ℝ n) (L : Ambient ℝ n ≃L[ℝ] Ambient ℝ n),
    (∀ᶠ x in 𝓝 0, ContinuousAt g x) → g 0 = 0 → HasFDerivAt g L.toContinuousLinearMap 0 →
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < δ →
      ∃ u : C(↥(Sphere n), ↥(Sphere n)),
        (∀ x, (u x).val = NormedSpace.normalize (g (L.symm (ρ • x.val)))) ∧
        (ContinuousMap.id _).Homotopic u

open C1_8.Spec
/-- One common mod-two character reads every transverse meridian as one.
The choice of chart on the last-column sphere need not preserve orientation. -/
def meridians : Prop :=
  ∀ N j r : ℕ, N = j + (r+3) →
  ∃ l : ∀ x : Frames N j, Character (r+1) x,
    (∀ x, ∀ d : DegreeCoord (r+1) x, ∀ a,
      (l x (inclusion (r+1) x a)).toAdd = ((d a).toAdd : ZMod 2)) ∧
    ∀ (x : Frames N j) (e : ↥(F drop x) ≃ₜ ↥(Sphere (r+3)))
      (q : CubeMap (r+2) (e (pt drop x))), C2_6.Spec.presentation q →
    ∀ (g : Ambient ℝ (r+3) → Ambient ℝ (r+3))
      (L : Ambient ℝ (r+3) ≃L[ℝ] Ambient ℝ (r+3)),
    (∀ᶠ x in 𝓝 0, ContinuousAt g x) → g 0 = 0 → HasFDerivAt g L.toContinuousLinearMap 0 →
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < δ →
      ∃ (y : Frames N j) (a : CubeMap (r+2) y),
        (∀ z, ∃ v : F drop x, v.val = a.val z ∧
          (e v).val = NormedSpace.normalize (g (L.symm (ρ • (q.val z).val)))) ∧
        Generator (r+1) y (cubeClass a) ∧ (l y (cubeClass a)).toAdd = 1

open JointTopology JointTopology.CellQuotients JointTopology.Incidence
open HObChange.Spec
/-- Evaluation on a finite cellular cycle in the cover, allowing even boundary.
In the second formula the transport conventions are those of IsObstruction. -/
def evaluation : Prop :=
  ∀ {X E B : Type} [TopologicalSpace X] [CWStructure X] [TopologicalSpace E]
    [TopologicalSpace B] {f : C(X,B)} {p : C(E,B)} {r : ℕ} {A : Subcomplex X}
    {b : X} [CWStructure (Total b)] {R : Lifted A b} {L : System f p r}
    {a : Points f p} (W : C3_7.Model R (coeff L a)) (e : Ori.{0} (r+3))
    (χ : M r (a b) →+ ZMod 2) (ι : Type) [Fintype ι]
    (c : ι → HObCo.Spec.RelCell A (r+3)) (g : ι → Pi1 X b),
    let i := fun t => R.label (r+3) (c t,g t)
    let chain := ∑ t, (H (r+3)).map (diskMap R.sub (r+3) (i t)) (e 1)
    let D := LinearMap.range (W.dual.d (r+2) (r+3)).hom
    (∃ w, CellChains.boundary R.sub ℤ ℤ (r+2) chain = w + w) →
    ∃ ev : (W.dual.X (r+3) ⧸ D) →ₗ[ℤ] ZMod 2,
      (∀ z, ev (D.mkQ z) = χ ((W.h (r+3) z).val chain)) ∧
      ∀ (Q : HObChange.Spec.Orientation (r+2)) (s : LiftOn f p (HObCo.Spec.stage A (r+3)))
        (o : Values A b (a b) r (r+3)) (z : W.dual.X (r+3)),
        IsObstruction L Q s o → Reads W _ e z o →
        ev (D.mkQ z) = ∑ t, χ (o (c t)
          ⟨characteristic (Total b) (r+3) (i t).val,R.projects _ (c t) (g t)⟩)

/-- The product of a two-cell sphere and a relative square has a single
top cell and no relative cells one dimension lower for k ≥ 2. -/
def singleCell : Prop :=
  ∀ {X E B : Type} [TopologicalSpace X] [CWStructure X] [ConnectedSpace X] [TopologicalSpace E]
    [TopologicalSpace B] {f : C(X,B)} {p : C(E,B)} {r : ℕ} {A : Subcomplex X}
    {b : X} [CWStructure (Total b)] {R : Lifted A b} {L : System f p r}
    {a : Points f p} (W : C3_7.Model R (coeff L a)) (e : Ori.{0} (r+3))
    (_d : Ori.{0} (r+2)) (c : HObCo.Spec.RelCell A (r+3)),
    (∀ t, t = c) → IsEmpty (HObCo.Spec.RelCell A (r+2)) →
    ∀ (Q : HObChange.Spec.Orientation (r+2)) (s : LiftOn f p (HObCo.Spec.stage A (r+3)))
      (o : Values A b (a b) r (r+3)) (z : W.dual.X (r+3)),
      IsObstruction L Q s o → Reads W _ e z o →
      ((∃ y, W.dual.d (r+2) (r+3) y = z) ↔
        o c ⟨characteristic (Total b) (r+3) (R.label _ (c,1)).val,R.projects _ c 1⟩ = 0)

open scoped unitInterval
def Shape {X : Type} [TopologicalSpace X] [CWStructure X] (A : Subcomplex X) (m : ℕ) :=
  (∀ n, Nonempty (Cell X n) → n ≤ m+1) ∧
  (∃ c : HObCo.Spec.RelCell A (m+1), ∀ t, t = c) ∧ IsEmpty (HObCo.Spec.RelCell A m)

def cylinders : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    ∃ (_ : CWStructure (I × ↥(Sphere (k+1)))) (A : Subcomplex (I × ↥(Sphere (k+1))))
      (_ : CWStructure (I × I × ↥(Sphere (k+1)))) (B : Subcomplex (I × I × ↥(Sphere (k+1)))),
      A.carrier = {x | x.1 = 0 ∨ x.1 = 1} ∧ Shape A k ∧
      B.carrier = {x | x.1 = 0 ∨ x.1 = 1 ∨ x.2 ∈ A.carrier} ∧ Shape B (k+1)

/-- A value comes from the actual attaching sphere after extension over
the lower skeleton. Its basepoint and last-column coordinates may vary. -/
def Value {X E B : Type} [TopologicalSpace X] [CWStructure X]
    [TopologicalSpace E] [TopologicalSpace B] {f : C(X,B)} {p : C(E,B)}
    {N j r : ℕ} (A : Subcomplex X) (s₀ : LiftOn f p A.carrier)
    (x : Frames N j) (z : GroupAt (r+1) x) : Prop :=
  ∃ (b : X) (a : HTransport.Spec.Fiber p (f b)) (L : System f p r)
    (Q : HObChange.Spec.Orientation (r+2)) (s : LiftOn f p (HObCo.Spec.stage A (r+3)))
    (o : Values A b a r (r+3)) (c : HObCo.Spec.RelCell A (r+3)) (l : Sheet b c.val)
    (e : Reduction (HTransport.Spec.Fiber p (f b)) N j) (h : e.read a = x),
    Extends s₀ s ∧ IsObstruction L Q s o ∧
      higherInduced (r+1) (⟨e.read,h⟩ : PointedMap _ _ a x) (o c l).toMul = z

def criterion : Prop :=
  ∀ (N j r : ℕ), N = j + (r+3) →
  ∀ {X E B : Type} [TopologicalSpace X] [CWStructure X] [ConnectedSpace X]
    [TopologicalSpace E] [TopologicalSpace B] [Generated E] [Generated B]
    (f : C(X,B)) (p : C(E,B)), IsHurewiczFibration.{0,0,0} p →
    (∀ y, Nonempty (Reduction (HTransport.Spec.Fiber p y) N j)) →
    ∀ (A : Subcomplex X), Shape A (r+2) → ∀ s₀ : LiftOn f p A.carrier,
    ∃ (x : Frames N j) (z : GroupAt (r+1) x), Value A s₀ x z ∧
      ((∃ g : C(X,E), (∀ u, p (g u) = f u) ∧ (∀ u : A.carrier, g u.val = s₀.map u)) ↔ z = 1)

abbrev Movie (k : ℕ) := I × ↥(Sphere (k+1))
def Ends {k : ℕ} (x : Movie k) := x.1 = 0 ∨ x.1 = 1

def comparison : Prop :=
  ∀ r : ℕ, let k := r+2
  ∀ {E B : Type} [TopologicalSpace E] [TopologicalSpace B] [Generated E] [Generated B]
    (f : C(Movie k,B)) (p : C(E,B)), IsHurewiczFibration.{0,0,0} p →
    (∀ y, Nonempty (Reduction (HTransport.Spec.Fiber p y) (2*k+1) (r+1))) →
    ∀ u v : C(Movie k,E), (∀ t, p (u t) = f t) → (∀ t, p (v t) = f t) →
    (∀ t, Ends t → u t = v t) →
    ∃ (_ : CWStructure (I × Movie k)) (A : Subcomplex (I × Movie k))
      (s : LiftOn (f.comp ContinuousMap.snd) p A.carrier)
      (x : Frames (2*k+1) (r+1)) (z : GroupAt (r+2) x),
      A.carrier = {w | w.1 = 0 ∨ w.1 = 1 ∨ Ends w.2} ∧ Shape A (r+3) ∧
      (∀ w, s.map w = if w.val.1 ≤ (⟨1/2,by constructor <;> norm_num⟩ : I)
        then u w.val.2 else v w.val.2) ∧
      Value A s x z ∧ Nonempty (DegreeCoord (r+2) x) ∧
      (∀ d : DegreeCoord (r+2) x, ∃ m : ℤ,
        inclusion (r+2) x (d.symm (Multiplicative.ofAdd 1)) ^ m = z) ∧
      ((∃ H : C(I × Movie k,E), (∀ t, H (0,t) = u t) ∧ (∀ t, H (1,t) = v t) ∧
        (∀ w, p (H w) = f w.2) ∧ ∀ t, Ends t → ∀ i, H (i,t) = u t) ↔ z = 1)

def endSections : Prop :=
  ∀ r : ℕ, let k := r+2
  ∀ {E B : Type} [TopologicalSpace E] [TopologicalSpace B] [Generated E] [Generated B]
    (f : C(Movie k,B)) (p : C(E,B)), IsHurewiczFibration.{0,0,0} p →
    (∀ y, Nonempty (Reduction (HTransport.Spec.Fiber p y) (2*k) (r+1))) →
    ∀ s₀ : LiftOn f p {t | Ends t},
    ∃ (_ : CWStructure (Movie k)) (A : Subcomplex (Movie k)) (s : LiftOn f p A.carrier)
      (x : Frames (2*k) (r+1)) (z : GroupAt (r+1) x),
      A.carrier = {t | Ends t} ∧ Shape A k ∧ Extends s₀ s ∧ Value A s x z ∧
      ((∃ g : C(Movie k,E), (∀ t, p (g t) = f t) ∧ (∀ t : {t : Movie k // Ends t}, g t.val = s₀.map t)) ↔ z = 1)

open JointTopology.Bundles
/-- Structural hypotheses of the extension criteria for actual locally
trivial bundles of orthonormal frames over paracompact bases. -/
def bundle : Prop :=
  ∀ N j : ℕ, ∀ {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    [Generated E] [Generated B] [ParacompactSpace B] [T2Space B]
    {D : Type} [TopologicalSpace D] [Generated D] (P : OrdinaryBundle D B E),
    Nonempty (Reduction D N j) →
    let p : C(E,B) := ⟨P.proj,P.continuous_proj⟩
    IsHurewiczFibration.{0,0,0} p ∧
    (∀ y, Nonempty (Reduction (HTransport.Spec.Fiber p y) N j))

/-- For odd first dimension and at least two columns, parity of the
last-column degree completely determines the homotopy class. -/
def orderTwo : Prop :=
  ∀ N j r : ℕ, N = j+(r+3) → 0 < j → Odd (r+2) →
  ∀ x : Frames N j, ∃ l : GroupAt (r+1) x ≃* Multiplicative (ZMod 2),
    ∀ d : DegreeCoord (r+1) x, ∀ a,
      (l (inclusion (r+1) x a)).toAdd = ((d a).toAdd : ZMod 2)


/-- The local system is canonically constant in the two odd-middle-
dimension problems. Its coordinates are independent of the fibre chart,
the basepoint transport and the orientation of the generator. -/
def parityCoordinates : Prop :=
  ∀ N j r : ℕ, N = j+(r+3) → 0 < j → Odd (r+2) →
    ∀ {X E B : Type} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace B]
      (f : C(X,B)) (p : C(E,B)),
    (∀ y, Nonempty (Reduction (HTransport.Spec.Fiber p y) N j)) →
    ∃ χ : ∀ (x : X) (a : HTransport.Spec.Fiber p (f x)), M r a ≃+ ZMod 2,
      (∀ (L : System f p r) {x y : X} (γ : PathClass x y) a b z,
        χ y b (L.T γ a b z) = χ x a z) ∧
      ∀ x a (e : Reduction (HTransport.Spec.Fiber p (f x)) N j)
        (d : DegreeCoord (r+1) (e.read a)) (z : M r a) v,
        higherInduced (r+1) (⟨e.read,rfl⟩ : PointedMap _ _ a (e.read a)) z.toMul =
          inclusion (r+1) (e.read a) v →
        χ x a z = ((d v).toAdd : ZMod 2)

/-- The linking sphere in source coordinates given by the inverse
derivative of the quotient column. The normalized prefix P and an
orthogonal trivialization Q of its complement extend across the disk.
Read the class of the original injection, before orthonormalization. -/
def rankDrop : Prop :=
  ∀ N j r : ℕ, N = j+(r+3) → 0 < j → Odd (r+2) →
    ∀ (g : Ambient ℝ (r+3) → Ambient ℝ (r+3))
      (L : Ambient ℝ (r+3) ≃L[ℝ] Ambient ℝ (r+3)),
    (∀ᶠ x in 𝓝 0, ContinuousAt g x) → g 0 = 0 → HasFDerivAt g L.toContinuousLinearMap 0 →
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < δ →
      ∀ (b : C(↥(Sphere (r+3)),Injections N j))
        (P : C(↥(Disk (r+3)),V ℝ N j))
        (Q : ↥(Disk (r+3)) → Ambient ℝ (r+3) →ₗᵢ[ℝ] Ambient ℝ N),
      Continuous (fun z : ↥(Disk (r+3)) × Ambient ℝ (r+3) => Q z.1 z.2) →
      (∀ t v, v ∈ Set.range (Q t) ↔ ∀ i, inner ℝ ((P t).val i) v = 0) →
      (∀ z (i : Fin j), gramSchmidtNormed ℝ (b z).val i.castSucc =
        (P (boundaryInclusion _ z)).val i) →
      (∀ z, gramSchmidt ℝ (b z).val (Fin.last j) =
        Q (boundaryInclusion _ z) (g (L.symm (ρ • z.val)))) →
      ∀ (p : ↥(Sphere (r+3))) (q : CubeMap (r+2) p), C2_6.Spec.presentation q →
        Nonempty (M r (b p) ≃+ ZMod 2) ∧
        ∀ χ : M r (b p) ≃+ ZMod 2,
          χ (Additive.ofMul (cubeClass (cubeMap (⟨b,rfl⟩ : PointedMap _ _ p (b p)) q))) = 1

/-- Compute the class modulo coboundaries from arbitrary contractions of
the attaching spheres. A sphere bounding in the fibre contributes zero. -/
def linkingSum : Prop :=
  ∀ (N j r : ℕ), N = j+(r+3) → 0 < j → Odd (r+2) →
  ∀ {X E B : Type} [TopologicalSpace X] [CWStructure X] [ConnectedSpace X]
    [TopologicalSpace E] [TopologicalSpace B] [Generated E] [Generated B]
    (f : C(X,B)) (p : C(E,B)), IsHurewiczFibration.{0,0,0} p →
    (∀ y, Nonempty (Reduction (HTransport.Spec.Fiber p y) N j)) →
    (∀ m, Nonempty (Cell X m) → m ≤ r+3) →
    ∀ (A : Subcomplex X) (b : X),
    ∃ (L : System f p r) (a : Points f p) (_ : CWStructure (Total b))
      (R : Lifted A b) (W : C3_7.Model R (coeff L a))
      (Q : HObChange.Spec.Orientation (r+2)) (e : Ori.{0} (r+3))
      (χ : ∀ (x : X) (u : HTransport.Spec.Fiber p (f x)), M r u ≃+ ZMod 2),
      Result W Q e ∧
      ∀ (s₀ : LiftOn f p A.carrier) (s : LiftOn f p (HObCo.Spec.stage A (r+3))),
      Extends s₀ s →
      let d := fun c : HObCo.Spec.RelCell A (r+3) => characteristic X (r+3) c.val
      let x := fun c => d c (HObCo.Spec.center _)
      ∀ k : ∀ c, C(↥(Sphere (r+3)),HTransport.Spec.Fiber p (f (x c))),
      (∀ c, Transported (f.comp (d c)) (attaching s c.val) (k c)) →
      let i := fun c => (⟨(k c).comp Q.q,fun z hz => congrArg (k c) ((Q.boundary z).mpr hz)⟩ :
        CubeMap (r+2) (k c Q.pole))
      let v := fun c => χ (x c) (k c Q.pole) (Additive.ofMul (cubeClass (i c)))
      let D := LinearMap.range (W.dual.d (r+2) (r+3)).hom
      ∃ z, Realizes W Q e s z ∧
        ((∃ g : C(X,E), (∀ t, p (g t) = f t) ∧ (∀ t : A.carrier, g t.val = s₀.map t)) ↔
          D.mkQ z = 0) ∧
        (∀ c, (∃ l : C(Disk (r+3),HTransport.Spec.Fiber p (f (x c))),
          ∀ t, l (boundaryInclusion _ t) = k c t) → v c = 0) ∧
        ∀ (ι : Type) [Fintype ι] (c : ι → HObCo.Spec.RelCell A (r+3)) (g : ι → Pi1 X b),
        let chain := ∑ t, (H (r+3)).map
          (diskMap R.sub (r+3) (R.label _ (c t,g t))) (e 1)
        (∃ w, CellChains.boundary R.sub ℤ ℤ (r+2) chain = w + w) →
        ∃ ev : (W.dual.X (r+3) ⧸ D) →ₗ[ℤ] ZMod 2,
          (∀ y, ev (D.mkQ y) = χ b (a b) ((W.h (r+3) y).val chain)) ∧
          ev (D.mkQ z) = ∑ t, v (c t)
/-- Restrict a punctured section in disk coordinates to any concentric
link. U writes a fibre coordinate back into the total space. -/
def shrinkLink : Prop :=
  ∀ {E B Y : Type} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace Y]
    (m : ℕ) (p : C(E,B)) (a : C(Disk m,B)) (s : C(↥(Sphere m),E))
    (U : C(↥(Disk m) × Y,E)) (u : Ambient ℝ m → Y),
    (∀ z y, p (U (z,y)) = a z) →
    ContinuousOn u {v | 0 < ‖v‖ ∧ ‖v‖ ≤ 1} →
    (∀ z, U (boundaryInclusion _ z,u z.val) = s z) →
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
    ∀ k : C(↥(Sphere m),HTransport.Spec.Fiber p (a (HObCo.Spec.center _))),
    (∀ z, HTransport.Spec.val (k z) = U (HObCo.Spec.center _,u (ρ • z.val))) →
    Transported a s k

/-- In a disk chart around a single transverse rank drop, the small link
gives a transported attaching map of value one in every parity coordinate. -/
def puncture : Prop :=
  ∀ N j r : ℕ, N = j+(r+3) → 0 < j → Odd (r+2) →
    ∀ (g : Ambient ℝ (r+3) → Ambient ℝ (r+3))
      (L : Ambient ℝ (r+3) ≃L[ℝ] Ambient ℝ (r+3)),
    (∀ᶠ x in 𝓝 0, ContinuousAt g x) → g 0 = 0 → HasFDerivAt g L.toContinuousLinearMap 0 →
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < δ → ρ ≤ 1 →
      ∀ (b : C(↥(Sphere (r+3)),Injections N j))
        (P : C(↥(Disk (r+3)),V ℝ N j))
        (Q : ↥(Disk (r+3)) → Ambient ℝ (r+3) →ₗᵢ[ℝ] Ambient ℝ N),
      Continuous (fun z : ↥(Disk (r+3)) × Ambient ℝ (r+3) => Q z.1 z.2) →
      (∀ t v, v ∈ Set.range (Q t) ↔ ∀ i, inner ℝ ((P t).val i) v = 0) →
      (∀ z (i : Fin j), gramSchmidtNormed ℝ (b z).val i.castSucc =
        (P (boundaryInclusion _ z)).val i) →
      (∀ z, gramSchmidt ℝ (b z).val (Fin.last j) =
        Q (boundaryInclusion _ z) (g (L.symm (ρ • z.val)))) →
      ∀ {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
        (p : C(E,B)) (a : C(Disk (r+3),B)) (s : C(↥(Sphere (r+3)),E))
        (U : C(↥(Disk (r+3)) × Injections N j,E))
        (e : Injections N j ≃ₜ HTransport.Spec.Fiber p (a (HObCo.Spec.center _)))
        (u : Ambient ℝ (r+3) → Injections N j),
      (∀ z y, p (U (z,y)) = a z) →
      (∀ y, HTransport.Spec.val (e y) = U (HObCo.Spec.center _,y)) →
      ContinuousOn u {v | 0 < ‖v‖ ∧ ‖v‖ ≤ 1} →
      (∀ z, U (boundaryInclusion _ z,u z.val) = s z) →
      (∀ z, b z = u (ρ • z.val)) →
      let k := (⟨e,e.continuous⟩ : C(Injections N j,HTransport.Spec.Fiber p (a (HObCo.Spec.center _)))).comp b
      Transported a s k ∧
      ∀ (O : HObChange.Spec.Orientation (r+2)) (χ : M r (k O.pole) ≃+ ZMod 2),
      let i : CubeMap (r+2) (k O.pole) :=
        ⟨k.comp O.q,fun z hz => congrArg k ((O.boundary z).mpr hz)⟩
      χ (Additive.ofMul (cubeClass i)) = 1

/-- Local expression of a transverse corank-one jet in a source basis
whose last vector generates the kernel at the origin. Transversality says
the derivative restricted to that vector is injective modulo the image,
which has codimension equal to the parameter dimension. No moving
orthogonal frame is specified. -/
def jetLink : Prop :=
  ∀ N j r : ℕ, N = j+(r+3) → 0 < j → Odd (r+2) →
    ∀ (A : Ambient ℝ (r+3) → Fin (j+1) → Ambient ℝ N)
      (L : Ambient ℝ (r+3) →L[ℝ] Ambient ℝ N),
    (∀ᶠ x in 𝓝 0, ContinuousAt A x) →
    LinearIndependent ℝ (Fin.init (A 0)) → A 0 (Fin.last j) = 0 →
    HasFDerivAt (fun x => A x (Fin.last j)) L 0 →
    (∀ v, L v ∈ Submodule.span ℝ (Set.range (Fin.init (A 0))) → v = 0) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < δ →
    ∃ b : C(↥(Sphere (r+3)),Injections N j),
      (∀ z, (b z).val = A (ρ • z.val)) ∧
      ∀ (p : ↥(Sphere (r+3))) (q : CubeMap (r+2) p), C2_6.Spec.presentation q →
        Nonempty (M r (b p) ≃+ ZMod 2) ∧
        ∀ χ : M r (b p) ≃+ ZMod 2,
          χ (Additive.ofMul (cubeClass (cubeMap (⟨b,rfl⟩ : PointedMap _ _ p (b p)) q))) = 1
abbrev Source (j : ℕ) := Fin (j+1) → ℝ
abbrev Operators (N j : ℕ) := Source j →L[ℝ] Ambient ℝ N
abbrev imageSpace {N j : ℕ} (a : Operators N j) := LinearMap.range a.toLinearMap

/-- Surjectivity in the normal space Hom(ker a, coker a) at corank one,
evaluated on any generator of the kernel line. -/
def NormalOnto {N j n : ℕ} (a : Operators N j) (D : Ambient ℝ n →L[ℝ] Operators N j) : Prop :=
  ∀ w, w ≠ 0 → a w = 0 → ∀ y, ∃ v, y - D v w ∈ imageSpace a

/-- The tangent-space sum criterion implies surjectivity in normal coordinates.
Tangent vectors to the rank stratum are velocities of curves in the stratum.
Even curves through other noninjective maps are allowed here. -/
def normalCriterion : Prop :=
  ∀ {N j n : ℕ} (a : Operators N j) (D : Ambient ℝ n →L[ℝ] Operators N j),
    Module.finrank ℝ (imageSpace a) = j →
    (∀ C : Operators N j, ∃ (v : Ambient ℝ n) (γ : ℝ → Operators N j),
      γ 0 = a ∧ HasDerivAt γ (C - D v) 0 ∧
      ∀ᶠ t in 𝓝 0, ¬ Function.Injective (γ t)) →
    NormalOnto a D

def RankTransverse {N j n : ℕ} (A : Ambient ℝ n → Operators N j) : Prop :=
  (∀ᶠ x in 𝓝 0, ContinuousAt A x) ∧ DifferentiableAt ℝ A 0 ∧
  Module.finrank ℝ (imageSpace (A 0)) = j ∧ NormalOnto (A 0) (fderiv ℝ A 0)

def columns {N j : ℕ} (a : Operators N j) (i : Fin (j+1)) := a (Pi.single i 1)

/-- No choice of a kernel vector or of independent columns is required.
The link is given in the original source and target bases. -/
def transverseLink : Prop :=
  ∀ N j r : ℕ, N = j+(r+3) → 0 < j → Odd (r+2) →
    ∀ A : Ambient ℝ (r+3) → Operators N j, RankTransverse A →
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < δ →
      ∀ b : C(↥(Sphere (r+3)),Injections N j),
      (∀ z, (b z).val = columns (A (ρ • z.val))) →
      ∀ (p : ↥(Sphere (r+3))) (q : CubeMap (r+2) p), C2_6.Spec.presentation q →
      cubeClass (cubeMap (⟨b,rfl⟩ : PointedMap _ _ p (b p)) q) ≠ 1

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open MonoCells (Adapted SmoothCenter Eucl Holes Relative)
open MonoCells.CycleSpec

section Geometric
variable {X B E F : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {N j n r : ℕ} {f : C(X,B)} {p : C(E,B)} {P : Set X}

/-- A local family of matrices for the section in any C¹ parameter chart
of the embedded manifold. Its value at the omitted point has corank one.
The chart and this test are independent of a CW decomposition. -/
def DropAt (n : ℕ) (embed : X → F) (u : LiftOn f p Pᶜ)
    (x : X) (c : LocalChart p (Injections N j)) : Prop :=
  ∃ (d : OpenPartialHomeomorph X (Eucl n)) (A : Eucl n → Operators N j),
    x ∈ d.source ∧ d x = 0 ∧ ContDiffAt ℝ 1 (embed ∘ d.symm) 0 ∧
    Function.Injective (fderiv ℝ (embed ∘ d.symm) 0) ∧ RankTransverse A ∧
    ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ Pᶜ, ∀ h : p (u.map ⟨y,hy⟩) ∈ c.baseSet,
      (c.trivialization ⟨u.map ⟨y,hy⟩,h⟩).2.val = columns (A (d y))

/-- The actual small sphere of a punctured section, read in the fibre
over the disk centre by keeping the local fibre coordinates fixed. -/
def SmallLink (u : LiftOn f p Pᶜ) (a : C(Disk n,X))
    (c : LocalChart p (Injections N j)) (ρ : ℝ)
    (k : C(↥(Sphere n),HTransport.Spec.Fiber p (f (a (HObCo.Spec.center n))))) : Prop :=
  ∃ (e : Injections N j ≃ₜ HTransport.Spec.Fiber p (f (a (HObCo.Spec.center n))))
    (h : f (a (HObCo.Spec.center n)) ∈ c.baseSet) (b : C(↥(Sphere n),Injections N j)),
    (∀ y, HTransport.Spec.val (e y) =
      (c.trivialization.symm (⟨f (a (HObCo.Spec.center n)),h⟩,y)).val) ∧
    (∀ z, k z = e (b z)) ∧
    ∀ z, ∃ (t : Disk n) (ht : a t ∈ Pᶜ) (hc : p (u.map ⟨a t,ht⟩) ∈ c.baseSet),
      t.val = ρ • z.val ∧ b z = (c.trivialization ⟨u.map ⟨a t,ht⟩,hc⟩).2

abbrev Parities (r : ℕ) (f : C(X,B)) (p : C(E,B)) :=
  ∀ (x : X) (y : HTransport.Spec.Fiber p (f x)), M r y ≃+ ZMod 2

def bit (Q : HObChange.Spec.Orientation (r+2)) (χ : Parities r f p) (x : X)
    (k : C(↥(Sphere (r+3)),HTransport.Spec.Fiber p (f x))) : ZMod 2 :=
  let i : CubeMap (r+2) (k Q.pole) :=
    ⟨k.comp Q.q,fun z hz => congrArg k ((Q.boundary z).mpr hz)⟩
  χ x (k Q.pole) (Additive.ofMul (cubeClass i))

def smallIndex : Prop :=
  ∀ N j r : ℕ, N = j+(r+3) → 0 < j → Odd (r+2) →
  ∀ {X B E F : Type} [TopologicalSpace X] [CWStructure X]
    [TopologicalSpace B] [TopologicalSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {f : C(X,B)} {p : C(E,B)} {P : Set X}
    (embed : X → F) (u : LiftOn f p Pᶜ)
    {A : Subcomplex X} (i : Relative A (r+3)), SmoothCenter (r+2) A embed i →
    let a := characteristic X (r+3) i.val
    let x := a (HObCo.Spec.center _)
    ∀ c : LocalChart p (Injections N j), DropAt (r+3) embed u x c →
      ∃ δ : ℝ, 0 < δ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < δ →
        ∀ k, SmallLink u a c ρ k →
        ∀ Q (χ : Parities r f p), bit Q χ x k = 1

/-- A lift on the prescribed boundary has a section extension. -/
def Fills {U : Set X} (s₀ : LiftOn f p U) : Prop :=
  ∃ g : C(X,E), (∀ y, p (g y) = f y) ∧ (∀ y : U, g y.val = s₀.map y)

/-- Evaluate at arbitrarily small radii, independently prescribed at each
puncture. The chart used to test a transverse jet is also used to read the link. -/
def LinkFormula (N j : ℕ) (embed : X → F) [CWStructure X] {A : Subcomplex X}
    [Fintype P] (mark : P ↪ Relative A (r+3)) (s : LiftOn f p (HObCo.Spec.stage A (r+3)))
    (u : LiftOn f p Pᶜ) (Q : HObChange.Spec.Orientation (r+2)) (χ : Parities r f p)
    (value : ZMod 2) : Prop :=
  let d := fun x : P => characteristic X (r+3) (mark x).val
  let y := fun x => d x (HObCo.Spec.center _)
  ∀ c : P → LocalChart p (Injections N j), (∀ x, f x.val ∈ (c x).baseSet) →
  ∃ δ : P → ℝ, (∀ x, 0 < δ x) ∧
    ∀ ρ : P → ℝ, (∀ x, 0 < ρ x ∧ ρ x < δ x) →
    ∃ k : ∀ x, C(↥(Sphere (r+3)),HTransport.Spec.Fiber p (f (y x))),
      (∀ x, SmallLink u (d x) (c x) (ρ x) (k x) ∧
        Transported (f.comp (d x)) (attaching s (mark x).val) (k x) ∧
        (DropAt (r+3) embed u x.val (c x) → bit Q χ (y x) (k x) = 1)) ∧
      value = ∑ x, bit Q χ (y x) (k x)

end Geometric
open CategoryTheory P202Specs.CellularChains P202Specs.RelativeSingularChains P202Specs.LocalOrientation
open JointTopology.CellQuotients JointTopology.CellChains
section Top
variable {X B E F : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {N j r : ℕ} {f : C(X,B)} {p : C(E,B)} {P : Set X}

def injectionBundle : Prop :=
  ∀ (N j : ℕ) {B E : Type} [TopologicalSpace B] [TopologicalSpace E]
    [FirstCountableTopology B] [ParacompactSpace B] [T2Space B]
    (V : OrdinaryBundle (Injections N j) B E),
    let p : C(E,B) := ⟨V.proj,V.continuous_proj⟩
    ∃ _ : Generated E, IsHurewiczFibration.{0,0,0} p ∧
    ∀ y, Nonempty (Reduction (HTransport.Spec.Fiber p y) N j)

variable [CWStructure X] {A : Subcomplex X} {b : X} [CWStructure (Total b)]

/-- Reduction of the very chain used for evaluation to the top layer of
the mod-two relative fundamental class. It is specified on every lifted
disk generator. The class generates local homology at all interior points. -/
def FundamentalLift {k : ℕ} (h : Adapted k A) (R : Lifted A b) (e : Ori.{0} (k+1)) : Prop :=
  let F₂ := homol (ZMod 2) (k+1)
  ∃ (o : ZMod 2 ≃ₗ[ZMod 2] F₂.obj (referenceDiskPair.{0} (k+1)))
    (u : F₂.obj (stagePair A (k+2)))
    (π : C3_7.C R (k+1) →ₗ[ℤ] group A (ZMod 2) (ZMod 2) (k+1)),
    (∀ c g, π ((homol ℤ (k+1)).map (diskMap R.sub (k+1) (R.label _ (c,g))) (e 1)) =
      F₂.map (diskMap A (k+1) c) (o 1)) ∧
    π (liftedSum h R e) = F₂.map (MonoCells.CycleSpec.project A (k+1)) u ∧
    ∀ (x : X) (hx : x ∉ A.carrier), IsGenerator (ZMod 2)
      (F₂.map (toUnion A (k+2) ≫ pointRestriction A x hx) u)

variable {R : Lifted A b} {L : System f p r} {a : Points f p}

abbrev coboundaries (W : C3_7.Model R (coeff L a)) :=
  LinearMap.range (W.dual.d (r+2) (r+3)).hom

/-- For arbitrary prescribed data, a single obstruction modulo cellular
coboundaries. For a given partial lift off the marked points it is
computed by summing their links. -/
def ObstructionAt (N j : ℕ) (embed : X → F) [Fintype P]
    (mark : P ↪ Relative A (r+3)) (W : C3_7.Model R (coeff L a))
    (Q : HObChange.Spec.Orientation (r+2)) (e : Ori.{0} (r+3))
    (χ : Parities r f p) (ev : (W.dual.X (r+3) ⧸ coboundaries W) →ₗ[ℤ] ZMod 2)
    {U : Set X} (s₀ : LiftOn f p U) : Prop :=
  ∃ ω : W.dual.X (r+3) ⧸ coboundaries W,
    (∃ s : LiftOn f p (HObCo.Spec.stage A (r+3)), Extends s₀ s) ∧
    (∀ s z, Extends s₀ s → Realizes W Q e s z → (coboundaries W).mkQ z = ω) ∧
    (Fills s₀ ↔ ω = 0) ∧ (Fills s₀ ↔ ev ω = 0) ∧
    ∀ u : LiftOn f p Pᶜ, Extends s₀ u →
      (∃ s : LiftOn f p (HObCo.Spec.stage A (r+3)),
        Extends s₀ s ∧ Extends s u ∧ LinkFormula N j embed mark s u Q χ (ev ω)) ∧
      ((∀ x : P, ∃ c : LocalChart p (Injections N j),
          f x.val ∈ c.baseSet ∧ DropAt (r+3) embed u x.val c) →
        ev ω = (Fintype.card P : ZMod 2) ∧ (Fills s₀ ↔ Even (Fintype.card P)))
end Top

/-- A single adapted presentation works for all monomorphism bundles,
maps into the base and prescribed boundary data. -/
def OnPair {X F : Type} [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (N j r : ℕ) (embed : X → F) (U : Set X) : Prop :=
  ∀ (P : Set X) (fin : P.Finite), Disjoint P U →
  letI := fin.fintype
  ∃ (_ : CWStructure X) (A : Subcomplex X) (h : Adapted (r+2) A)
    (mark : P ↪ Relative A (r+3)),
    A.carrier = U ∧
    (∀ x, characteristic X (r+3) (mark x).val (HObCo.Spec.center _) = x.val) ∧
    (∀ x, SmoothCenter (r+2) A embed (mark x)) ∧
    ∀ {B E : Type} [TopologicalSpace B] [TopologicalSpace E]
      [FirstCountableTopology B] [ParacompactSpace B] [T2Space B]
      (V : OrdinaryBundle (Injections N j) B E) (f : C(X,B)),
      let p : C(E,B) := ⟨V.proj,V.continuous_proj⟩
      ∀ b : X, ∃ (L : System f p r) (a : Points f p) (_ : CWStructure (Total b))
        (R : Lifted A b) (W : C3_7.Model R (coeff L a))
        (Q : HObChange.Spec.Orientation (r+2)) (e : Ori.{0} (r+3))
        (χ : Parities r f p) (ev : (W.dual.X (r+3) ⧸ coboundaries W) →ₗ[ℤ] ZMod 2),
        Result W Q e ∧ FundamentalLift h R e ∧
        (∀ {x y : X} (γ : PathClass x y) t w z, χ y w (L.T γ t w z) = χ x t z) ∧
        (∀ z, ev ((coboundaries W).mkQ z) = χ b (a b) ((W.h (r+3) z).val (liftedSum h R e))) ∧
        Function.Bijective ev ∧
        ∀ s₀ : LiftOn f p U, ObstructionAt N j embed mark W Q e χ ev s₀

def cylinderObstruction : Prop :=
  ∀ r : ℕ, let k := r+2
  3 ≤ k → Odd k →
    OnPair (2*k) (r+1) r (fun x : Movie k => ((x.1 : ℝ), x.2.val)) {x | Ends x}

def sphereObstruction : Prop :=
  ∀ r : ℕ, let k := r+2
  3 ≤ k → Odd k → ∀ m : ℕ,
    ∃ (H : Holes k m) (e : (Fin m × ↥(Sphere (k+1))) ≃ₜ H.rim),
      (∀ i u, dist (e (i,u)).val.val (H.pole i) = H.radius i) ∧
      OnPair (2*k+1) k r (fun x : H.domain => x.val.val) H.rim

section HomBundle
open Bundle
variable {B : Type} [TopologicalSpace B] (D W : JointTopology.VBundle ℝ B)

abbrev HomTotal := Bundle.TotalSpace (D.F →L[ℝ] W.F) (fun x => D.E x →L[ℝ] W.E x)

/-- The subspace of the usual Hom bundle over the common base. -/
abbrev MonoTotal := {q : HomTotal D W // Function.Injective (q.2 : D.E q.1 →L[ℝ] W.E q.1)}

def projection : C(MonoTotal D W,B) :=
  ⟨fun q => q.val.1,(FiberBundle.continuous_proj (D.F →L[ℝ] W.F) (fun x => D.E x →L[ℝ] W.E x)).comp
    continuous_subtype_val⟩

def localOperator {N j : ℕ} (u : D.F ≃L[ℝ] Source j) (v : W.F ≃L[ℝ] Ambient ℝ N)
    (x : B) (q : HomTotal D W) : Operators N j :=
  u.arrowCongr v (ContinuousLinearMap.inCoordinates D.F D.E W.F W.E x q.1 x q.1 q.2)

/-- In the source and target frames the bundle chart reads exactly the
columns of the represented operator. This includes pullback bundles. -/
def monomorphisms : Prop :=
  ∀ {B : Type} [TopologicalSpace B] (D W : JointTopology.VBundle ℝ B) (N j : ℕ),
    D.rank = j+1 → W.rank = N →
    ∃ (V : OrdinaryBundle (Injections N j) B (MonoTotal D W))
      (u : D.F ≃L[ℝ] Source j) (v : W.F ≃L[ℝ] Ambient ℝ N),
      (⟨V.proj,V.continuous_proj⟩ : C(MonoTotal D W,B)) = projection D W ∧
      ∀ x, ∃ c : LocalChart (projection D W) (Injections N j),
        x ∈ c.baseSet ∧ ∀ q, (c.trivialization q).2.val =
          columns (localOperator D W u v x q.val.val)
end HomBundle

/-- The comparison of two actual monomorphisms over the movie. -/
def movieComparison : Prop :=
  ∀ r : ℕ, let k := r+2
  ∀ D W : JointTopology.VBundle ℝ (Movie k), D.rank = k → W.rank = 2*k+1 →
  let p := projection D W
  ∀ u v : C(Movie k,MonoTotal D W), (∀ t, p (u t) = t) → (∀ t, p (v t) = t) →
  (∀ t, Ends t → u t = v t) →
    ∃ (_ : CWStructure (I × Movie k)) (A : Subcomplex (I × Movie k))
      (s : LiftOn (ContinuousMap.snd : C(I × Movie k,Movie k)) p A.carrier)
      (x : Frames (2*k+1) (r+1)) (z : GroupAt (r+2) x),
      A.carrier = {w | w.1 = 0 ∨ w.1 = 1 ∨ Ends w.2} ∧ Shape A (r+3) ∧
      (∀ w, s.map w = if w.val.1 ≤ (⟨1/2,by constructor <;> norm_num⟩ : I)
        then u w.val.2 else v w.val.2) ∧
      Value A s x z ∧ Nonempty (DegreeCoord (r+2) x) ∧
      (∀ d : DegreeCoord (r+2) x, ∃ m : ℤ,
        inclusion (r+2) x (d.symm (Multiplicative.ofAdd 1)) ^ m = z) ∧
      ((∃ H : C(I × Movie k,MonoTotal D W), (∀ t, H (0,t) = u t) ∧ (∀ t, H (1,t) = v t) ∧
        (∀ w, p (H w) = w.2) ∧ ∀ t, Ends t → ∀ i, H (i,t) = u t) ↔ z = 1)

/-- In the presence of a partial differential transverse to the corank-one
stratum, extension of the given boundary monomorphism is equivalent to
evenness of the number of defects. -/
def CountCriterion {X F : Type} [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (N j n : ℕ) (embed : X → F) (U : Set X) : Prop :=
  ∀ D W : JointTopology.VBundle ℝ X, D.rank = j+1 → W.rank = N →
  ∀ P : Set X, P.Finite → Disjoint P U →
    let p := projection D W
    ∀ (s₀ : LiftOn (ContinuousMap.id X) p U) (u : LiftOn (ContinuousMap.id X) p Pᶜ),
      Extends s₀ u →
      (∀ x : P, ∃ c : LocalChart p (Injections N j),
        x.val ∈ c.baseSet ∧ DropAt n embed u x.val c) →
      (Fills s₀ ↔ Even P.ncard)

def transverseParity : Prop :=
  ∀ r : ℕ, let k := r+2
  3 ≤ k → Odd k →
    CountCriterion (2*k) (r+1) (k+1) (fun x : Movie k => ((x.1 : ℝ),x.2.val)) {x | Ends x} ∧
    ∀ m : ℕ, ∃ (H : Holes k m) (e : (Fin m × ↥(Sphere (k+1))) ≃ₜ H.rim),
      (∀ i u, dist (e (i,u)).val.val (H.pole i) = H.radius i) ∧
      CountCriterion (2*k+1) k (k+1) (fun x : H.domain => x.val.val) H.rim
end IndexGeometry.TOP08.MonoSpec
