import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result4_1
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open JointTopology JointTopology.Bundles
namespace IndexGeometry.TOP08.Duality
open NormalSpec NormalMapSpec
set_option maxHeartbeats 1600000

/- Ordered splitting coordinates. D = T + N and E = A + S are trivial.
The orientation of S is the one for which A followed by S gives E.
In these coordinates no transposition is needed in the comparison. -/
variable (T N A S : Type) [AddCommGroup T] [Module ℝ T]
  [AddCommGroup N] [Module ℝ N] [AddCommGroup A] [Module ℝ A]
  [AddCommGroup S] [Module ℝ S]

def dual (g : N ≃ₗ[ℝ] A) : (T × A × S) ≃ₗ[ℝ] ((T × N) × S) :=
  ((LinearEquiv.refl ℝ T).prodCongr (g.symm.prodCongr (LinearEquiv.refl ℝ S))).trans
    (LinearEquiv.prodAssoc ℝ T N S).symm

abbrev Triple (U : Type) := U × U × U
abbrev Motion := ∀ (U : Type) [AddCommGroup U] [Module ℝ U],
  Time → Triple U ≃ₗ[ℝ] Triple U

/-- Naturality even for noninvertible maps allows testing continuity in any
ambient embedding of a varying subbundle, including on a collar. -/
def Cycle (R : Motion) : Prop :=
  (∀ (U : Type) [AddCommGroup U] [Module ℝ U] (x y z : U),
    R U 0 (x,y,z) = (x,y,z) ∧ R U 1 (x,y,z) = (y,z,x)) ∧
  (∀ (U W : Type) [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    (L : U →ₗ[ℝ] W) (t : Time) (x y z : U),
    let p := R U t (x,y,z)
    R W t (L x,L y,L z) = (L p.1,L p.2.1,L p.2.2)) ∧
  ∀ (U : Type) [AddCommGroup U] [Module ℝ U] [TopologicalSpace U]
    [IsTopologicalAddGroup U] [ContinuousSMul ℝ U],
    Continuous (fun p : Time × Triple U => R U p.1 p.2) ∧
    Continuous (fun p : Time × Triple U => (R U p.1).symm p.2)

/-- Apply the same rule a second time with complementary blocks N and A.
The second trivial source block is (T + N) + S + A, the second trivial
target block is N + T + (A + S). The final comparison identifies them
by their ordered D and E coordinates. -/
def Recovery (R : Motion) (g : N ≃ₗ[ℝ] A) : Prop :=
  ∃ H : Time → (N × ((T × N) × S) × A) ≃ₗ[ℝ] ((N × T × A × S) × A),
    H 0 = dual N (T × A × S) ((T × N) × S) A (dual T N A S g) ∧
    (∀ n t m s a, H 1 (n,((t,m),s),a) = ((m,t,a,s),g n)) ∧
    ∀ u n t m s a,
      let p := R N u (n,m,g.symm a)
      H u (n,((t,m),s),a) = ((p.1,t,g p.2.1,s),g p.2.2)

def inversionType : Prop :=
  ∃ R : Motion, Cycle R ∧
    ∀ (T N A S : Type) [AddCommGroup T] [Module ℝ T]
      [AddCommGroup N] [Module ℝ N] [AddCommGroup A] [Module ℝ A]
      [AddCommGroup S] [Module ℝ S] (g : N ≃ₗ[ℝ] A), Recovery T N A S R g

variable {X : TopCat.{0}} {n : ℕ}

/-- The kernel of the retraction carries the complementary orientation.
Retain the full trivialization, so even at rank zero no frame sign is lost. -/
structure ComplementFrame (B : PlaneBundle ℝ X) where
  d : ℕ
  i : ∀ x, B.Fiber x →ₗ[ℝ] V d
  r : ∀ x, V d →ₗ[ℝ] B.Fiber x
  ci : Continuous fun p : B.Total => i (B.proj p) (B.vector p)
  cr : Continuous fun p : X × V d => B.point p.1 (r p.1 p.2)
  split : ∀ x v, r x (i x v) = v
  bundle : Projection.Subbundle (VBundle.trivial ℝ X d) (fun x => LinearMap.ker (r x))
  trivial : ∀ x, ∃ e : (B.Fiber x × LinearMap.ker (r x)) ≃ₗ[ℝ] V d,
    ∀ a s, e (a,s) = i x a + s.val

def complementsType : Prop :=
  (∀ (X : TopCat.{0}) [T2Space X] [CompactSpace X] (B : Oriented X) (j : ℕ),
    Nonempty (ComplementFrame (stabilized B j))) ∧ Transport.comparisonType.{0}

variable {B C : Oriented X}

/-- S is written last on both sides and is carried by the identity.
The first factor of this formula is the entire moving part. -/
def Ends (P : Representative n B) : Prop :=
  ∀ x, ∃ e : (Tangent P.M x × (stabilized B P.b.extra).Fiber (P.f x)) ≃ₗ[ℝ]
    V P.b.ambient, ∀ t a,
      e (t,a) = derivative P.M P.b.emb x t + ((P.b.iso x).symm a).val

def Interior (W : Trace n B) : Prop :=
  ∀ w, ∃ e : (W.tangent w × (stabilized B W.j).Fiber (W.label w)) ≃ₗ[ℝ]
    Ambient W.d, ∀ t a, e (t,a) = t.val + W.lift w a

/-- Evaluate the moving block on the prescribed end transport, with
height tangent first. The same extra coordinates pass through unchanged. -/
def Boundary {W : Trace n B} {P : Representative n C} {b : ℝ} (c : Collar W P b) : Prop :=
  ∀ h ∈ Set.Icc (0 : ℝ) 1, |h-b| < c.width → ∀ x : P.M,
    ∃ w : W.W, w.val = (h,resize c.spatial (Fin.append (P.b.emb x) (0 : V c.pad))) ∧
      W.label w = P.f x ∧
      ∀ (v : C.bundle.Fiber (P.f x)) (a : V P.b.extra) (z : V c.pad),
        ∃ u : (stabilized B W.j).Fiber (W.label w),
          HEq u (c.transport.iso.inv.linear (P.f x)
            (block C c.transport.right (P.f x) (v,resize c.endStage (Fin.append a z)))) ∧
          ∀ (l : ℝ) (t : Tangent P.M x),
            let y := derivative P.M P.b.emb x t
            let q := (l,resize c.spatial (Fin.append y (0 : V c.pad)))
            q ∈ W.tangent w ∧
            q + W.lift w u = (l,resize c.spatial (Fin.append
              (y + ((P.b.iso x).symm (block C P.b.extra (P.f x) (v,a))).val) z))

def geometricType : Prop :=
  (∀ {X : TopCat.{0}} {n : ℕ} {B : Oriented X} (P : Representative n B), Ends P) ∧
  (∀ {X : TopCat.{0}} {n : ℕ} {B : Oriented X} (W : Trace n B), Interior W) ∧
  ∀ {X : TopCat.{0}} {n : ℕ} {B C : Oriented X} {W : Trace n B}
    {P : Representative n C} {b : ℝ} (c : Collar W P b), Boundary c

end IndexGeometry.TOP08.Duality

namespace IndexGeometry.TOP08.Duality
open NormalSpec NormalMapSpec

def choicesType : Prop :=
  ∀ {X : TopCat.{0}} {B : PlaneBundle ℝ X} (c k : ComplementFrame B),
  ∃ H : Time → X → (V c.d × V k.d) ≃ₗ[ℝ] (V c.d × V k.d),
    Continuous (fun p : Time × X × V c.d × V k.d => H p.1 p.2.1 p.2.2) ∧
    Continuous (fun p : Time × X × V c.d × V k.d => (H p.1 p.2.1).symm p.2.2) ∧
    (∀ x v, H 0 x v = v) ∧
    (∀ x a, H 1 x (c.i x a,0) = (0,k.i x a)) ∧
    ∀ x v, k.r x (H 1 x v).2 = c.r x v.1

/-- Continuity in the splitting coordinates and the orientation test on
the entire non-identity block, before appending the complementary frame. -/
def familiesType : Prop :=
  (∀ {X : TopCat.{0}} {n : ℕ} {B : Oriented X} (P : Representative n B),
    (∀ (Y : Type) [TopologicalSpace Y] (p : Y → P.M) (v : ∀ y, Tangent P.M (p y))
      (a : ∀ y, (stabilized B P.b.extra).Fiber (P.f (p y))),
      Continuous (fun y => (⟨p y,v y⟩ :
        TangentBundle P.M.model P.M)) →
      Continuous (fun y => ((stabilized B P.b.extra).pullback P.f).point (p y) (a y)) →
      Continuous (fun y => derivative P.M P.b.emb (p y) (v y) +
        ((P.b.iso (p y)).symm (a y)).val)) ∧
    ∀ x (b : Frame P.M x),
      let c := ((blockFrame B P.b.extra (P.f x)).map (P.b.iso x).symm).reindex finSumFinEquiv
      let columns := Fin.append (fun i => derivative P.M P.b.emb x (b i)) (fun j => (c j).val)
      let m : Square P.b.ambient := fun i j => columns (Fin.cast (P.b.size x) j) i
      P.o.sign x b * chartSign B (P.f x) = polarity m.det) ∧
  ∀ {X : TopCat.{0}} {n : ℕ} {B : Oriented X} (W : Trace n B),
    ∀ (Y : Type) [TopologicalSpace Y] (p : Y → W.W) (v : ∀ y, W.tangent (p y))
      (a : ∀ y, (stabilized B W.j).Fiber (W.label (p y))),
      Continuous (fun y => (v y).val) →
      Continuous (fun y => ((stabilized B W.j).pullback W.label).point (p y) (a y)) →
      Continuous (fun y => (v y).val + W.lift (p y) (a y))

end IndexGeometry.TOP08.Duality

namespace IndexGeometry.TOP08.Duality
open NormalSpec NormalMapSpec

/-- Stable isomorphism in the two ordered trivializations. The source's
last two blocks are one trivial bundle by c.trivial. -/
def comparisonType : Prop :=
  (∀ {X : TopCat.{0}} {n : ℕ} {B : Oriented X} (P : Representative n B)
    (c : ComplementFrame (stabilized B P.b.extra)) (x : P.M),
    let S := LinearMap.ker (c.r (P.f x))
    ∃ e : (Tangent P.M x × V c.d) ≃ₗ[ℝ] (V P.b.ambient × S),
      ∀ t a (s : S), e (t,c.i (P.f x) a + s.val) =
        (derivative P.M P.b.emb x t + ((P.b.iso x).symm a).val,s)) ∧
  ∀ (T N A S : Type) [AddCommGroup T] [Module ℝ T]
    [AddCommGroup N] [Module ℝ N] [AddCommGroup A] [Module ℝ A]
    [AddCommGroup S] [Module ℝ S] (g : N ≃ₗ[ℝ] A) (j : ℕ) (t : T) (a : A)
    (v : V j) (s : S),
    let p := dual T N A S g (t,a,s)
    dual T (N × V j) (A × V j) S (g.prodCongr (LinearEquiv.refl ℝ (V j))) (t,(a,v),s) =
      ((p.1.1,(p.1.2,v)),p.2)
end IndexGeometry.TOP08.Duality

namespace IndexGeometry.TOP08.Duality
open NormalSpec NormalMapSpec

/-- Start with a tangential comparison, with any trivial summands already
absorbed into the target stage and the extra source coordinates. Use the
complement-first orientation here (normal followed by tangential on the
target), so no odd target block has to move past the stabilizer. The
domain is written in split coordinates for the trivial bundle c.trivial.
The ambient output uses the original tangent-first order. -/
def reverseType : Prop :=
  ∀ {X : TopCat.{0}} (M : Manifold) [CompactSpace M] (f : C(M,X))
    (d : ℕ) (u : M → V d), Embedded M u →
    ∀ (B : Oriented X) (j k : ℕ) (c : ComplementFrame (stabilized B j))
      (g : ∀ x : M, (Tangent M x × V k) ≃ₗ[ℝ] (stabilized B j).Fiber (f x)),
      (∀ (Y : Type) [TopologicalSpace Y] (p : Y → M)
        (a : ∀ y, (stabilized B j).Fiber (f (p y))),
        Continuous (fun y => ((stabilized B j).pullback f).point (p y) (a y)) →
        Continuous (fun y => (⟨p y,((g (p y)).symm (a y)).1⟩ : TangentBundle M.model M)) ∧
        Continuous (fun y => ((g (p y)).symm (a y)).2)) →
      ∃ e : ∀ x : M, (normal M u x × V c.d) ≃ₗ[ℝ]
          ((V d × V k) × LinearMap.ker (c.r (f x))),
        (∀ x n a (s : LinearMap.ker (c.r (f x))),
          e x (n,c.i (f x) a + s.val) =
            ((derivative M u x ((g x).symm a).1 + n.val,((g x).symm a).2),s)) ∧
        ∀ (Y : Type) [TopologicalSpace Y] (p : Y → M) (n : ∀ y, normal M u (p y))
          (v : Y → V c.d), Continuous p → Continuous (fun y => (n y).val) → Continuous v →
          Continuous (fun y => ((e (p y) (n y,v y)).1,(e (p y) (n y,v y)).2.val))

/-- Joint continuity of the forward stable isomorphism in unsplit
trivial coordinates, with the complementary fiber in its ambient space. -/
def forwardType : Prop :=
  ∀ {X : TopCat.{0}} {n : ℕ} {B : Oriented X} (P : Representative n B)
    (c : ComplementFrame (stabilized B P.b.extra)),
    ∃ e : ∀ x : P.M, (Tangent P.M x × V c.d) ≃ₗ[ℝ]
        (V P.b.ambient × LinearMap.ker (c.r (P.f x))),
      (∀ x t a (s : LinearMap.ker (c.r (P.f x))),
        e x (t,c.i (P.f x) a + s.val) =
          (derivative P.M P.b.emb x t + ((P.b.iso x).symm a).val,s)) ∧
      ∀ (Y : Type) [TopologicalSpace Y] (p : Y → P.M) (t : ∀ y, Tangent P.M (p y))
        (v : Y → V c.d), Continuous p →
        Continuous (fun y => (⟨p y,t y⟩ : TangentBundle P.M.model P.M)) → Continuous v →
        Continuous (fun y => ((e (p y) (t y,v y)).1,(e (p y) (t y,v y)).2.val))
end IndexGeometry.TOP08.Duality

namespace IndexGeometry.TOP08.Duality
open NormalSpec NormalMapSpec

/- Wall coordinates (paper 15502–10). D and E are ordered trivial
blocks. L splits the ambient, G trivializes tangent plus target.
Unlike a normal-form trivialization, G need not agree with L on T.
A can itself include any trivial summands. -/
abbrev Spin := ∀ (U : Type) [AddCommGroup U] [Module ℝ U],
  Time → (U × U) ≃ₗ[ℝ] U × U

def Rotation (R : Spin) : Prop :=
  (∀ (U : Type) [AddCommGroup U] [Module ℝ U] (x y : U),
    R U 0 (x,y) = (x,y) ∧ R U 1 (x,y) = (y,-x)) ∧
  (∀ (U W : Type) [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    (f : U →ₗ[ℝ] W) (r : Time) (x y : U),
    R W r (f x,f y) = (f (R U r (x,y)).1,f (R U r (x,y)).2)) ∧
  ∀ (U : Type) [AddCommGroup U] [Module ℝ U] [TopologicalSpace U]
    [IsTopologicalAddGroup U] [ContinuousSMul ℝ U],
    Continuous (fun p : Time × U × U => R U p.1 p.2) ∧
    Continuous (fun p : Time × U × U => (R U p.1).symm p.2)

section
variable {T N A D E : Type} [AddCommGroup T] [Module ℝ T]
  [AddCommGroup N] [Module ℝ N] [AddCommGroup A] [Module ℝ A]
  [AddCommGroup D] [Module ℝ D] [AddCommGroup E] [Module ℝ E]

/-- The normal comparison is given in the lift direction as in Trace.
Orientation test by adjoining the same tangent on the left: the resulting
comparison is joined to G plus identity in ordered E,D coordinates.
The final signed interchange D,E → E,D has sign (-1)^(d*e+d).
Use equal parity trivial stages, obtainable by padding G on the right. -/
def Exchange (R : Spin) (L : (T × N) ≃ₗ[ℝ] D) (G : (T × A) ≃ₗ[ℝ] E) : Prop :=
  ∃ b : (A × D) ≃ₗ[ℝ] N × E,
    (∀ a u n, b (a,L (u,n)) = (-n,G (u,a))) ∧
    (∀ n u a, b.symm (n,G (u,a)) = (a,L (u,-n))) ∧
    ∃ H : Time → (T × A × D) ≃ₗ[ℝ] E × D,
      (∀ t a d, H 0 (t,a,d) = ((b (a,d)).2,-L (t,(b (a,d)).1))) ∧
      (∀ t a d, H 1 (t,a,d) = (G (t,a),d)) ∧
      ∀ r t a u n, let p := R T r (u,t);
                    H r (t,a,L (u,n)) = (G (p.1,a),-L (p.2,-n))

def NormalReturn (R : Spin) (L : (T × N) ≃ₗ[ℝ] D) (h : A ≃ₗ[ℝ] N) : Prop :=
  ∀ b : (A × D) ≃ₗ[ℝ] N × D,
    (∀ a u n, b (a,L (u,n)) = (-n,L (u,h a))) →
    ∃ H : Time → (A × D) ≃ₗ[ℝ] N × D,
      H 0 = b ∧ (∀ a d, H 1 (a,d) = (h a,d)) ∧
      ∀ r a u n, let p := R N r (-n,h a);
                  H r (a,L (u,n)) = (p.1,L (u,p.2))
end

def wallType : Prop :=
  (∀ d e : ℕ, ∃ j : ℕ, j ≤ 1 ∧ d % 2 = (e+j) % 2) ∧
  (∀ d e : ℕ, d % 2 = e % 2 → (-1 : ℤ)^(d*e+d) = 1) ∧
  ∃ R : Spin, Rotation R ∧
    ∀ (T N A D E : Type) [AddCommGroup T] [Module ℝ T]
      [AddCommGroup N] [Module ℝ N] [AddCommGroup A] [Module ℝ A]
      [AddCommGroup D] [Module ℝ D] [AddCommGroup E] [Module ℝ E]
      (L : (T × N) ≃ₗ[ℝ] D),
      (∀ G : (T × A) ≃ₗ[ℝ] E, Exchange R L G) ∧
      (∀ h : A ≃ₗ[ℝ] N, NormalReturn R L h)

/-- Any stable tangential isomorphism gives Wall data: trivialize
B followed by S. Keep K before S in the target normal stage.
Conversely append S to any Wall trivialization. -/
def wallFrameType : Prop :=
  ∀ (T K A S E D : Type) [AddCommGroup T] [Module ℝ T]
    [AddCommGroup K] [Module ℝ K] [AddCommGroup A] [Module ℝ A]
    [AddCommGroup S] [Module ℝ S] [AddCommGroup E] [Module ℝ E]
    [AddCommGroup D] [Module ℝ D] (F : (A × S) ≃ₗ[ℝ] E),
    (∀ g : (T × K) ≃ₗ[ℝ] A, ∃ G : (T × K × S) ≃ₗ[ℝ] E,
      ∀ t k s, G (t,k,s) = F (g (t,k),s)) ∧
    (∀ G : (T × A) ≃ₗ[ℝ] D, ∃ g : (T × E) ≃ₗ[ℝ] D × S,
      ∀ t a s, g (t,F (a,s)) = (G (t,a),s))

end IndexGeometry.TOP08.Duality

namespace IndexGeometry.TOP08.Duality
open NormalSpec NormalMapSpec

/-- Stabilized complementary transport. In the common trivial bundle
the two complements are the kernels of the two displayed projections.
The path starts at identity, so the common ambient orientation is fixed.
The last equation compares the two tangent maps (including their
complementary factors) on every split vector. -/
def transportType : Prop :=
  ∀ {X : TopCat.{0}} {A B : PlaneBundle ℝ X} (e : A.Iso B)
    (c : ComplementFrame A) (k : ComplementFrame B),
    let U := V c.d × V k.d
    ∃ H : Time → X → U ≃ₗ[ℝ] U,
      Continuous (fun p : Time × X × U => H p.1 p.2.1 p.2.2) ∧
      Continuous (fun p : Time × X × U => (H p.1 p.2.1).symm p.2.2) ∧
      (∀ x v, H 0 x v = v) ∧
      ∀ x, (∀ v, k.r x (H 1 x v).2 = e.hom.linear x (c.r x v.1)) ∧
        (∀ v, c.r x v.1 = 0 ↔ k.r x (H 1 x v).2 = 0) ∧
        ∀ (T D : Type) (F : T → A.Fiber x → D) (G : T → B.Fiber x → D),
          (∀ t a, G t (e.hom.linear x a) = F t a) →
          ∀ t a (s : U), c.r x s.1 = 0 →
            let v := H 1 x ((c.i x a,(0 : V k.d)) + s)
            (G t (k.r x v.2), v - ((0 : V c.d),k.i x (k.r x v.2))) = (F t a,H 1 x s)

/-- Compare split coordinates under arbitrary linear maps of the five
blocks, including maps into product collars and projections onto the
end, height and padding summands. In particular use the given target
transport on A, not a new identification on the end. -/
def relativeType : Prop :=
  ∀ R : Spin, Rotation R →
  ∀ (T N A D E T' N' A' D' E' : Type)
    [AddCommGroup T] [Module ℝ T] [AddCommGroup N] [Module ℝ N]
    [AddCommGroup A] [Module ℝ A] [AddCommGroup D] [Module ℝ D]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup T'] [Module ℝ T']
    [AddCommGroup N'] [Module ℝ N'] [AddCommGroup A'] [Module ℝ A']
    [AddCommGroup D'] [Module ℝ D'] [AddCommGroup E'] [Module ℝ E']
    (L : (T × N) ≃ₗ[ℝ] D) (G : (T × A) ≃ₗ[ℝ] E)
    (L' : (T' × N') ≃ₗ[ℝ] D') (G' : (T' × A') ≃ₗ[ℝ] E')
    (i : T →ₗ[ℝ] T') (j : N →ₗ[ℝ] N') (k : A →ₗ[ℝ] A')
    (l : D →ₗ[ℝ] D') (m : E →ₗ[ℝ] E'),
    (∀ t n, L' (i t,j n) = l (L (t,n))) →
    (∀ t a, G' (i t,k a) = m (G (t,a))) →
    ∀ r t u n a,
      (-j n,G' (i u,k a)) = (j (-n),m (G (u,a))) ∧
      (let p := R T r (u,t)
       let q := R T' r (i u,i t)
       (G' (q.1,k a),-L' (q.2,-j n)) = (m (G (p.1,a)),l (-L (p.2,-n)))) ∧
      ∀ v, let p := R N r (-n,v)
           let q := R N' r (-j n,j v)
           (q.1,L' (i u,q.2)) = (j p.1,l (L (u,p.2)))

/-- Plot test in split bundle charts. The two entries may be embedded
in a fixed ambient block by a different linear map at every point.
This applies to both components of the ambient splitting and to the
tangent component of the Wall trivialization. -/
def plotsType : Prop :=
  ∀ R : Spin, Rotation R →
  ∀ (Y : Type) [TopologicalSpace Y] (U : Y → Type)
    [∀ y, AddCommGroup (U y)] [∀ y, Module ℝ (U y)]
    (V : Type) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    (f : ∀ y, U y →ₗ[ℝ] V) (r : Y → Time) (x z : ∀ y, U y),
    Continuous r → Continuous (fun y => f y (x y)) → Continuous (fun y => f y (z y)) →
    Continuous fun y => let p := R (U y) (r y) (x y,z y)
                        (f y p.1,f y p.2)
end IndexGeometry.TOP08.Duality

namespace IndexGeometry.TOP08.Duality
open NormalSpec NormalMapSpec

/-- Convert the raw reverse formula into the inverse of the Wall lift.
Order K,S as the chosen representative of the stable normal target,
then D as its trailing stabilization. In adapted input frames N,T,K,S
the permutation to K,S,T,N crosses n*t + (k+s)*d pairs, and the
reflection of N contributes n more. The parity condition is cofinal
by wallType (append a line to the complement and its trivialization). -/
def orderedReverseType : Prop :=
  (∀ n t k s d : ℕ, d = t+n → d % 2 = (t+k+s) % 2 →
    (-1 : ℤ)^(n*t+(k+s)*d+n) = 1) ∧
  ∀ (T N K A S D E : Type) [AddCommGroup T] [Module ℝ T]
    [AddCommGroup N] [Module ℝ N] [AddCommGroup K] [Module ℝ K]
    [AddCommGroup A] [Module ℝ A] [AddCommGroup S] [Module ℝ S]
    [AddCommGroup D] [Module ℝ D] [AddCommGroup E] [Module ℝ E]
    (L : (T × N) ≃ₗ[ℝ] D) (F : (A × S) ≃ₗ[ℝ] E) (g : (T × K) ≃ₗ[ℝ] A)
    (raw : (N × E) ≃ₗ[ℝ] (D × K) × S),
    (∀ n a s, raw (n,F (a,s)) = ((L ((g.symm a).1,n),(g.symm a).2),s)) →
    ∃ b : (N × E) ≃ₗ[ℝ] (K × S) × D,
      (∀ n e, let p := raw (-n,e);
              b (n,e) = ((p.1.2,p.2),p.1.1)) ∧
      ∀ t n k s, b.symm ((k,s),L (t,n)) = (-n,F (g (t,k),s))
end IndexGeometry.TOP08.Duality

namespace IndexGeometry.TOP08.Duality
open NormalSpec NormalMapSpec

/-- A single change of the trivial output coordinates over the whole
bordism makes the recovery a product on both collars. J is identity
at the recovered end. At the other end it undoes the signed interchange
of the two height lines. The endpoint blocks can already include the
even padding of Collar. The target map k is the specified transport
from the endpoint stage into the trace stage. -/
def productType : Prop :=
  ∀ R : Spin, Rotation R →
  ∀ (D E : Type) [AddCommGroup D] [Module ℝ D] [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace D] [TopologicalSpace E],
    let U := (ℝ × E) × (ℝ × D)
    ∃ J : Time → U ≃ₗ[ℝ] U,
      Continuous (fun p : Time × U => J p.1 p.2) ∧
      (∀ v, J 1 v = v) ∧
      (∀ (u t : ℝ) e d, J 0 ((u,e),(-t,d)) = ((t,e),(u,d))) ∧
      ∀ (T N A T' N' A' : Type)
        [AddCommGroup T] [Module ℝ T] [AddCommGroup N] [Module ℝ N]
        [AddCommGroup A] [Module ℝ A] [AddCommGroup T'] [Module ℝ T']
        [AddCommGroup N'] [Module ℝ N'] [AddCommGroup A'] [Module ℝ A']
        (L : (T × N) ≃ₗ[ℝ] D) (G : (T × A) ≃ₗ[ℝ] E)
        (L' : (T' × N') ≃ₗ[ℝ] ℝ × D) (G' : (T' × A') ≃ₗ[ℝ] ℝ × E)
        (i : (ℝ × T) →ₗ[ℝ] T') (j : N →ₗ[ℝ] N') (k : A →ₗ[ℝ] A'),
        (∀ l t n, L' (i (l,t),j n) = (l,L (t,n))) →
        (∀ l t a, G' (i (l,t),k a) = (l,G (t,a))) →
        ∀ (b : (A' × ℝ × D) ≃ₗ[ℝ] N' × ℝ × E),
          (∀ a u n, b (a,L' (u,n)) = (-n,G' (u,a))) →
          (∀ a u n l, b (k a,l,L (u,n)) = (j (-n),l,G (u,a))) ∧
          ∀ r t a u n l h,
            let p := R T r (u,t)
            let q := R T' r (i (h,u),i (l,t))
            J r (G' (q.1,k a),-L' (q.2,-j n)) =
              ((l,G (p.1,a)),(h,-L (p.2,-n)))

/-- Joint continuity of the actual lift and the tangential recovery
in arbitrary split bundle charts, tested on any parameter space.
The inputs are continuous in the two trivializations, componentwise. -/
def traceFamilyType : Prop :=
  ∀ R : Spin, Rotation R →
  ∀ (Y : Type) [TopologicalSpace Y] (T N A : Y → Type)
    [∀ y, AddCommGroup (T y)] [∀ y, Module ℝ (T y)]
    [∀ y, AddCommGroup (N y)] [∀ y, Module ℝ (N y)]
    [∀ y, AddCommGroup (A y)] [∀ y, Module ℝ (A y)]
    (D E : Type) [AddCommGroup D] [Module ℝ D] [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace D] [IsTopologicalAddGroup D] [ContinuousSMul ℝ D]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (L : ∀ y, (T y × N y) ≃ₗ[ℝ] D) (G : ∀ y, (T y × A y) ≃ₗ[ℝ] E)
    (r : Y → Time) (u t : ∀ y, T y) (n : ∀ y, N y) (a : ∀ y, A y),
    Continuous r →
    Continuous (fun y => L y (u y,0)) → Continuous (fun y => L y (t y,0)) →
    Continuous (fun y => L y (0,n y)) →
    Continuous (fun y => G y (u y,0)) → Continuous (fun y => G y (t y,0)) →
    Continuous (fun y => G y (0,a y)) →
    Continuous (fun y => (L y (0,-n y),G y (u y,a y))) ∧
    Continuous (fun y => let p := R (T y) (r y) (u y,t y)
                         (G y (p.1,a y),-L y (p.2,-n y))) ∧
    ∀ (v : ∀ y, N y), Continuous (fun y => L y (0,v y)) →
      Continuous (fun y => let p := R (N y) (r y) (-n y,v y)
                           (L y (0,p.1),L y (u y,p.2)))
end IndexGeometry.TOP08.Duality

namespace IndexGeometry.TOP08.Duality
open NormalSpec NormalMapSpec
set_option maxHeartbeats 2000000

/- Common Wall stage. The continuous ambient splitting is the Gauss
map of the embedding, independent of the comparison. T may be in
abstract tangent coordinates or an embedded tangent plane. -/
structure WallBundle {X : TopCat.{0}} (B : Oriented X) (j : ℕ)
    {Y : Type} [TopologicalSpace Y] (f : C(Y,X))
    (D : Type) [AddCommGroup D] [Module ℝ D] [TopologicalSpace D] where
  T : Y → Submodule ℝ D
  N : Y → Submodule ℝ D
  split : ∀ y, IsCompl (T y) (N y)
  gauss : Continuous fun p : Y × D =>
    (((Submodule.prodEquivOfIsCompl _ _ (split p.1)).symm p.2).1 : D)
  G : ∀ y, (T y × (stabilized B j).Fiber (f y)) ≃ₗ[ℝ] D
  cont : ∀ (Z : Type) [TopologicalSpace Z] (p : Z → Y)
    (t : ∀ z, T (p z)) (a : ∀ z, (stabilized B j).Fiber (f (p z))),
    Continuous p → Continuous (fun z => (t z).val) →
    Continuous (fun z => (stabilized B j).point (f (p z)) (a z)) →
    Continuous fun z => G (p z) (t z,a z)
  inv : ∀ (Z : Type) [TopologicalSpace Z] (p : Z → Y) (v : Z → D),
    Continuous p → Continuous v →
    Continuous (fun z => ((G (p z)).symm (v z)).1.val) ∧
    Continuous (fun z => (stabilized B j).point (f (p z)) ((G (p z)).symm (v z)).2)

variable {X : TopCat.{0}} {B C : Oriented X} {j : ℕ}
  {Y : Type} [TopologicalSpace Y] {f : C(Y,X)}
  {D : Type} [AddCommGroup D] [Module ℝ D] [TopologicalSpace D]

abbrev Lift (W : WallBundle B j f D) :=
  ∀ y, ((stabilized B j).Fiber (f y) × D) ≃ₗ[ℝ] W.N y × D

def Recovers (W : WallBundle B j f D) (b : Lift W) : Prop :=
  ∀ y a (u : W.T y) (n : W.N y),
    b y (a,u.val+n.val) = (-n,W.G y (u,a))

/-- The output determinant uses the actual tangent-first sum of the
embedding and the recovered normal columns. C is the input frame
matrix in the G coordinates. The final j' axes are untouched. -/
def orientedLiftType : Prop :=
  ∀ {X : TopCat.{0}} {B : Oriented X} {j : ℕ}
    {Y : Type} [TopologicalSpace Y] {f : C(Y,X)}
    {D : Type} [AddCommGroup D] [Module ℝ D] [TopologicalSpace D]
    [IsTopologicalAddGroup D] [ContinuousSMul ℝ D] [FiniteDimensional ℝ D]
    (W : WallBundle B j f D),
    ∃ b : Lift W, Recovers W b ∧
      (∀ (Z : Type) [TopologicalSpace Z] (p : Z → Y)
        (a : ∀ z, (stabilized B j).Fiber (f (p z))) (v : Z → D),
        Continuous p → Continuous (fun z => (stabilized B j).point (f (p z)) (a z)) →
        Continuous v → Continuous fun z =>
          ((b (p z) (a z,v z)).1.val,(b (p z) (a z,v z)).2)) ∧
      (∀ (Z : Type) [TopologicalSpace Z] (p : Z → Y)
        (n : ∀ z, W.N (p z)) (v : Z → D),
        Continuous p → Continuous (fun z => (n z).val) → Continuous v →
        Continuous fun z =>
          ((stabilized B j).point (f (p z)) ((b (p z)).symm (n z,v z)).1,
            ((b (p z)).symm (n z,v z)).2)) ∧
      ∀ y (C : Module.End ℝ D) (j' : ℕ),
        ∃ H : Module.End ℝ ((D × D) × V j'),
          H.det = C.det ∧
          ∀ x t a d z, C x = W.G y (t,a) →
            H ((x,d),z) = ((t.val + (b y (a,d)).1.val,(b y (a,d)).2),z)

/-- At the ends use the same added height axis as on the trace.
The old pad and its copy undergo a signed rotation. -/
def collarLiftType : Prop :=
  (∀ n r d : ℕ, Even r → d = n+r →
    ∃ s : ℕ, s ≤ 1 ∧ Even (1+d+s) ∧ Even (r+(1+d+s))) ∧
  ∀ {X : TopCat.{0}} {B C : Oriented X} {j k d e pad : ℕ}
    {Y : Type} [TopologicalSpace Y] {f : C(Y,X)}
    (W : WallBundle B j f (Ambient d))
    (M : Manifold) (g : C(M,X)) (P : WallBundle C k g (V e))
    (b : Lift W) (c : Lift P), Recovers W b → Recovers P c →
    ∀ (tr : StableIso B C) (_ : tr.left = j) (hs : k+pad = tr.right)
      (hd : e+pad = d) (_ : Even pad) (w : Y) (x : M) (_ : f w = g x),
      (∀ v, v ∈ W.N w ↔ ∀ t ∈ W.T w, dot t v = 0) →
      (∀ v, v ∈ P.N x ↔ ∀ t ∈ P.T x, Frames.pairing t v = 0) →
      (∀ t ∈ W.T w, ∃ l, ∃ u : P.T x,
        t = (l,resize hd (Fin.append u.val (0 : V pad)))) →
      ∀ (v : C.bundle.Fiber (g x)) (a : V k) (z : V pad)
        (A : (stabilized B j).Fiber (f w)),
        HEq A (tr.iso.inv.linear (g x)
          (block C tr.right (g x) (v,resize hs (Fin.append a z)))) →
        let a' := block C k (g x) (v,a)
        (∀ l (u : P.T x), ∃ t : W.T w,
          t.val = (l,resize hd (Fin.append u.val (0 : V pad))) ∧
          W.G w (t,A) = (l,resize hd (Fin.append (P.G x (u,a')) z))) →
        ∀ h (p : V e) (q : V pad),
          let r := c x (a',p)
          let s := b w (A,h,resize hd (Fin.append p q))
          s.1.val = (0,resize hd (Fin.append r.1.val (-q))) ∧
          s.2 = (h,resize hd (Fin.append r.2 z))
end IndexGeometry.TOP08.Duality

namespace IndexGeometry.TOP08.Duality
open NormalSpec NormalMapSpec
set_option maxHeartbeats 2000000

def liftFramesType : Prop :=
  ∀ {X : TopCat.{0}} {B : Oriented X} {j d : ℕ}
    (M : Manifold) (o : GEO12.Orientation M) (f : C(M,X)) (u : M → V d)
    (W : WallBundle B j f (V d)) (b : Lift W), Recovers W b →
    ∀ (x : M) (m : Frame M x)
      (t : Fin M.dim → W.T x), (∀ i, (t i).val = derivative M u x (m i)) →
    ∀ (size : d = M.dim + ((B.bundle.part (B.bundle.rank (f x))).rank + j)),
    let a := (blockFrame B j (f x)).reindex finSumFinEquiv
    let cols := Fin.append (fun i => W.G x (t i,0)) (fun i => W.G x (0,a i))
    let mat : Square d := fun i k => cols (Fin.cast size k) i
    o.sign x m * chartSign B (f x) = polarity mat.det →
    ∀ l : ℕ, ∃ H : Module.End ℝ ((V d × V d) × V l),
      o.sign x m * chartSign B (f x) = polarity H.det ∧
      (∀ i, H ((Pi.single (Fin.cast size.symm (Fin.castAdd _ i)) 1,0),0) =
        ((derivative M u x (m i),0),0)) ∧
      (∀ i, H ((Pi.single (Fin.cast size.symm (Fin.natAdd M.dim i)) 1,0),0) =
        (((b x (a i,0)).1.val,(b x (a i,0)).2),0)) ∧
      ∀ v z, H ((0,v),z) = (((b x (0,v)).1.val,(b x (0,v)).2),z)
end IndexGeometry.TOP08.Duality

namespace IndexGeometry.TOP08.Duality
open NormalSpec NormalMapSpec

/-- In the collar coordinates of collarLift, keep the old pad first,
then the height and spatial axes of the new stabilizer, then the
parity correction. Rotate only the two copies of the pad. -/
abbrev Pads (A : Type) (p e s : ℕ) := A × V p × ℝ × V e × V p × V s

def padPathType : Prop :=
  ∀ p e s : ℕ, ∃ R : Time → (V p × V p) ≃ₗ[ℝ] V p × V p,
    Continuous (fun u : Time × V p × V p => R u.1 u.2) ∧
    Continuous (fun u : Time × V p × V p => (R u.1).symm u.2) ∧
    (∀ t, (R t).toLinearMap.det = 1) ∧
    ∀ (A N : Type) [AddCommGroup A] [Module ℝ A] [AddCommGroup N] [Module ℝ N]
      (c : (A × V e) ≃ₗ[ℝ] N × V e),
    ∃ H : Time → Pads A p e s ≃ₗ[ℝ] Pads N p e s,
      ∀ a z l v q w, let r := c (a,v)
                     H 0 (a,z,l,v,q,w) = (r.1,-q,l,r.2,z,w) ∧
                     H 1 (a,z,l,v,q,w) = (r.1,z,l,r.2,q,w) ∧
                     ∀ t, let u := R t (-q,z)
                          H t (a,z,l,v,q,w) = (r.1,u.1,l,r.2,u.2,w)
end IndexGeometry.TOP08.Duality

namespace IndexGeometry.TOP08.Duality
open NormalSpec NormalMapSpec
set_option maxHeartbeats 2000000

/-- Choose l for the signed exchange E,D → D,E and r for even normal
rank. The same choices work at every end with an even spatial pad.
Moving the pad across E and the trailing r axes, and reflecting it,
preserves orientation. The height is counted in d and m.
For literal trailing collar pads, order the embedding height,E,r,space
and multiply each r coordinate by (-1)^(m-1). The last two tests
give the sign and its compatibility on both collars. -/
def stagesType : Prop :=
  ∀ d e n : ℕ, ∃ l r : ℕ, l ≤ 1 ∧ r ≤ 1 ∧
    ∀ m p : ℕ, m+p = d → Even p →
      (-1 : ℤ)^(m*(e+l)+m) = 1 ∧ Even (m+(e+l)+r-n) ∧
      (-1 : ℤ)^(p*(e+l+r)+p) = 1 ∧
      (-1 : ℤ)^(m+(e+l)+(m-1)*r+(m-1)*r) = 1 ∧
      (0 < m → (-1 : ℤ)^(m-1) = (-1 : ℤ)^(d-1))

variable {X : TopCat.{0}} {A : PlaneBundle ℝ X}
abbrev Rest (c : ComplementFrame A) (x : X) := LinearMap.ker (c.r x)
abbrev Extra (c : ComplementFrame A) (l : ℕ) := V c.d × V l
abbrev Stage (c : ComplementFrame A) (k l : ℕ) (x : X) := V k × Rest c x × V l

/-- Use the complement of the *tangential* stage once over the entire
base. The normal target is Stage × D, with the ordered complementary
orientation. The normal of the stabilized embedding is N × Extra.
The determinant is in E,D coordinates after the signed exchange.
The two continuity tests use the tangent and normal projections of
the ambient splitting as coordinates on the subbundles. -/
def tangentExchangeType : Prop :=
  ∀ {X : TopCat.{0}} {A : PlaneBundle ℝ X} (c : ComplementFrame A)
    (k l : ℕ) {Y : Type} [TopologicalSpace Y] (f : C(Y,X))
    (T N : Y → Type) [∀ y, AddCommGroup (T y)] [∀ y, Module ℝ (T y)]
    [∀ y, AddCommGroup (N y)] [∀ y, Module ℝ (N y)]
    (D : Type) [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D]
    [TopologicalSpace D] [IsTopologicalAddGroup D]
    (L : ∀ y, (T y × N y) ≃ₗ[ℝ] D)
    (g : ∀ y, (T y × V k) ≃ₗ[ℝ] A.Fiber (f y)),
    ∃ b : ∀ y, (Stage c k l (f y) × D) ≃ₗ[ℝ] (N y × Extra c l),
      (∀ y u n a s z, b y ((a,s,z),L y (u,n)) =
        (-n,c.i (f y) (g y (u,a)) + s.val,z)) ∧
      (∀ y u n a s z, (b y).symm (n,c.i (f y) (g y (u,a)) + (s : Rest c (f y)).val,z) =
        ((a,s,z),L y (u,-n))) ∧
      (∀ y r, ∃ Q : Module.End ℝ ((Extra c l × D) × V r), Q.det = 1 ∧
        ∀ t a s z d w, let v := b y ((a,s,z),d)
                       Q (((c.i (f y) (g y (t,a)) + s.val,z),d),w) =
                         ((v.2,-L y (t,v.1)),w)) ∧
      ∀ (Z : Type) [TopologicalSpace Z] (p : Z → Y), Continuous p →
        (∀ (u : ∀ z, T (p z)) (a : Z → V k),
          Continuous (fun z => L (p z) (u z,0)) → Continuous a →
          Continuous fun z => A.point (f (p z)) (g (p z) (u z,a z))) →
        (∀ (v : ∀ z, A.Fiber (f (p z))),
          Continuous (fun z => A.point (f (p z)) (v z)) →
          Continuous fun z => let q := (g (p z)).symm (v z)
                              (L (p z) (q.1,0),q.2)) →
        (∀ (d : Z → D), Continuous d →
          Continuous fun z => L (p z) (((L (p z)).symm (d z)).1,0)) →
        (∀ (a : Z → V k) (s : ∀ z, Rest c (f (p z))) (v : Z → V l) (d : Z → D),
          Continuous a → Continuous (fun z => (s z).val) → Continuous v → Continuous d →
          Continuous fun z => let q := b (p z) ((a z,s z,v z),d z)
                              (L (p z) (0,q.1),q.2)) ∧
        ∀ (n : ∀ z, N (p z)) (v : Z → Extra c l),
          Continuous (fun z => L (p z) (0,n z)) → Continuous v →
          Continuous fun z => let q := (b (p z)).symm (n z,v z)
                              (q.1.1,q.1.2.1.val,q.1.2.2,q.2)

/-- End transport in ordered product coordinates. The prescribed
tangential identification α includes the height line. Thus the end
uses the very same complement as the trace, even if α mixes height
with the other coordinates. ρ appends the spatial pad. The output
is grouped as (normal, pad), Extra. Place Extra and the common
r axes before the spatial block in both embeddings so the pad is last. -/
def endTransportType : Prop :=
  ∀ {X : TopCat.{0}} {A : PlaneBundle ℝ X} (c : ComplementFrame A)
    (k l : ℕ) (x : X) (T N U M B D H P : Type)
    [AddCommGroup T] [Module ℝ T] [AddCommGroup N] [Module ℝ N]
    [AddCommGroup U] [Module ℝ U] [AddCommGroup M] [Module ℝ M]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup D] [Module ℝ D]
    [AddCommGroup H] [Module ℝ H] [AddCommGroup P] [Module ℝ P]
    (L : (T × N) ≃ₗ[ℝ] D) (W : (U × M) ≃ₗ[ℝ] H)
    (i : (ℝ × T) ≃ₗ[ℝ] U) (j : (N × P) ≃ₗ[ℝ] M)
    (ρ : ((ℝ × D) × P) ≃ₗ[ℝ] H)
    (α : (ℝ × B) ≃ₗ[ℝ] A.Fiber x)
    (g : (T × V k) ≃ₗ[ℝ] B) (G : (U × V k) ≃ₗ[ℝ] A.Fiber x),
    (∀ h t n q, W (i (h,t),j (n,q)) = ρ ((h,L (t,n)),q)) →
    (∀ h t a, G (i (h,t),a) = α (h,g (t,a))) →
    ∀ b : (Stage c k l x × H) ≃ₗ[ℝ] (M × Extra c l),
      (∀ u n a s z, b ((a,s,z),W (u,n)) = (-n,c.i x (G (u,a)) + s.val,z)) →
      ∃ (e : (Stage c k l x × ℝ × D) ≃ₗ[ℝ] (N × Extra c l))
        (tr : ((Stage c k l x × ℝ × D) × P) ≃ₗ[ℝ] (Stage c k l x × H)),
        (∀ h t n a s z, e ((a,s,z),h,L (t,n)) =
          (-n,c.i x (α (h,g (t,a))) + s.val,z)) ∧
        (∀ a d q, tr ((a,d),q) = (a,ρ (d,-q))) ∧
        ∀ v q, b (tr (v,q)) = (j ((e v).1,q),(e v).2)
end IndexGeometry.TOP08.Duality
