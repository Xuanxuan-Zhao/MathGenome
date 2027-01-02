import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.RealGluing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Bott

noncomputable section
namespace IndexGeometry.TOP05.RealPencilSpec
open RealSpec RealGluingSpec unitInterval
open scoped ComplexConjugate OnePoint
universe u
variable {X : Type u} [TopologicalSpace X] {t : Action X}

abbrev prod (t : Action X) : Action (X × S) :=
  ⟨Prod.map t.act balancedSphere.action.act, t.cont.prodMap balancedSphere.action.cont,
    fun _ => Prod.ext (t.square _) (balancedSphere.action.square _)⟩

def diskAction (i : Bool) : Action (BottSpec.disk i) :=
  let h : Set.MapsTo balancedSphere.action.act (BottSpec.disk i) (BottSpec.disk i) := by
    intro x
    induction x using OnePoint.rec with
    | infty => exact id
    | coe z =>
      change (z : S) ∈ _ → ((conj z : ℂ) : S) ∈ _
      cases i
      · intro h
        exact ⟨OnePoint.coe_ne_infty _, (Complex.norm_conj z).le.trans h.2⟩
      · rintro (h|h)
        · exact (OnePoint.coe_ne_infty _ h).elim
        exact Or.inr (le_trans h (Complex.norm_conj z).ge)
  ⟨Set.MapsTo.restrict _ _ _ h,
   (balancedSphere.action.cont.comp continuous_subtype_val).subtype_mk _,
   fun _ => Subtype.ext (balancedSphere.action.square _)⟩

abbrev disks (t : Action X) (i : Bool) : Action (X × BottSpec.disk i) :=
  ⟨Prod.map t.act (diskAction i).act, t.cont.prodMap (diskAction i).cont,
   fun _ => Prod.ext (t.square _) ((diskAction i).square _)⟩

abbrev Frame (E : RealBundle t) (D : RealBundle (prod t)) (i : Bool) :=
  Iso (pull E (show Map (disks t i) t from ⟨ContinuousMap.fst,fun _ => rfl⟩))
    (pull D ⟨⟨fun p => (p.1,p.2.val),continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd)⟩,fun _ => rfl⟩)

abbrev Maps (E : RealBundle t) := ∀ x : X, Circle → Module.End ℂ (E.F x)
variable {E : RealBundle t}

def Clutch (f : Maps E) (D : RealBundle (prod t)) : Prop :=
  ∃ l : Frame E D false, ∃ r : Frame E D true, ∀ x w (v : E.F x),
    r.e (x,BottSpec.boundary true w) v = l.e (x,BottSpec.boundary false w) (f x w v)

def Loop (f : Maps E) : Prop :=
  (∀ x w, Function.Bijective (f x w)) ∧
  (∀ x w v, f (t.act x) w⁻¹ (E.lift x v) = E.lift x (f x w v)) ∧
  ∀ i j v, ContinuousOn (fun p : X × Circle =>
    E.get j p.1 (f p.1 p.2 (E.put i p.1 v))) (Prod.fst ⁻¹' (E.U i ∩ E.U j))

def Normal (f : Maps E) : Prop := ∀ x v, f x 1 v = v

abbrev cylE (E : RealBundle t) :=
  pull E (show Map (cylinder t) t from ⟨ContinuousMap.fst,fun _ => rfl⟩)

def PathOf (f g : Maps E) (based : Bool) : Prop :=
  ∃ h : Maps (cylE E), Loop h ∧ (∀ x w, h (x,0) w = f x w) ∧
    (∀ x w, h (x,1) w = g x w) ∧ (based = true → Normal h)

def classificationType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X] (t : Action X),
    (∀ (E : RealBundle t) (f : Maps E), Loop f → ∃ D, Clutch f D) ∧
    (∀ D : RealBundle (prod t), ∃ E : RealBundle t, ∃ f : Maps E,
      Loop f ∧ Normal f ∧ Clutch f D) ∧
    ∀ (E F : RealBundle t) (f : Maps E) (g : Maps F) D G,
      Loop f → Loop g → Clutch f D → Clutch g G →
      ((∃ e : Iso E F, PathOf f (fun x w => (e.e x).symm.conj (g x w)) false) →
        Nonempty (Iso D G)) ∧
      (Normal f → Normal g → Nonempty (Iso D G) →
        ∃ e : Iso E F, PathOf f (fun x w => (e.e x).symm.conj (g x w)) true)

abbrev Coeff (E : RealBundle t) (n : ℕ) := Fin (n+1) → Morph E E
variable {n : ℕ}
def poly (a : Coeff E n) : Maps E := fun x w =>
  ∑ i, (w : ℂ)^i.val • ((a i).m x : Module.End ℂ (E.F x))

def laurent (m : ℕ) (a : Coeff E n) : Maps E := fun x w =>
  ((w : ℂ)^m)⁻¹ • poly a x w

def approximationType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {t : Action X} (E : RealBundle t),
    (∀ f : Maps E, Loop f → ∃ m n, ∃ a : Coeff E n, PathOf f (laurent m a) false) ∧
    ∀ m n r k (a : Coeff E n) (b : Coeff E k),
      PathOf (laurent m a) (laurent r b) false →
      ∃ l d, ∃ c : Coeff (cylE E) d,
        (∀ x w, laurent l c (x,0) w = laurent m a x w) ∧
        (∀ x w, laurent l c (x,1) w = laurent r b x w) ∧ Loop (laurent l c)

abbrev Tuple (E : RealBundle t) (n : ℕ) (x : X) := Fin (n+1) → E.F x

def pencil (a : Coeff E n) (x : X) (w : Circle) : Module.End ℂ (Tuple E n x) :=
  LinearMap.pi fun j => Fin.lastCases
    (∑ i : Fin (n+1), ((a i.rev).m x).comp (LinearMap.proj i))
    (fun i => LinearMap.proj i.castSucc - (w : ℂ) • LinearMap.proj i.succ) j

def companionType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {t : Action X} {E : RealBundle t} {n : ℕ} (a : Coeff E n),
    (∀ x w, Function.Bijective (poly a x w)) →
    ∃ h : I → ∀ x : X, Circle → Module.End ℂ (Tuple E n x),
      (∀ r x w, Function.Bijective (h r x w)) ∧
      (∀ x w, h 1 x w = pencil a x w) ∧
      (∀ x w v (i : Fin n), h 0 x w v i.castSucc = v i.castSucc) ∧
      (∀ x w v, h 0 x w v (Fin.last n) = poly a x w (v (Fin.last n))) ∧
      (∀ r x w v j, h r (t.act x) w⁻¹ (fun i => E.lift x (v i)) j =
        E.lift x (h r x w v j)) ∧
      ∀ i j (v : Tuple E n i) k, ContinuousOn (fun p : (X × I) × Circle =>
        E.get j p.1.1 (h p.1.2 p.1.1 p.2 (fun l => E.put i p.1.1 (v l)) k))
        {p | p.1.1 ∈ E.U i ∩ E.U j}

structure Realization (a : Coeff E n) (V : RealBundle t) where
  c : ∀ x, Tuple E n x ≃ₗ[ℂ] V.F x
  real : ∀ x v, c (t.act x) (fun i => E.lift x (v i)) = V.lift x (c x v)
  cont : ∀ i j (v : Tuple E n i), ContinuousOn (fun x =>
    V.get j x (c x (fun l => E.put i x (v l)))) (E.U i ∩ V.U j)
  back : ∀ i j v l, ContinuousOn (fun x =>
    E.get j x ((c x).symm (V.put i x v) l)) (V.U i ∩ E.U j)
  A : Morph V V
  B : Morph V V
  eqn : ∀ x (w : Circle) v, (w : ℂ) • A.m x (c x v) + B.m x (c x v) = c x (pencil a x w v)

variable {V : RealBundle t}
def Split {a : Coeff E n} (L : Realization a V) (P Q : RealBundle t)
    (e : Iso (directSum P Q) V) (g : Morph Q Q) : Prop :=
  ∃ (r : ℝ) (d : Morph P P), 0 ≤ r ∧ r < 1 ∧
    (∀ s ∈ Set.Icc r 1, ∀ x, Function.Bijective
      (L.A.m x + (s : ℂ) • L.B.m x)) ∧
    (∀ x v, let y := (e.e x).symm (L.A.m x v + (r : ℂ) • L.B.m x v)
            e.e x (d.m x y.1,g.m x y.2) = (r : ℂ) • L.A.m x v + L.B.m x v) ∧
    (∀ x (z : ℂ), 1 ≤ ‖z‖ → Function.Bijective
      (z • (1 : Module.End ℂ (P.F x)) - d.m x)) ∧
    ∀ x (z : ℂ), ‖z‖ ≤ 1 → Function.Bijective
      (z • (1 : Module.End ℂ (Q.F x)) - g.m x)

def Inner (a : Coeff E n) (P : RealBundle t) : Prop :=
  ∃ V, ∃ L : Realization a V, ∃ Q e g, Split L P Q e g

def spectralType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {t : Action X} {E : RealBundle t} {n : ℕ} (a : Coeff E n),
    (∀ x w, Function.Bijective (poly a x w)) →
    ∃ V, ∃ L : Realization a V, ∃ P Q e g, Split L P Q e g ∧
      ∃ c : Iso V V, PathOf (E := V)
        (fun x w => ((w : ℂ) • L.A.m x + L.B.m x).comp (c.e x).toLinearMap)
        (fun x w => (e.e x).conj (((w : ℂ) • (1 : Module.End ℂ (P.F x))).prodMap
          (g.m x))) false

def diag : Map balancedSphere.action (times balancedSphere.action balancedSphere.action) :=
  ⟨⟨fun x => (x,x),continuous_id.prodMk continuous_id⟩,fun _ => rfl⟩

def squareType : Prop :=
  Nonempty (Box H H) ∧ ∀ D : Box H H,
    ofBundle _ (pull D.bundle diag) - ofBundle _ H - b.val = 0

def constLoop (E : RealBundle t) : Maps E := fun _ _ => 1
def zLoop (E : RealBundle t) : Maps E := fun _ w => (w : ℂ) • 1

/-- The two summands are pullback and exterior multiplication by H - 1,
specified on generators by the constant and scalar transition functions. -/
def inverseType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X] (t : Action X),
    ∃ e : KR0 (prod t) ≃+ KR0 t × KR0 t,
      (∀ E : RealBundle t, (∃ D, Clutch (constLoop E) D) ∧ (∃ G, Clutch (zLoop E) G) ∧
        ∀ D G, Clutch (constLoop E) D → Clutch (zLoop E) G →
          e.symm (ofBundle t E,0) = ofBundle _ D ∧
          e.symm (0,ofBundle t E) = ofBundle _ G - ofBundle _ D) ∧
      ∀ (E : RealBundle t) (f : Maps E) D, Loop f → Clutch f D →
        ∀ m n (a : Coeff E n), PathOf f (laurent m a) false →
        ∀ P, Inner a P → e (ofBundle _ D) = (ofBundle t E,ofBundle t P - m • ofBundle t E)

def degreesType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {t : Action X} {E : RealBundle t} {n k : ℕ} (a : Coeff E n) (c : Coeff E k)
    (P R : RealBundle t), Inner a P → Inner c R →
    (∀ x w, Function.Bijective (poly a x w)) →
    ((∀ x w, poly c x w = poly a x w) → ofBundle t R = ofBundle t P) ∧
    ((∀ x w, poly c x w = (w : ℂ) • poly a x w) →
      ofBundle t R = ofBundle t P + ofBundle t E)

end IndexGeometry.TOP05.RealPencilSpec
