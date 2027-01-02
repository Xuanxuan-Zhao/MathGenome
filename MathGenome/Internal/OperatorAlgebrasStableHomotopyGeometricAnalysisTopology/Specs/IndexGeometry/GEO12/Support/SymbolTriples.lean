import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ForgetBundle
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.BundlePairs
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Support

noncomputable section
open IndexGeometry.TOP05 IndexGeometry.TOP05.Thom IndexGeometry.TOP05.RelativeKSpec
open scoped Manifold ContDiff unitInterval
namespace IndexGeometry.GEO12.SymbolSpec

variable {M : Manifold}

/-- The smooth cotangent bundle in local dual frames, with a smooth norm squared. -/
structure Model (M : Manifold) where
  V : PlaneBundle ℝ M
  g : V.Metric
  dual : ∀ x, V.Fiber x ≃ₗ[ℝ] Cotangent M x
  patch : M → Set M
  opened : ∀ a, IsOpen (patch a)
  covers : ∀ a, a ∈ patch a
  frame : ∀ _a x : M, Frame M x
  regular : ∀ a, FrameOn M (patch a) (frame a)
  topology : ∀ a (T : Type) [TopologicalSpace T] (x : C(T,M)),
    (∀ t, x t ∈ patch a) → ∀ v : ∀ t, V.Fiber (x t),
      Continuous (fun t => V.point (x t) (v t)) ↔
        ∀ i, Continuous (fun t => dual (x t) (v t) (frame a (x t) i))
  metric : ∀ a (v : ∀ x, V.Fiber x),
    CovectorFieldOn M (patch a) (fun x => dual x (v x)) →
    ScalarOn M (patch a) (fun x => normSq V g (V.point x (v x)))

def models : Prop := ∀ M : Manifold, Closed M → Nonempty (Model M)

variable (D : Model M)
abbrev Ball := Disk D.V D.g
abbrev S := Sphere D.V D.g
abbrev A := boundary D.V D.g

def πd : C(Ball D,M) := ⟨fun p => D.V.proj p.val, by
  refine Continuous.comp (g := D.V.proj) ?_ continuous_subtype_val
  apply continuous_sigma_iff.mpr
  intro n
  exact continuous_subtype_val.comp (FiberBundle.continuous_proj (D.V.part n).F (D.V.part n).E)⟩

def πs := (πd D).comp (inc (A D))

def comparison : Prop := ∀ {M : Manifold}, Closed M → ∀ D : Model M,
  ∃ (_ : T2Space D.V.Total) (_ : LocallyCompactSpace D.V.Total)
    (_ : CompactSpace (Ball D)) (h : IsClosed (A D)) (j : D.V.Total → Ball D),
    Topology.IsOpenEmbedding j ∧ Set.range j = (A D)ᶜ ∧
    (∀ p, (j p).val = D.V.point (D.V.proj p)
      ((1 + Real.sqrt (normSq D.V D.g p))⁻¹ • D.V.vector p)) ∧
    SupportSpec.Comparison (A D) h j

abbrev B (M : Manifold) := PlaneBundle ℂ M
variable (E F : B M)
abbrev Seam := Identification (single E) (single F) (πs D) (πs D)
abbrev PathIso := Identification (single E) (single F)
  ((πs D).comp (ContinuousMap.fst : C(S D × I,S D)))
  ((πs D).comp (ContinuousMap.fst : C(S D × I,S D)))

def Represents (a : Triple (A D)) (u : Seam D E F) :=
  ∃ (l : Identification a.E (single E) (ContinuousMap.id _) (πd D))
    (r : Identification a.F (single F) (ContinuousMap.id _) (πd D)),
    ∀ x : S D, ∀ v, r.e x.val (a.seam.e x v) = u.e x (l.e x.val v)

def reduction : Prop := ∀ {M : Manifold}, Closed M → ∀ (D : Model M)
  (a : Triple (A D)), ∃ E F u, Represents D E F a u

/-- Smooth direct summand of a finite trivial bundle. The retraction identifies
the given topological bundle with the image of the smooth idempotent. -/
structure Summand (E : B M) where
  n : ℕ
  i : ∀ x, E.Fiber x →ₗ[ℂ] (Fin n → ℂ)
  r : ∀ x, (Fin n → ℂ) →ₗ[ℂ] E.Fiber x
  left : ∀ x v, r x (i x v) = v
  embed : Continuous (fun p : E.Total => i (E.proj p) (E.vector p))
  retract : Continuous (fun p : M × (Fin n → ℂ) => E.point p.1 (r p.1 p.2))
  regular : ∀ v j, ScalarOn M Set.univ (fun x => i x (r x v) j)

def bundles : Prop := ∀ {M : Manifold}, Closed M → ∀ E : B M, Nonempty (Summand E)

def coord (a : M) (p : S D) (i : Fin M.dim) :=
  D.dual (πs D p) (D.V.vector p.val.val) (D.frame a (πs D p) i)

/-- Local smooth extension in ambient dual-frame coordinates, also at the time faces. -/
def Regular (f : S D → I → ℂ) : Prop :=
  ∀ (a : M) (p : S D) (t : I), πs D p ∈ D.patch a →
    ∃ g : M × ((Fin M.dim → ℝ) × ℝ) → ℂ,
      ContMDiff (M.model.prod 𝓘(ℝ, (Fin M.dim → ℝ) × ℝ)) 𝓘(ℝ, ℂ) ∞ g
        ∧
      ∀ᶠ q in nhds (p,t), g (πs D q.1, coord D a q.1, (q.2 : ℝ)) = f q.1 q.2

variable {E F} (P : Summand E) (Q : Summand F)

def SmoothSeam (u : Seam D E F) :=
  ∀ v j, Regular D (fun p _ => Q.i _ (u.e p (P.r _ v)) j)

def Ends (H : PathIso D E F) (u w : Seam D E F) :=
  (∀ p, H.e (p,0) = u.e p) ∧ (∀ p, H.e (p,1) = w.e p)

def SmoothPath (H : PathIso D E F) :=
  ∀ v j, Regular D (fun p t => Q.i _ (H.e (p,t) (P.r _ v)) j)

def smoothing : Prop := ∀ {M : Manifold}, Closed M → ∀ (D : Model M) {E F : B M}
  (P : Summand E) (Q : Summand F) (u : Seam D E F),
  ∃ w H, SmoothSeam D P Q w ∧ Ends D H u w

def relative : Prop := ∀ {M : Manifold}, Closed M → ∀ (D : Model M) {E F : B M}
  (P : Summand E) (Q : Summand F) (u w : Seam D E F), SmoothSeam D P Q u →
  SmoothSeam D P Q w → ∀ H, Ends D H u w → ∃ L, Ends D L u w ∧ SmoothPath D P Q L ∧
    ∃ K : Identification (single E) (single F)
      ((πs D).comp (ContinuousMap.fst.comp (ContinuousMap.fst : C((S D × I) × I,S D × I))))
      ((πs D).comp (ContinuousMap.fst.comp (ContinuousMap.fst : C((S D × I) × I,S D × I)))),
      (∀ x, K.e (x,0) = H.e x) ∧ (∀ x, K.e (x,1) = L.e x) ∧
      ∀ p s, K.e ((p,0),s) = u.e p ∧ K.e ((p,1),s) = w.e p

def RegularMap (f : ∀ x, E.Fiber x → F.Fiber x) :=
  ∀ v j, ScalarOn M Set.univ (fun x => Q.i x (f x (P.r x v)) j)

structure BaseIso (P : Summand E) (Q : Summand F) where
  e : ∀ x, E.Fiber x ≃ₗ[ℂ] F.Fiber x
  smooth : RegularMap P Q (fun x => e x)
  back : RegularMap Q P (fun x => (e x).symm)

structure SumIso {G : B M} (P : Summand E) (Q : Summand F) (R : Summand G) where
  e : ∀ x, (E.Fiber x × F.Fiber x) ≃ₗ[ℂ] G.Fiber x
  inl : RegularMap P R (fun x v => e x (v,0))
  inr : RegularMap Q R (fun x v => e x (0,v))
  fst : RegularMap R P (fun x v => ((e x).symm v).1)
  snd : RegularMap R Q (fun x v => ((e x).symm v).2)

structure Symbol (D : Model M) where
  even : B M
  odd : B M
  P : Summand even
  Q : Summand odd
  u : Seam D even odd
  smooth : SmoothSeam D P Q u

variable {D}
def Realizes (a : Symbol D) (t : Triple (A D)) :=
  Represents D a.even a.odd t a.u

def Sum (a b c : Symbol D) :=
  ∃ (l : SumIso a.P b.P c.P) (r : SumIso a.Q b.Q c.Q),
    ∀ p v w, c.u.e p (l.e (πs D p) (v,w)) = r.e (πs D p) (a.u.e p v,b.u.e p w)

def Identity (a : Symbol D) :=
  ∃ e : BaseIso a.P a.Q, ∀ p, a.u.e p = e.e (πs D p)

def Equivalent (a b : Symbol D) :=
  ∃ (c d s t : Symbol D), Identity c ∧ Identity d ∧ Sum a c s ∧ Sum b d t ∧
    ∃ (l : BaseIso s.P t.P) (r : BaseIso s.Q t.Q)
      (H : PathIso D s.even s.odd), SmoothPath D s.P s.Q H ∧
      (∀ p, H.e (p,0) = s.u.e p) ∧
      ∀ p v, r.e _ (H.e (p,1) v) = t.u.e p (l.e _ v)

def representation : Prop := ∀ {M : Manifold}, Closed M → ∀ (D : Model M)
  (t : Triple (A D)), ∃ a w, Realizes a w ∧ Rel t w

def relations : Prop := ∀ {M : Manifold}, Closed M → ∀ (D : Model M),
  (∀ a : Symbol D, ∃ t, Realizes a t) ∧
  (∀ a b : Symbol D, ∃ c, Sum a b c) ∧
  (∀ (a b c : Symbol D) t w, Realizes a t → Realizes b w → Sum a b c →
    Realizes c (directSum t w)) ∧
  (∀ (a b : Symbol D) t w, Realizes a t → Realizes b w → (Rel t w ↔ Equivalent a b)) ∧
  (∀ (a : Symbol D) t, Realizes a t →
    (∃ l : Identification (single a.even) (single a.odd) (πd D) (πd D),
      ∀ p : S D, a.u.e p = l.e p.val) →
    ∃ b, Identity b ∧ Equivalent a b)

end IndexGeometry.GEO12.SymbolSpec
