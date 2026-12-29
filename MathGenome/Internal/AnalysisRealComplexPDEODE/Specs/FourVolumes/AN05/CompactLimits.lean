import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C06_BLOCK_AB

noncomputable section
open CategoryTheory Opposite TopologicalSpace Set Filter
namespace FourVolumes.AN05.CompactLimits

variable {X : TopCat.{0}} {P : TopCat.LocalPredicate (fun _ : X => ℂ)}
  (O : FunctionRingSheaf P) (F : Modules O.ring)

abbrev Sec (K : Set X) := (inverseImage K (underlying F)).obj.obj (op ⊤)
abbrev Rep (K : Set X) (v : Sec O F K) (U : Opens X) (h : K ⊆ U) (s : Sections F U) :=
  CompactSections.Represents (underlying F) K v U h s

def inside (K : Set X) : Opens X := ⟨interior K, isOpen_interior⟩

structure Row (K : Set X) where
  U : Opens X
  p : ℕ
  s : Fin p → Sections F U
  gen : Attaching.GeneratesOn F s K
  lift : ∀ L ⊆ K, (∃ (m : ℕ) (e : X → Cn m) (a : Cn m) (r : Polyradius m),
    Topology.IsOpenEmbedding e ∧ e '' L = closedPolydisc a r ∧
    ∀ (V : Opens X) (f : V → ℂ), P.pred (U := V) f ↔
      ∃ g : Cn m → ℂ, HolomorphicOn g (e '' (V : Set X)) ∧ ∀ x : V, g (e x.val) = f x) →
    Attaching.SurjectsOn F s L

variable {O F} {K : Set X}
def Bound {V : Opens X} {p : ℕ} (a : Fin p → Scalars O.ring V)
    (h : K ⊆ V) (b : ℝ) : Prop :=
  0 ≤ b ∧ ∀ i (x : X) (hx : x ∈ K), ‖O.eval V (a i) ⟨x,h hx⟩‖ ≤ b

def Lift (R : Row O F K) (v : Sec O F K) (b : ℝ) : Prop :=
  ∃ (V : Opens X) (i : V ≤ R.U) (h : K ⊆ V) (a : Fin R.p → Scalars O.ring V),
    Rep O F K v V h (familyMap F R.s i a) ∧ Bound (O := O) a h b

structure Level (O : FunctionRingSheaf P) (F : Modules O.ring) (K : Set X) where
  row : Row O F K
  c : ℝ
  pos : 0 < c
  p : Sec O F K → ℝ
  infimum : ∀ v, IsGLB {b | ∃ t, Lift row v t ∧ b = c * t} (p v)
  nonneg : ∀ v, 0 ≤ p v
  zero : p 0 = 0
  triangle : ∀ v w, p (v + w) ≤ p v + p w
  homogeneous : ∀ (z : ℂ) (U : Opens X) (h : K ⊆ U) (a : Scalars O.ring U),
    (∀ x, O.eval U a x = z) → ∀ (s : Sections F U) (v w : Sec O F K),
    Rep O F K v U h s → Rep O F K w U h (a • s) → p w = ‖z‖ * p v
  toOpen : Sec O F K →+ Sections F (inside K)
  agrees : ∀ v U h s, Rep O F K v U h s →
    toOpen v = restrict F (show inside K ≤ U from interior_subset.trans h) s

def Cauchy (A : Level O F K) (v : ℕ → Sec O F K) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, A.p (v m - v n) < ε

/-- Uniformly small holomorphic corrections on the whole interior. -/
def Converges (A : Level O F K) (v : ℕ → Sec O F K) (s : Sections F (inside K)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    ∃ a, familyMap F A.row.s (show inside K ≤ A.row.U from
      interior_subset.trans A.row.gen.1) a = A.toOpen (v n) - s ∧
      Bound (O := O) a (K := interior K) (V := inside K) (Subset.refl _) ε

structure Step {L : Set X} (A : Level O F K) (B : Level O F L) (h : K ⊆ interior L) where
  r : Sec O F L →+ Sec O F K
  agrees : ∀ v, Rep O F K (r v) (inside L) h (B.toOpen v)
  contract : ∀ v, A.p (r v) ≤ B.p v
  dense : ∀ v ε, 0 < ε → ∃ w, A.p (v - r w) < ε
  compatible : ∀ v s, Converges B v s → Converges A (r ∘ v)
    (restrict F (show inside K ≤ inside L from interior_subset.trans h) s)

def statement : Prop :=
  ∀ {m : ℕ} {X : TopCat.{0}} (e : X → Cn m), Topology.IsOpenEmbedding e →
    ∀ {P : TopCat.LocalPredicate (fun _ : X => ℂ)} (O : FunctionRingSheaf P),
    (∀ (U : Opens X) (f : U → ℂ), P.pred (U := U) f ↔
      ∃ g : Cn m → ℂ, HolomorphicOn g (e '' (U : Set X)) ∧ ∀ x : U, g (e x.val) = f x) →
    ∀ (F : Modules O.ring), coherent F → ∀ (a : Cn m) (r : ℕ → Polyradius m)
      (K : ℕ → Set X), (∀ j, e '' K j = closedPolydisc a (r j)) →
      ∀ h : ∀ j, K j ⊆ interior (K (j+1)), (⋃ j, interior (K j)) = univ →
      ∃ A : ∀ j, Level O F (K j), (∀ j, Nonempty (Step (A j) (A (j+1)) (h j))) ∧
        ∀ j v, Cauchy (A j) v → ∃! s, Converges (A j) v s

end FourVolumes.AN05.CompactLimits
