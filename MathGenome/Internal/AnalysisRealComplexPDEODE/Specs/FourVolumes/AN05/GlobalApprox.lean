import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.SectionTopology

noncomputable section
open CategoryTheory TopologicalSpace Topology Filter Set
namespace FourVolumes.AN05.GlobalApprox
open SectionTopology

variable {X : TopCat.{0}} {n : ℕ}

/-- The ordinary holomorphic function sheaf in a single open coordinate chart,
with the same germ maps in its complex space and function descriptions. -/
structure Domain (A : ComplexSpace X) (n : ℕ) where
  e : X → Cn n
  emb : IsOpenEmbedding e
  chart : AnalyticChart A.toLocalComplexSheaf n
  full : chart.domain = ⊤
  coord : ∀ x, chart.coord x = e x.val
  P : TopCat.LocalPredicate (fun _ : X => ℂ)
  eval : ∀ U : Opens X, Scalars A.ring U →+* (U → ℂ)
  inj : ∀ U, Function.Injective (eval U)
  image : ∀ (U : Opens X) (f : U → ℂ), (∃ s, eval U s = f) ↔ P.pred (U := U) f
  res : ∀ {U V : Opens X} (i : V ⟶ U) (s : Scalars A.ring U) (x : V),
    eval V (A.ring.obj.map i.op s) x = eval U s (i x)
  holo : ∀ (U : Opens X) (f : U → ℂ), P.pred (U := U) f ↔
    ∃ g : Cn n → ℂ, HolomorphicOn g (e '' (U : Set X)) ∧ ∀ x : U, g (e x.val) = f x
  germs : ∀ (U : Opens X) (s : Scalars A.ring U) (V : Opens (Cn n))
    (g : Cn n → ℂ) (hg : HolomorphicOn g V), (∀ x : U, g (e x.val) = eval U s x) →
    ∀ (x : U) (h : x.val ∈ chart.domain) (k : chart.coord ⟨x.val,h⟩ ∈ V),
      e '' (U : Set X) ⊆ V →
      TopCat.Presheaf.germ A.ring.obj U x.val x.property s =
        chart.proj ⟨x.val,h⟩ (ambientGerm g V.isOpen hg _ k)

variable {A : ComplexSpace X} (D : Domain A n) (F : Modules A.ring)

def region (a : Cn n) (r : Polyradius n) : Opens X :=
  ⟨D.e ⁻¹' polydisc a r, (show IsOpen (polydisc a r) by
    simp only [polydisc, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt (by fun_prop) continuous_const).preimage
      D.emb.continuous⟩

/-- A neighborhood section with polynomial coefficients in a generating row. -/
def PolynomialSection (a : Cn n) (V : Opens X) (s : Sections F V) : Prop :=
  ∃ (p : ℕ) (t : Fin p → Sections F V) (b : Fin p → Scalars A.ring V),
    generates F t ∧ familyMap F t le_rfl b = s ∧
    ∀ i, ∃ (c : MultiIndex n → ℂ) (L : Finset (MultiIndex n)),
      ∀ x : V, D.eval V (b i) x = ∑ α ∈ L, c α * multiPow (D.e x.val - a) α

/-- Arbitrary successive zero neighborhoods allow, in particular, summable
bounds on any fixed finite family of continuous chart seminorms. -/
def statement : Prop :=
  ∀ {X : TopCat.{0}} {n} (A : ComplexSpace X) (D : Domain A n)
    (F : Modules A.ring), coherent F → ∀ (a : Cn n) (R r : Polyradius n),
    range D.e = polydisc a R → (∀ i, r.val i < R.val i) →
    ∀ (V : Opens X) (h : D.e ⁻¹' closedPolydisc a r ⊆ V) (s : Sections F V),
    let U := region D a r
    let i : U ≤ V := fun _ hx => h (fun j => (hx j).le)
    letI := canonical A F U
    ∀ N ∈ 𝓝 (restrict F i s), ∀ E : ℕ → Set (Sections F U), (∀ j, E j ∈ 𝓝 0) →
      ∃ (g : Sections F ⊤) (ρ : ℕ → Polyradius n) (W : ℕ → Opens X)
        (t : ∀ j, Sections F (W j)) (k : ∀ j, U ≤ W j),
        restrict F le_top g ∈ N ∧ ρ 0 = r ∧
        (∀ j l, (ρ j).val l < (ρ (j+1)).val l ∧ (ρ j).val l < R.val l) ∧
        (⋃ j, (region D a (ρ j) : Set X)) = univ ∧
        (∀ j, D.e ⁻¹' closedPolydisc a (ρ j) ⊆ W j) ∧ W 0 = V ∧
        restrict F (k 0) (t 0) = restrict F i s ∧
        (∀ j, PolynomialSection D F a (W (j+1)) (t (j+1))) ∧
        (∀ j, restrict F (k (j+1)) (t (j+1)) - restrict F (k j) (t j) ∈ E j) ∧
        Tendsto (fun j => restrict F (k j) (t j)) atTop (𝓝 (restrict F le_top g))

end FourVolumes.AN05.GlobalApprox
