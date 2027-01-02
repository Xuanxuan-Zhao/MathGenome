import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD01_02
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LocalTriple

noncomputable section
open IndexGeometry.TOP05 IndexGeometry.TOP05.RelativeKSpec IndexGeometry.TOP05.BundleKSpec
open scoped unitInterval Manifold ContDiff
namespace IndexGeometry.GEO12.Excision
open D01_02 SymbolSpec LocalTripleSpec Psi Psi.Summand
variable {U M N : Manifold} {C : SymbolSpec.Model M} {D : SymbolSpec.Model N}
  [TopologicalSpace (Covectors U)] [T2Space (Covectors U)] [LocallyCompactSpace (Covectors U)]

structure First (B : Ambient M C) (i : Inclusion U M) (z : compactSupport 0 (Covectors U)) where
  a : Arrangement C (Set.range i.f) (B.radial ∘ lift C i) z
  S : Psi.Summand M
  T : Psi.Summand M
  l : Coordinates a.E S
  r : Coordinates (LocalTripleSpec.trivial M a.n) T
  sym : S.Symb T
  b : ∀ x, S.fiber x →ₗ[ℂ] T.fiber x
  P : S.Op T
  H : Identification (single a.E) (single (LocalTripleSpec.trivial M a.n))
      ((foot C a.K).comp (ContinuousMap.fst : C(edge C a.K × I,edge C a.K)))
      ((foot C a.K).comp (ContinuousMap.fst : C(edge C a.K × I,edge C a.K)))
  start : (∀ p, H.e (p,0) = a.seam.e p)
  boundary : (∀ p : SymbolSpec.S C, ∀ v, sym (πs C p) (C.dual _ (C.V.vector p.val.val)) (l.iso _ v) =
      r.iso _ (H.e (⟨p.val,Or.inl p.property⟩,1) v))
  exterior : (∀ p (h : πd C p ∈ a.Kᶜ) v, b _ (l.iso _ v) =
      r.iso _ (H.e (⟨p,Or.inr h⟩,1) v))
  elliptic : (∀ x ξ, ξ ≠ 0 → Function.Bijective (sym x ξ))
  homogeneous : HomogeneousSymbol 0 (extendSym sym)
  multiply : (∀ s x, (P s).val.val x = (b x (S.project x (s.val.val x))).val)
  principal : Principal 0 P (fun x _ => b x)
  difference : HomogeneousSymbol 0 (extendSym (fun x ξ => b x - sym x ξ))
  outside : (∀ x ∉ a.K, ∀ ξ, ξ ≠ 0 → sym x ξ = b x)
  frame : (∀ (v : Fin a.n → ℂ) i, ScalarOn M Set.univ (fun x => r.P.i x v i))
  inverseFrame : (∀ v (i : Fin a.n), ScalarOn M Set.univ (fun x => r.P.r x v i))
  L : Set M
  A : S.Op T
  Q : S.Op T
  compact : IsCompact L
  core : a.K ⊆ interior L
  inside : L ⊆ Set.range i.f
  leading : Principal 0 Q sym
  decomposition : ∀ s x, (Q s).val.val x = (P s).val.val x - (A s).val.val x
  supported : ∀ s, sectionSupport (A s).val ⊆ L ∧ (Disjoint (sectionSupport s.val) L → A s = 0)

def Regular (i : Inclusion U M) (j : Inclusion U N) (S : Psi.Summand M) (T : Psi.Summand N)
    (F : ∀ x, S.fiber (i.f x) →ₗ[ℂ] T.fiber (j.f x)) :=
  ∀ a b v l, ScalarOn U (Set.univ ∩ (i.f ⁻¹' S.B.patch a ∩ j.f ⁻¹' T.B.patch b))
    (fun x => T.B.coord b (j.f x)
      (F x (S.project _ ((S.B.coord a (i.f x)).symm v))).val l)

abbrev base (i : Inclusion U M) : C(U,M) := ⟨i.f,i.embedding.continuous⟩

structure FiberPair (i : Inclusion U M) (j : Inclusion U N)
    {E : SymbolSpec.B M} {F : SymbolSpec.B N} {S : Psi.Summand M} {T : Psi.Summand N}
    (l : Coordinates E S) (r : Coordinates F T) where
  f : ∀ x, S.fiber (i.f x) →ₗ[ℂ] T.fiber (j.f x)
  g : ∀ x, T.fiber (j.f x) →ₗ[ℂ] S.fiber (i.f x)
  fg : ∀ x, Function.LeftInverse (f x) (g x)
  gf : ∀ x, Function.LeftInverse (g x) (f x)
  forward : Regular i j S T f
  backward : Regular j i T S g
  top : Identification (single E) (single F) (base i) (base j)
  compat : ∀ x v, f x (l.iso _ v) = r.iso _ (top.e x v)

def push (i : Inclusion U M) (x : U) (ξ : Cotangent U x) : Cotangent M (i.f x) :=
  ξ.comp (LinearEquiv.ofBijective (mfderiv U.model M.model i.f x).toLinearMap
    (i.regular x)).symm.toLinearMap

variable {B : Ambient M C} {i : Inclusion U M} {z : compactSupport 0 (Covectors U)}

abbrev core (p : First B i z) (j : Inclusion U N) := j.f '' (i.f ⁻¹' p.a.K)

structure Glued (p : First B i z) (D : SymbolSpec.Model N) (j : Inclusion U N) where
  E : SymbolSpec.B N
  S : Psi.Summand N
  T : Psi.Summand N
  l : Coordinates E S
  r : Coordinates (LocalTripleSpec.trivial N p.a.n) T
  sym : S.Symb T
  seam : Seam D E (LocalTripleSpec.trivial N p.a.n)
  b : ∀ x, S.fiber x →ₗ[ℂ] T.fiber x
  P : S.Op T
  multiply : ∀ s x, (P s).val.val x = (b x (S.project x (s.val.val x))).val
  principal : Principal 0 P (fun x _ => b x)
  domain : FiberPair i j p.l l
  target : FiberPair i j p.r r
  canonical : ∀ x v, target.top.e x v = v
  mult_eq : ∀ x v, b (j.f x) (domain.f x v) = target.f x (p.b _ v)
  sym_eq : ∀ x ξ, ξ ≠ 0 → ∀ v, sym (j.f x) (push j x ξ) (domain.f x v) =
    target.f x (p.sym _ (push i x ξ) v)
  elliptic : ∀ x ξ, ξ ≠ 0 → Function.Bijective (sym x ξ)
  boundary : ∀ p' : SymbolSpec.S D, ∀ v,
    sym (πs D p') (D.dual _ (D.V.vector p'.val.val)) (l.iso _ v) =
      r.iso _ (seam.e p' v)
  outside : ∀ x ∉ core p j, ∀ ξ, ξ ≠ 0 → sym x ξ = b x
  invertible : ∀ x ∉ core p j, Function.Bijective (b x)
  exterior : Identification (single E) (single (LocalTripleSpec.trivial N p.a.n))
    (inc (core p j)ᶜ) (inc (core p j)ᶜ)
  exterior_eq : ∀ x v, b _ (l.iso _ v) = r.iso _ (exterior.e x v)

def InverseSmooth (i : Inclusion U M) :=
  ∀ {g : M → U}, Function.LeftInverse g i.f → ∀ x, ContMDiffAt M.model U.model ∞ g (i.f x)

def glueSpec : Prop := ∀ {U M N : Manifold} [TopologicalSpace (Covectors U)]
    [T2Space (Covectors U)] [LocallyCompactSpace (Covectors U)],
  Closed M → Closed N → ∀ {C : SymbolSpec.Model M} {D : SymbolSpec.Model N}
    (B : Ambient M C) (R : Ambient N D) (i : Inclusion U M) (j : Inclusion U N),
  letI := B.haus
  letI := B.localCompact
  letI := R.haus
  letI := R.localCompact
  Topology.IsOpenEmbedding (lift C i) → Topology.IsOpenEmbedding (lift D j) →
  ∀ e f, ExtendsByZero (lift C i) e → ExtendsByZero (lift D j) f →
  InverseSmooth i → InverseSmooth j →
  Topology.IsOpenEmbedding (B.radial ∘ lift C i) →
  Set.range (B.radial ∘ lift C i) = (A C)ᶜ ∩ πd C ⁻¹' Set.range i.f →
  Topology.IsOpenEmbedding (R.radial ∘ lift D j) →
  Set.range (R.radial ∘ lift D j) = (A D)ᶜ ∩ πd D ⁻¹' Set.range j.f →
  ∀ z (p : First B i z), Nonempty (Glued p D j)
end IndexGeometry.GEO12.Excision
