import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A02_Filtration
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A02_Dimension
import MathGenome.Internal.AlgebraCore.P103.Ch06.HilbertAnnihilatorQuotient
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.StalkPrimeFiltrationMultiplicity
import Mathlib.RingTheory.GradedAlgebra.Radical
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.GEO02.Filtration

open Specs.JointGeometry.GEO02.Filtration
open Specs.JointGeometry.GEO02.ModuleDefs
open _root_.P103.Graded DirectSum

noncomputable section
universe u v

section Existence

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  {M : Type v} [AddCommGroup M] [Module R M]
  (G : NonnegativeGrading R) (U : ModuleGrading G M)

private theorem exists_prime_colon (N : Submodule R M) (hN : N.IsHomogeneous U.piece)
    (hproper : N ≠ ⊤) :
    ∃ (d : ℤ) (x : M), x ∈ U.piece d ∧ x ∉ N ∧
      (N.colon {x}).IsPrime ∧ (N.colon {x}).IsHomogeneous G.piece := by
  have nonempty : ∃ x : M, x ∉ N ∧ SetLike.IsHomogeneousElem U.piece x := by
    obtain ⟨m, hm⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hproper)
    obtain ⟨d, hd⟩ : ∃ d : ℤ, (decompose U.piece m d : M) ∉ N := by
      by_contra! h
      exact hm.2 ((hN.mem_iff U.piece).mpr h)
    exact ⟨_, hd, d, (decompose U.piece m d).property⟩
  let X := {x : M // x ∉ N ∧ SetLike.IsHomogeneousElem U.piece x}
  let : Nonempty X := ⟨⟨nonempty.choose, nonempty.choose_spec⟩⟩
  let f (x : X) := N.colon {(x : M)}
  let x : X := Function.argmax f
  obtain ⟨d, hd⟩ := x.property.2
  have hom : (f x).IsHomogeneous G.piece := by
    intro j a ha
    change a ∈ N.colon {(x : M)} at ha
    change (decompose G.piece a j : R) ∈ N.colon {(x : M)}
    rw [Submodule.mem_colon_singleton] at ha ⊢
    rw [← P103.HilbertAnnihilatorQuotient.decompose_smul_homogeneous G U j d a ⟨x, hd⟩]
    exact hN _ ha
  refine ⟨d, x, hd, x.property.1, ?_, hom⟩
  apply hom.isPrime_of_homogeneous_mem_or_mem
  · intro ht
    have h : (1 : R) ∈ f x := ht.symm ▸ Submodule.mem_top
    exact x.property.1 (by simpa [f, Submodule.mem_colon_singleton] using h)
  intro a b ha hb hab
  by_cases hbx : b • (x : M) ∈ N
  · exact Or.inr (Submodule.mem_colon_singleton.mpr hbx)
  obtain ⟨e, he⟩ := hb
  let y : X := ⟨b • (x : M), hbx, e + d, SetLike.GradedSMul.smul_mem he hd⟩
  have hle : f x ≤ f y := by
    intro r hr
    change r ∈ N.colon {(x : M)} at hr
    change r ∈ N.colon {(y : M)}
    rw [Submodule.mem_colon_singleton] at hr ⊢
    change r • (b • (x : M)) ∈ N
    rw [smul_comm r b]
    exact N.smul_mem b hr
  have heq : f x = f y := eq_of_le_of_not_lt hle (Function.not_argmax_lt f y)
  left
  rw [heq]
  change a ∈ N.colon {(y : M)}
  rw [Submodule.mem_colon_singleton]
  change a • (b • (x : M)) ∈ N
  rw [← mul_smul]
  exact Submodule.mem_colon_singleton.mp hab

private structure Step (N B : Submodule R M) where
  lt : N < B
  homogeneous : B.IsHomogeneous U.piece
  prime : PrimeSpectrum R
  prime_homogeneous : prime.asIdeal.IsHomogeneous G.piece
  shift : ℤ
  equiv : (B ⧸ N.submoduleOf B) ≃ₗ[R] R ⧸ prime.asIdeal
  graded : ∀ (j : ℤ) (z : R ⧸ prime.asIdeal),
    (∃ m : B, (m : M) ∈ U.piece (j + shift) ∧
      equiv ((N.submoduleOf B).mkQ m) = z) ↔
    (∃ a ∈ G.piece j, Ideal.Quotient.mk prime.asIdeal a = z)

private theorem exists_step (N : Submodule R M) (hN : N.IsHomogeneous U.piece)
    (hproper : N ≠ ⊤) : ∃ B, Nonempty (Step G U N B) := by
  classical
  obtain ⟨d, x, hx, hxN, hprime, hhom⟩ := exists_prime_colon G U N hN hproper
  let B := N ⊔ Submodule.span R {x}
  have hNB : N ≤ B := le_sup_left
  have hxB : x ∈ B :=
    (show Submodule.span R {x} ≤ B from le_sup_right) (Submodule.mem_span_singleton_self x)
  have memB (m : M) : m ∈ B ↔ ∃ a : R, m - a • x ∈ N := by
    constructor
    · intro hm
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hm
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
      exact ⟨a, by simpa using hy⟩
    · rintro ⟨a, ha⟩
      exact Submodule.mem_sup.mpr ⟨_, ha, _, Submodule.smul_mem _ _
        (Submodule.mem_span_singleton_self x), sub_add_cancel _ _⟩
  have decomp (m : M) (a : R) (j : ℤ) (h : m - a • x ∈ N) :
      (decompose U.piece m (j + d) : M) - (decompose G.piece a j : R) • x ∈ N := by
    have hc := hN (j + d) h
    rw [DirectSum.decompose_sub] at hc
    change (decompose U.piece m (j + d) : M) -
      (decompose U.piece (a • x) (j + d) : M) ∈ N at hc
    rw [P103.HilbertAnnihilatorQuotient.decompose_smul_homogeneous G U j d a ⟨x, hx⟩] at hc
    exact hc
  have Bhom : B.IsHomogeneous U.piece := by
    intro j m hm
    obtain ⟨a, ha⟩ := (memB m).mp hm
    apply (memB _).mpr
    have hj : j - d + d = j := by omega
    obtain h := decomp m a (j - d) ha
    rw [hj] at h
    exact ⟨_, h⟩
  let p : PrimeSpectrum R := ⟨N.colon {x}, hprime⟩
  let D := N.submoduleOf B
  let g : R →ₗ[R] B ⧸ D := D.mkQ.comp (LinearMap.toSpanSingleton R B ⟨x, hxB⟩)
  have kg : LinearMap.ker g = p.asIdeal := by
    ext a
    change D.mkQ ⟨a • x, B.smul_mem a hxB⟩ = 0 ↔ a ∈ N.colon {x}
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_colon_singleton]
    rfl
  let f : (R ⧸ p.asIdeal) →ₗ[R] B ⧸ D := p.asIdeal.liftQ g kg.ge
  have f_apply (a : R) :
      f (Ideal.Quotient.mk p.asIdeal a) = D.mkQ ⟨a • x, B.smul_mem a hxB⟩ := rfl
  have finj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    exact Submodule.ker_liftQ_eq_bot _ _ _ kg.le
  have fsurj : Function.Surjective f := by
    intro z
    obtain ⟨m, rfl⟩ := D.mkQ_surjective z
    obtain ⟨a, ha⟩ := (memB (m : M)).mp m.property
    refine ⟨Ideal.Quotient.mk p.asIdeal a, ?_⟩
    rw [f_apply, eq_comm, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ha
  let e : (B ⧸ D) ≃ₗ[R] (R ⧸ p.asIdeal) := (LinearEquiv.ofBijective f ⟨finj, fsurj⟩).symm
  have eq_iff (m : B) (a : R) :
      e (D.mkQ m) = Ideal.Quotient.mk p.asIdeal a ↔ (m : M) - a • x ∈ N := by
    rw [← e.eq_symm_apply]
    change D.mkQ m = f (Ideal.Quotient.mk p.asIdeal a) ↔ _
    rw [f_apply, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rfl
  refine ⟨B, ⟨lt_of_le_of_ne hNB (fun h => hxN (h.symm ▸ hxB)), Bhom, p, hhom, d, e, ?_⟩⟩
  intro j z
  constructor
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨a, ha⟩ := (memB (m : M)).mp m.property
    have hh := decomp m a j ha
    rw [DirectSum.decompose_of_mem_same _ hm] at hh
    exact ⟨_, (decompose G.piece a j).property, ((eq_iff _ _).mpr hh).symm⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨⟨a • x, B.smul_mem a hxB⟩, SetLike.GradedSMul.smul_mem ha hx, ?_⟩
    exact (eq_iff _ _).mpr (by simp)

theorem existsFiltration : existsFiltrationType.{u,v} := by
  intro R _ _ M _ _ _ G U
  classical
  let rel : SetRel (Submodule R M) (Submodule R M) := {pair | Nonempty (Step G U pair.1 pair.2)}
  have hchain : ∃ s : RelSeries rel, s.head = ⊥ ∧ s.last = ⊤ ∧
      (⊤ : Submodule R M).IsHomogeneous U.piece := by
    refine WellFoundedGT.induction_top (α := Submodule R M)
      (P := fun N => ∃ s : RelSeries rel, s.head = ⊥ ∧ s.last = N ∧
        N.IsHomogeneous U.piece) ⟨⊥, RelSeries.singleton _ ⊥, rfl, rfl, ?_⟩ ?_
    · intro j m hm
      simp only [Submodule.mem_bot] at hm ⊢
      simp [hm]
    · rintro N hN ⟨s, hzero, hlast, hhom⟩
      obtain ⟨B, hstep⟩ := exists_step G U N hhom hN
      have hs : rel (s.last, B) := by
        change Nonempty (Step G U s.last B)
        rwa [hlast]
      exact ⟨B, hstep.some.lt, s.snoc B hs, by simpa, by simp, hstep.some.homogeneous⟩
  obtain ⟨s, hzero, hlast, _⟩ := hchain
  let info (i : Fin s.length) := (s.step i).some
  refine ⟨{ length := s.length
            stage := s
            first_eq_bot := hzero
            last_eq_top := hlast
            strictMono_stage := Fin.strictMono_iff_lt_succ.mpr fun i => (info i).lt
            prime := fun i => (info i).prime
            factorEquiv := fun i => (info i).equiv
            stage_homogeneous := ?_
            prime_homogeneous := fun i => (info i).prime_homogeneous
            shift := fun i => (info i).shift
            factor_graded := fun i => (info i).graded }⟩
  intro i
  refine Fin.cases ?_ (fun i m hm j => (info i).homogeneous j hm) i
  intro m hm j
  change m ∈ s.head at hm
  change _ ∈ s.head
  rw [hzero] at hm ⊢
  simp [show m = 0 from hm]

end Existence

open private localizedFiltrationLength from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.StalkPrimeFiltrationMultiplicity

theorem localLength_eq_count : localLength_eq_countType.{u,v} := by
  intro k _ n M _ _ _ G U F q _ hdim
  classical
  let R := Polynomial k n
  let S := Localization.AtPrime q.asIdeal
  let T := q.asIdeal.primeCompl
  let g := LocalizedModule.mkLinearMap T M
  let : Module S (LocalizedModule T M) := IsLocalizedModule.module T g
  let := IsLocalizedModule.isScalarTower_module (A := S) T g
  apply localizedFiltrationLength (S := S) F.toPrimeFiltration q g
  intro p hp hpq
  by_contra hne
  have hlt : p.asIdeal < q.asIdeal := lt_of_le_of_ne hpq (fun he => hne (PrimeSpectrum.ext he))
  have hdimR : ringKrullDim R = Nat.card (Fin n) := by
    simp [R, Specs.JointGeometry.GEO02.ModuleDefs.Polynomial, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field]
  let : FiniteRingKrullDim R := finiteRingKrullDim_iff_ne_bot_and_top.mpr (by
    rw [hdimR, ← WithBot.coe_natCast]
    exact ⟨WithBot.coe_ne_bot, fun h => ENat.natCast_ne_top _ (WithBot.coe_inj.mp h)⟩)
  have hheight := Ideal.height_strict_mono_of_isPrime_of_isPrime hlt
  have hple : ringKrullDim (R ⧸ p.asIdeal) ≤ ringKrullDim (R ⧸ q.asIdeal) := by
    rw [hdim, F.toPrimeFiltration.supportDim_eq]
    -- The comparison holds for every prime in the support.
    rw [F.toPrimeFiltration.support_eq] at hp
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
    refine le_trans ?_ (le_iSup (fun i => ringKrullDim (R ⧸ (F.prime i).asIdeal)) i)
    exact ringKrullDim_le_of_surjective _
      (Ideal.Quotient.factor_surjective ((PrimeSpectrum.mem_zeroLocus _ _).mp hi))
  have hdP := GEO02_D03_A02_Dimension.polynomialPrimeDimension k (Fin n) p.asIdeal
  have hdQ := GEO02_D03_A02_Dimension.polynomialPrimeDimension k (Fin n) q.asIdeal
  have hnP : ringKrullDim (R ⧸ p.asIdeal) ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le (by simp : (⊥ : WithBot ℕ∞) < 0)
      (ringKrullDim_nonneg_of_nontrivial (R := R ⧸ p.asIdeal)))
  have hnQ : ringKrullDim (R ⧸ q.asIdeal) ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le (by simp : (⊥ : WithBot ℕ∞) < 0)
      (ringKrullDim_nonneg_of_nontrivial (R := R ⧸ q.asIdeal)))
  obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp hnP
  obtain ⟨b, hb⟩ := WithBot.ne_bot_iff_exists.mp hnQ
  have haFin : a ≠ ⊤ := by
    have hh := ringKrullDim_quotient_le p.asIdeal
    rw [← ha] at hh
    intro ht
    rw [ht] at hh
    exact (not_le_of_gt (ringKrullDim_lt_top (R := R))) hh
  have hab : a ≤ b := by
    rwa [← ha, ← hb, WithBot.coe_le_coe] at hple
  have hsum : ((p.asIdeal.height : ℕ∞) : WithBot ℕ∞) + ringKrullDim (R ⧸ p.asIdeal) <
      ((q.asIdeal.height : ℕ∞) : WithBot ℕ∞) + ringKrullDim (R ⧸ q.asIdeal) := by
    rw [← ha, ← hb, ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_lt_coe]
    exact ENat.add_lt_add_of_lt_of_le haFin hheight hab
  exact (ne_of_lt hsum) (hdP.trans hdQ.symm)


end
end JointGeometry.GEO02.Filtration
