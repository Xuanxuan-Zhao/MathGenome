import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Bch
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.BchPolynomial
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import MathGenome.Internal.LieAlgebrasAndRepresentations.LieAlgebrasAndRepresentations.NilpotentBCH
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Topology.DiscreteSubset

open Function Set Filter
open scoped Topology
open scoped Manifold ContDiff commutatorElement
open scoped LocalUniformity.BchPolynomialSpec
open LieAlgebrasAndRepresentations

namespace LocalUniformity.Bch

universe u v

/-- An open local homeomorphism that is a homomorphism onto a connected group
is a covering: its kernel is discrete and its image is an open subgroup. -/
private theorem covering_of_hom
    {A B : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [PreconnectedSpace B]
    (f : A →* B) (hf : IsLocalHomeomorph f) : IsCoveringMap f := by
  have hopen : IsOpen (f.range : Set B) := by
    change IsOpen (range f)
    rw [← image_univ]
    exact hf.isOpenMap _ isOpen_univ
  have hfull : (f.range : Set B) = univ :=
    (show IsClopen (f.range : Set B) from ⟨f.range.isClosed_of_isOpen hopen, hopen⟩).eq_univ
      ⟨1, f.range.one_mem⟩
  have hsurj : Surjective f := fun b => show b ∈ (f.range : Set B) from hfull.symm ▸ mem_univ b
  have hd : IsDiscrete (f.ker : Set A) := by
    apply (hf.isLocalHomeomorphOn (s := (f.ker : Set A))).isDiscrete_of_image
    apply (Set.subsingleton_singleton (a := (1 : B))).isDiscrete.mono
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  have hq := hf.isOpenMap.isQuotientMap hf.continuous hsurj
  exact (hq.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom hd).isCoveringMap

private theorem injective_of_covering
    {E B : Type*} [TopologicalSpace E] [PreconnectedSpace E] [TopologicalSpace B]
    [SimplyConnectedSpace B] [LocallyPathConnectedSpace B]
    {p : E → B} (hp : IsCoveringMap p) (e₀ : E) : Injective p := by
  obtain ⟨s, ⟨hs₀, hs⟩, _⟩ :=
    hp.existsUnique_continuousMap_lifts (ContinuousMap.id B) (p e₀) e₀ rfl
  have hr : LeftInverse s p := by
    have he : (s : B → E) ∘ p = id :=
      hp.eq_of_comp_eq (s.continuous.comp hp.continuous) continuous_id
        (by rw [← comp_assoc, hs]; rfl) e₀ hs₀
    exact congrFun he
  exact hr.injective

private theorem exists_cutoff (hn : ExpDerivativeSpec.nilpotentAlgebraStatement.{u,v})
    (N : NilpotentLieGroup.{u,v}) : ∃ s, N.lowerCentral (s + 1) = ⊥ := by
  let : LieRing.IsNilpotent N.Algebra := hn N
  obtain ⟨s, hs⟩ := LieModule.IsNilpotent.nilpotent (R := ℝ) (L := N.Algebra)
    (M := N.Algebra)
  exact ⟨s, by simpa [NilpotentLieGroup.lowerCentral] using hs⟩

private theorem continuous_lie (N : NilpotentLieGroup.{u,v}) :
    Continuous (fun p : N.Algebra × N.Algebra => ⁅p.1, p.2⁆) := by
  let : NormedAddCommGroup N.Algebra := inferInstanceAs (NormedAddCommGroup N.Model)
  let : NormedSpace ℝ N.Algebra := inferInstanceAs (NormedSpace ℝ N.Model)
  let : FiniteDimensional ℝ N.Algebra := inferInstanceAs (FiniteDimensional ℝ N.Model)
  let f : N.Algebra →ₗ[ℝ] N.Algebra →ₗ[ℝ] N.Algebra := LieModule.toEnd ℝ N.Algebra N.Algebra
  let c : N.Algebra →L[ℝ] N.Algebra →L[ℝ] N.Algebra :=
    ((LinearMap.toContinuousLinearMap : (N.Algebra →ₗ[ℝ] N.Algebra) ≃ₗ[ℝ] _).toLinearMap
      ∘ₗ f).toContinuousLinearMap
  exact (c.continuous.comp continuous_fst).clm_apply continuous_snd

private theorem word_continuous (N : NilpotentLieGroup.{u,v})
    (w : NilpotentBCH.Word (FormalBCH.Two ℚ)) :
    Continuous (fun p : N.Algebra × N.Algebra =>
      w.eval (k := ℚ) (NilpotentBCH.inputMap p.1 p.2)) := by
  induction w with
  | letter a =>
    change Continuous (fun p : N.Algebra × N.Algebra =>
      (a 0 : ℝ) • p.1 + (a 1 : ℝ) • p.2)
    exact (continuous_fst.const_smul _).add (continuous_snd.const_smul _)
  | bracket a b ha hb =>
    exact (continuous_lie N).comp (ha.prodMk hb)

private theorem law_continuous (N : NilpotentLieGroup.{u,v}) (s : ℕ) :
    Continuous (fun p : N.Algebra × N.Algebra => BchPolynomialSpec.lawValue s p.1 p.2) := by
  change Continuous (fun p : N.Algebra × N.Algebra =>
    (NilpotentBCH.truncatedPolynomial ℚ s).eval (NilpotentBCH.inputMap p.1 p.2))
  generalize NilpotentBCH.truncatedPolynomial ℚ s = P
  induction P with
  | nil =>
    exact continuous_const
  | cons a P ih =>
    change Continuous (fun p : N.Algebra × N.Algebra =>
      (a.1 : ℝ) • a.2.eval (k := ℚ) (NilpotentBCH.inputMap p.1 p.2) +
        NilpotentBCH.Polynomial.eval (NilpotentBCH.inputMap p.1 p.2 : _ →ₗ[ℚ] _) P)
    exact ((word_continuous N a.2).const_smul _).add ih

private theorem exp_covering_at_cutoff
    (hexp : BchPolynomialSpec.exponentialStatement.{u,v})
    (hgroup : BchPolynomialSpec.groupStatement.{u})
    (hlocal : ExpDerivativeSpec.localInverseStatement.{u,v})
    (N : NilpotentLieGroup.{u,v}) (s : ℕ) (hs : N.lowerCentral (s + 1) = ⊥) :
    IsCoveringMap N.exp := by
  have hs' : LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra s = ⊥ := by
    simpa [NilpotentLieGroup.lowerCentral] using hs
  obtain ⟨ha, he, hi⟩ := hgroup s hs'
  let : Group N.Algebra :=
    { mul := BchPolynomialSpec.lawValue s
      mul_assoc := ha
      one := 0
      one_mul := fun x => (he x).1
      mul_one := fun x => (he x).2
      inv := Neg.neg
      inv_mul_cancel := fun x => (hi x).1 }
  let : IsTopologicalGroup N.Algebra :=
    { continuous_mul := law_continuous N s
      continuous_inv := continuous_neg }
  let f : N.Algebra →* N.G :=
    { toFun := N.exp
      map_mul' := hexp N s hs
      map_one' := by
        have h : N.exp 0 = N.exp 0 * N.exp 0 := by simpa only [(he 0).1] using hexp N s hs 0 0
        exact mul_left_cancel (show N.exp 0 * N.exp 0 = N.exp 0 * 1 by simpa using h.symm) }
  exact covering_of_hom f (hlocal N).isLocalHomeomorph

/-- Reduction of the global covering to the exponential and local-inverse interfaces. -/
theorem covering_of_localInverse
    (hexp : BchPolynomialSpec.exponentialStatement.{u,v})
    (hgroup : BchPolynomialSpec.groupStatement.{u})
    (hn : ExpDerivativeSpec.nilpotentAlgebraStatement.{u,v})
    (hlocal : ExpDerivativeSpec.localInverseStatement.{u,v}) :
    BchSpec.coveringStatement.{u,v} := by
  intro N
  obtain ⟨s, hs⟩ := exists_cutoff hn N
  exact exp_covering_at_cutoff hexp hgroup hlocal N s hs

theorem diffeomorphism_of_localInverse
    (hc : BchSpec.coveringStatement.{u,v})
    (hlocal : ExpDerivativeSpec.localInverseStatement.{u,v}) :
    BchSpec.diffeomorphismStatement.{u,v} := by
  intro N
  let _ : LocallyPathConnectedSpace N.G := ChartedSpace.locallyPathConnectedSpace N.Model N.G
  have hright : Surjective N.exp := by
    obtain ⟨s, hs⟩ := (hc N).existsUnique_continuousMap_lifts (ContinuousMap.id N.G)
      (N.exp 0) (0 : N.Algebra) rfl
    exact fun g => ⟨s g, congrFun hs.1.2 g⟩
  have hbij : Bijective (show N.Model → N.G from N.exp) :=
    ⟨injective_of_covering (E := N.Algebra) (hc N) (0 : N.Algebra), hright⟩
  let e := (hlocal N).diffeomorphOfBijective hbij
  have hlog : (show N.G → N.Model from N.log) = e.symm :=
    invFun_eq_of_injective_of_rightInverse hbij.1 e.right_inv
  refine ⟨leftInverse_invFun hbij.1, rightInverse_invFun hbij.2, (hlocal N).contMDiff, ?_⟩
  rw [hlog]
  exact e.symm.contMDiff

theorem coordinateLaw_of_diffeomorphism
    (hexp : BchPolynomialSpec.exponentialStatement.{u,v})
    (hd : BchSpec.diffeomorphismStatement.{u,v}) : BchSpec.coordinateLawStatement.{u,v} := by
  intro N s hs g h
  have law := hexp N s hs (N.log g) (N.log h)
  rw [(hd N).2.1 g, (hd N).2.1 h] at law
  rw [← law, (hd N).1]

theorem integerPower_of_oneParameter
    (hparam : ExpDerivativeSpec.oneParameterStatement.{u,v})
    (hd : BchSpec.diffeomorphismStatement.{u,v}) : BchSpec.integerPowerStatement.{u,v} := by
  intro N g z
  let f : Multiplicative ℝ →* N.G := MonoidHom.mk'
    (fun t => N.exp (t.toAdd • N.log g))
    (fun t u => (hparam N (N.log g)).2 t.toAdd u.toAdd)
  have h := map_zpow f (Multiplicative.ofAdd (1 : ℝ)) z
  change N.exp ((z • (1 : ℝ)) • N.log g) = N.exp ((1 : ℝ) • N.log g) ^ z at h
  rw [zsmul_one, one_smul, (hd N).2.1 g] at h
  exact h


private theorem law_mem (N : NilpotentLieGroup.{u,v}) (S : LieSubalgebra ℝ N.Algebra)
    (s : ℕ) {x y : N.Algebra} (hx : x ∈ S) (hy : y ∈ S) :
    BchPolynomialSpec.lawValue s x y ∈ S := by
  have hw : ∀ w : NilpotentBCH.Word (FormalBCH.Two ℚ),
      w.eval (k := ℚ) (NilpotentBCH.inputMap x y) ∈ S := by
    intro w
    induction w with
    | letter a =>
      change (a 0 : ℝ) • x + (a 1 : ℝ) • y ∈ S
      exact S.add_mem (S.smul_mem _ hx) (S.smul_mem _ hy)
    | bracket a b ha hb =>
      exact S.lie_mem ha hb
  change (NilpotentBCH.truncatedPolynomial ℚ s).eval (NilpotentBCH.inputMap x y) ∈ S
  generalize NilpotentBCH.truncatedPolynomial ℚ s = P
  induction P with
  | nil => exact S.zero_mem
  | cons a P ih =>
    exact S.add_mem (S.smul_mem (a.1 : ℝ) (hw a.2)) ih

theorem subalgebra_of_diffeomorphism
    (hexp : BchPolynomialSpec.exponentialStatement.{u,v})
    (hgroup : BchPolynomialSpec.groupStatement.{u})
    (hn : ExpDerivativeSpec.nilpotentAlgebraStatement.{u,v})
    (hd : BchSpec.diffeomorphismStatement.{u,v}) :
    BchSpec.subalgebraStatement.{u,v} := by
  intro N S
  obtain ⟨s, hs⟩ := exists_cutoff hn N
  have hs' : LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra s = ⊥ := by
    simpa [NilpotentLieGroup.lowerCentral] using hs
  obtain ⟨_, he, hi⟩ := hgroup s hs'
  have hzero : N.exp 0 = 1 := by
    have h := hexp N s hs 0 0
    rw [(he 0).1] at h
    exact mul_left_cancel (show N.exp 0 * N.exp 0 = N.exp 0 * 1 by simpa using h.symm)
  let H : Subgroup N.G :=
    { carrier := N.exp '' (S : Set N.Algebra)
      one_mem' := ⟨0, S.zero_mem, hzero⟩
      mul_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨_, law_mem N S s hx hy, hexp N s hs x y⟩
      inv_mem' := by
        rintro _ ⟨x, hx, rfl⟩
        refine ⟨-x, S.neg_mem hx, (inv_eq_of_mul_eq_one_left ?_).symm⟩
        rw [← hexp N s hs, (hi x).1, hzero] }
  have image_eq : (H : Set N.G) = N.log ⁻¹' (S : Set N.Algebra) := by
    ext g
    change g ∈ N.exp '' (S : Set N.Algebra) ↔ N.log g ∈ S
    constructor
    · rintro ⟨x, hx, rfl⟩
      rwa [(hd N).1]
    · exact fun hg => ⟨N.log g, hg, (hd N).2.1 g⟩
  let _ : FiniteDimensional ℝ N.Algebra := inferInstanceAs (FiniteDimensional ℝ N.Model)
  have hclosed : IsClosed (S : Set N.Algebra) :=
    S.toSubmodule.closed_of_finiteDimensional
  have hconvex : Convex ℝ (S : Set N.Algebra) := S.toSubmodule.convex
  exact ⟨H, rfl, image_eq ▸ hclosed.preimage (hd N).2.2.2.continuous,
    (hconvex.isConnected ⟨0, S.zero_mem⟩).image N.exp (hd N).2.2.1.continuous.continuousOn⟩


private def idealProjection {L : Type u} [LieRing L] [LieAlgebra ℝ L] (I : LieIdeal ℝ L) :
    L →ₗ⁅ℝ⁆ L ⧸ I where
  toLinearMap := I.toSubmodule.mkQ
  map_lie' := by intros; rfl

private theorem quotient_cutoff {L : Type u} [LieRing L] [LieAlgebra ℝ L]
    (I : LieIdeal ℝ L) {s : ℕ} (hs : LieModule.lowerCentralSeries ℝ L L s = ⊥) :
    LieModule.lowerCentralSeries ℝ (L ⧸ I) (L ⧸ I) s = ⊥ := by
  have hq : Surjective (idealProjection I) := Quot.mk_surjective
  rw [← LieIdeal.lowerCentralSeries_map_eq s hq, hs, LieIdeal.map_eq_bot_iff]
  exact bot_le

@[instance_reducible]
private noncomputable def lawGroup {L : Type u} [LieRing L] [LieAlgebra ℝ L]
    (hg : BchPolynomialSpec.groupStatement.{u}) (s : ℕ)
    (hs : LieModule.lowerCentralSeries ℝ L L s = ⊥) : Group L where
  mul := BchPolynomialSpec.lawValue s
  mul_assoc := (hg s hs).1
  one := 0
  one_mul := fun x => ((hg s hs).2.1 x).1
  mul_one := fun x => ((hg s hs).2.1 x).2
  inv := Neg.neg
  inv_mul_cancel := fun x => ((hg s hs).2.2 x).1

private noncomputable def quotientHom
    (hcoord : BchSpec.coordinateLawStatement.{u,v})
    (hnat : BchPolynomialSpec.naturalityStatement.{u,u})
    (N : NilpotentLieGroup.{u,v}) (I : LieIdeal ℝ N.Algebra) (s : ℕ)
    (hs : N.lowerCentral (s + 1) = ⊥) [Group (N.Algebra ⧸ I)]
    (hmul : ∀ x y : N.Algebra ⧸ I, x * y = BchPolynomialSpec.lawValue s x y) :
    N.G →* (N.Algebra ⧸ I) := by
  have hs' : LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra s = ⊥ := by
    simpa [NilpotentLieGroup.lowerCentral] using hs
  refine MonoidHom.mk' (fun g => idealProjection I (N.log g)) ?_
  intro g h
  rw [hcoord N s hs, hmul]
  exact hnat s s hs' (quotient_cutoff I hs') (idealProjection I) (N.log g) (N.log h)

private theorem projection_eq_zero_iff
    (N : NilpotentLieGroup.{u,v}) (I : LieIdeal ℝ N.Algebra)
    (hd : BchSpec.diffeomorphismStatement.{u,v}) (g : N.G) :
    idealProjection I (N.log g) = 0 ↔ g ∈ N.exp '' (I : Set N.Algebra) := by
  change ((Submodule.Quotient.mk (N.log g) : N.Algebra ⧸ I.toSubmodule) = 0) ↔ _
  rw [Submodule.Quotient.mk_eq_zero I.toSubmodule]
  constructor
  · exact fun hg => ⟨N.log g, hg, (hd N).2.1 g⟩
  · rintro ⟨x, hx, rfl⟩
    rwa [(hd N).1]

theorem ideal_of_diffeomorphism
    (hsub : BchSpec.subalgebraStatement.{u,v})
    (hcoord : BchSpec.coordinateLawStatement.{u,v})
    (hg : BchPolynomialSpec.groupStatement.{u})
    (hnat : BchPolynomialSpec.naturalityStatement.{u,u})
    (hn : ExpDerivativeSpec.nilpotentAlgebraStatement.{u,v})
    (hd : BchSpec.diffeomorphismStatement.{u,v}) : BchSpec.idealStatement.{u,v} := by
  intro N I
  obtain ⟨s, hs⟩ := exists_cutoff hn N
  have hs' : LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra s = ⊥ := by
    simpa [NilpotentLieGroup.lowerCentral] using hs
  let : Group (N.Algebra ⧸ I) := lawGroup hg s (quotient_cutoff I hs')
  let f := quotientHom hcoord hnat N I s hs (fun _ _ => rfl)
  obtain ⟨H, hH, hc, hconn⟩ := hsub N I.toLieSubalgebra
  have heq : H = f.ker := by
    ext g
    change g ∈ (H : Set N.G) ↔ idealProjection I (N.log g) = 0
    rw [hH]
    exact (projection_eq_zero_iff N I hd g).symm
  exact ⟨H, hH, heq ▸ inferInstanceAs f.ker.Normal, hc, hconn⟩

theorem quotient_of_diffeomorphism
    (hcoord : BchSpec.coordinateLawStatement.{u,v})
    (hg : BchPolynomialSpec.groupStatement.{u})
    (hnat : BchPolynomialSpec.naturalityStatement.{u,u})
    (hn : ExpDerivativeSpec.nilpotentAlgebraStatement.{u,v})
    (hd : BchSpec.diffeomorphismStatement.{u,v}) : BchSpec.quotientStatement.{u,v} := by
  intro N I H hnormal hH
  obtain ⟨s, hs⟩ := exists_cutoff hn N
  have hs' : LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra s = ⊥ := by
    simpa [NilpotentLieGroup.lowerCentral] using hs
  let : TopologicalSpace (N.Algebra ⧸ I) :=
    inferInstanceAs (TopologicalSpace (N.Algebra ⧸ I.toSubmodule))
  let : Group (N.Algebra ⧸ I) := lawGroup hg s (quotient_cutoff I hs')
  let f := quotientHom hcoord hnat N I s hs (fun _ _ => rfl)
  have heq : H = f.ker := by
    ext g
    change g ∈ (H : Set N.G) ↔ idealProjection I (N.log g) = 0
    rw [hH]
    exact (projection_eq_zero_iff N I hd g).symm
  have hq : Surjective (idealProjection I) := Quot.mk_surjective
  have hsurj : Surjective f := hq.comp (hd N).1.surjective
  let e := QuotientGroup.liftEquiv H hsurj heq
  have hcomp : (e : N.G ⧸ H → N.Algebra ⧸ I) ∘ QuotientGroup.mk = f := rfl
  let expHomeo : N.Algebra ≃ₜ N.G :=
    ⟨⟨N.exp, N.log, (hd N).1, (hd N).2.1⟩, (hd N).2.2.1.continuous, (hd N).2.2.2.continuous⟩
  have hlog : IsOpenMap N.log := expHomeo.symm.isOpenMap
  have hc : Continuous e :=
    (QuotientGroup.isQuotientMap_mk H).continuous_iff.mpr <| hcomp.symm ▸
      I.toSubmodule.continuous_mkQ.comp (hd N).2.2.2.continuous
  have ho : IsOpenMap e :=
    IsOpenMap.of_comp (QuotientGroup.isQuotientMap_mk H).continuous
      (QuotientGroup.isQuotientMap_mk H).surjective <| hcomp.symm ▸
        I.toSubmodule.isOpenMap_mkQ.comp hlog
  refine ⟨e.toEquiv.toHomeomorphOfContinuousOpen hc ho, fun g => rfl, ?_⟩
  intro t ht a b
  obtain ⟨g, rfl⟩ := (QuotientGroup.isQuotientMap_mk H).surjective a
  obtain ⟨h, rfl⟩ := (QuotientGroup.isQuotientMap_mk H).surjective b
  have ht' : LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra t = ⊥ := by
    simpa [NilpotentLieGroup.lowerCentral] using ht
  change idealProjection I (N.log (g * h)) =
    BchPolynomialSpec.lawValue t (idealProjection I (N.log g)) (idealProjection I (N.log h))
  rw [hcoord N t ht]
  exact hnat t t ht' (quotient_cutoff I ht') (idealProjection I) (N.log g) (N.log h)


private theorem law_one {L : Type u} [LieRing L] [LieAlgebra ℝ L]
    (hfirst : BchPolynomialSpec.firstTermsStatement.{u}) (x y : L) :
    BchPolynomialSpec.lawValue 1 x y = x + y := by
  obtain ⟨h₀, h₁, _⟩ := hfirst x y
  change (NilpotentBCH.coefficientPolynomial ℚ 0).eval (NilpotentBCH.inputMap x y) = 0 at h₀
  change (NilpotentBCH.coefficientPolynomial ℚ 1).eval (NilpotentBCH.inputMap x y) = x + y at h₁
  unfold BchPolynomialSpec.lawValue NilpotentBCH.product NilpotentBCH.truncatedPolynomial
  rw [show List.range (1 + 1) = [0, 1] by decide]
  simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil, NilpotentBCH.Polynomial.eval,
    List.map_append, List.sum_append] using congrArg₂ (· + ·) h₀ h₁ |>.trans (zero_add _)

private theorem law_of_lie_eq_zero {L : Type u} [LieRing L] [LieAlgebra ℝ L]
    (hfirst : BchPolynomialSpec.firstTermsStatement.{u})
    (hnat : BchPolynomialSpec.naturalityStatement.{u,u})
    {s : ℕ} (hs : LieModule.lowerCentralSeries ℝ L L s = ⊥)
    {x y : L} (hxy : ⁅x, y⁆ = 0) : BchPolynomialSpec.lawValue s x y = x + y := by
  let A := LieSubalgebra.lieSpan ℝ L ({x, y} : Set L)
  have hab : IsLieAbelian A := by
    apply LieSubalgebra.isLieAbelian_lieSpan_iff.mpr
    intro a ha b hb
    simp only [mem_insert_iff, mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact lie_self _
    · exact hxy
    · rw [← lie_skew, hxy, neg_zero]
    · exact lie_self _
  have hA := (LieModule.trivial_iff_lower_central_eq_bot (R := ℝ) (L := A) (M := A)).mp hab
  let a : A := ⟨x, LieSubalgebra.subset_lieSpan (by simp)⟩
  let b : A := ⟨y, LieSubalgebra.subset_lieSpan (by simp)⟩
  have h := hnat 1 s hA hs A.incl a b
  rw [law_one hfirst, map_add] at h
  exact h.symm

/-- The Lie bracket inclusion implies the group commutator inclusion by
projecting to the BCH law of the quotient Lie algebra. -/
theorem commutator_le_of_lie
    (hcoord : BchSpec.coordinateLawStatement.{u,v})
    (hg : BchPolynomialSpec.groupStatement.{u})
    (hfirst : BchPolynomialSpec.firstTermsStatement.{u})
    (hnat : BchPolynomialSpec.naturalityStatement.{u,u})
    (hn : ExpDerivativeSpec.nilpotentAlgebraStatement.{u,v})
    (hd : BchSpec.diffeomorphismStatement.{u,v})
    (N : NilpotentLieGroup.{u,v}) (H K M : Subgroup N.G)
    (S T : LieSubalgebra ℝ N.Algebra) (U : LieIdeal ℝ N.Algebra)
    (hH : (H : Set N.G) = N.exp '' (S : Set N.Algebra))
    (hK : (K : Set N.G) = N.exp '' (T : Set N.Algebra))
    (hM : (M : Set N.G) = N.exp '' (U : Set N.Algebra))
    (hbr : ∀ ⦃x y : N.Algebra⦄, x ∈ S → y ∈ T → ⁅x, y⁆ ∈ U) :
    ⁅H, K⁆ ≤ M := by
  obtain ⟨s, hs⟩ := exists_cutoff hn N
  have hs' : LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra s = ⊥ := by
    simpa [NilpotentLieGroup.lowerCentral] using hs
  have hU := quotient_cutoff U hs'
  let : Group (N.Algebra ⧸ U) := lawGroup hg s hU
  let f := quotientHom hcoord hnat N U s hs (fun _ _ => rfl)
  apply Subgroup.commutator_le.mpr
  intro g hg' h hh'
  change g ∈ (H : Set N.G) at hg'
  change h ∈ (K : Set N.G) at hh'
  rw [hH] at hg'
  rw [hK] at hh'
  obtain ⟨x, hx, rfl⟩ := hg'
  obtain ⟨y, hy, rfl⟩ := hh'
  have hp : ⁅idealProjection U x, idealProjection U y⁆ = 0 := by
    rw [← LieHom.map_lie]
    exact (Submodule.Quotient.mk_eq_zero U.toSubmodule).mpr (hbr hx hy)
  have hfp : ∀ z, f (N.exp z) = idealProjection U z := by
    intro z
    change idealProjection U (N.log (N.exp z)) = idealProjection U z
    rw [(hd N).1]
  have hcomm : f ⁅N.exp x, N.exp y⁆ = 1 := by
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, hfp, hfp]
    change BchPolynomialSpec.lawValue s _ _ = BchPolynomialSpec.lawValue s _ _
    rw [law_of_lie_eq_zero hfirst hnat hU hp,
      law_of_lie_eq_zero hfirst hnat hU (by rw [← lie_skew, hp, neg_zero]), add_comm]
  change ⁅N.exp x, N.exp y⁆ ∈ (M : Set N.G)
  rw [hM, ← projection_eq_zero_iff N U hd]
  exact hcomm


/-- The upper inclusion in the ideal commutator identity. -/
theorem idealCommutator_le
    (hcoord : BchSpec.coordinateLawStatement.{u,v})
    (hg : BchPolynomialSpec.groupStatement.{u})
    (hfirst : BchPolynomialSpec.firstTermsStatement.{u})
    (hnat : BchPolynomialSpec.naturalityStatement.{u,u})
    (hn : ExpDerivativeSpec.nilpotentAlgebraStatement.{u,v})
    (hd : BchSpec.diffeomorphismStatement.{u,v})
    (N : NilpotentLieGroup.{u,v}) (I : LieIdeal ℝ N.Algebra) (H M : Subgroup N.G)
    (hH : (H : Set N.G) = N.exp '' (I : Set N.Algebra))
    (hM : (M : Set N.G) =
      N.exp '' (↑⁅(⊤ : LieIdeal ℝ N.Algebra), I⁆ : Set N.Algebra)) :
    ⁅(⊤ : Subgroup N.G), H⁆ ≤ M := by
  have ht : ((⊤ : Subgroup N.G) : Set N.G) =
      N.exp '' ((⊤ : LieSubalgebra ℝ N.Algebra) : Set N.Algebra) := by
    ext g
    constructor
    · intro _
      exact ⟨N.log g, LieSubalgebra.mem_top _, (hd N).2.1 g⟩
    · intro _
      exact Subgroup.mem_top _
  exact commutator_le_of_lie hcoord hg hfirst hnat hn hd N ⊤ H M ⊤ I.toLieSubalgebra _
    ht hH hM (by
      intro x y _ hy
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) hy)

theorem exponentiateFiltration_of_diffeomorphism
    (hcoord : BchSpec.coordinateLawStatement.{u,v})
    (hg : BchPolynomialSpec.groupStatement.{u})
    (hfirst : BchPolynomialSpec.firstTermsStatement.{u})
    (hnat : BchPolynomialSpec.naturalityStatement.{u,u})
    (hn : ExpDerivativeSpec.nilpotentAlgebraStatement.{u,v})
    (hd : BchSpec.diffeomorphismStatement.{u,v})
    (hsub : BchSpec.subalgebraStatement.{u,v}) :
    BchSpec.exponentiateFiltrationStatement.{u,v} := by
  classical
  intro N k L
  choose H hH hc hconn using fun i => hsub N (L.layer i)
  obtain ⟨s, hs⟩ := exists_cutoff hn N
  have hs' : LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra s = ⊥ := by
    simpa [NilpotentLieGroup.lowerCentral] using hs
  have hzero : N.exp 0 = 1 := by
    apply (show Injective N.log from (hd N).2.1.injective)
    rw [(hd N).1]
    have he := hcoord N s hs 1 (N.exp 0)
    rw [one_mul, (hd N).1] at he
    rw [((hg s hs').2.1 _).2] at he
    exact he
  have htop : ∀ i, L.layer i = ⊤ → H i = ⊤ := by
    intro i hi
    ext g
    change g ∈ (H i : Set N.G) ↔ g ∈ (⊤ : Subgroup N.G)
    rw [hH i, hi]
    exact ⟨fun _ => Subgroup.mem_top _, fun _ => ⟨N.log g, LieSubalgebra.mem_top _, (hd N).2.1 g⟩⟩
  have hid : ∀ j, ∃ I : LieIdeal ℝ N.Algebra,
      (I : Set N.Algebra) = (L.layer j : Set N.Algebra) := by
    intro j
    refine ⟨{ (L.layer j).toSubmodule with lie_mem := ?_ }, rfl⟩
    intro x y hy
    have hx : x ∈ L.layer 0 := L.layer_zero.symm ▸ LieSubalgebra.mem_top _
    change ⁅x, y⁆ ∈ L.layer j
    simpa only [zero_add] using L.bracket_mem 0 j hx hy
  let F : FilteredLieGroup N k :=
    { layer := H
      layer_zero := htop 0 L.layer_zero
      layer_one := htop 1 L.layer_one
      decreasing := by
        intro i j hij g hg'
        change g ∈ (H j : Set N.G) at hg'
        change g ∈ (H i : Set N.G)
        rw [hH j] at hg'
        rw [hH i]
        obtain ⟨x, hx, rfl⟩ := hg'
        exact ⟨x, L.decreasing hij hx, rfl⟩
      trivial := by
        intro i hi
        apply le_antisymm _ bot_le
        intro g hmem
        change g ∈ (H i : Set N.G) at hmem
        rw [hH i, L.trivial i hi] at hmem
        obtain ⟨x, hx, rfl⟩ := hmem
        change x ∈ (⊥ : LieSubalgebra ℝ N.Algebra) at hx
        rw [LieSubalgebra.mem_bot] at hx
        rw [hx, hzero]
        exact (⊥ : Subgroup N.G).one_mem
      commutator_le := by
        intro i j
        obtain ⟨I, hI⟩ := hid (i + j)
        exact commutator_le_of_lie hcoord hg hfirst hnat hn hd N
          (H i) (H j) (H (i + j)) (L.layer i) (L.layer j) I
          (hH i) (hH j) (by rw [hI]; exact hH (i + j))
          (by
            intro x y hx hy
            change ⁅x, y⁆ ∈ (I : Set N.Algebra)
            rw [hI]
            exact L.bracket_mem i j hx hy)
      closed := hc
      connected := hconn }
  refine ⟨F, fun i => ⟨hH i, ?_⟩⟩
  ext x
  change N.exp x ∈ (H i : Set N.G) ↔ x ∈ L.layer i
  rw [hH i]
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact (hd N).1.injective hxy ▸ hy
  · exact fun hx => ⟨x, hx, rfl⟩


private theorem word_eval_scale {L : Type u} [LieRing L] [LieAlgebra ℝ L]
    (w : NilpotentBCH.Word (FormalBCH.Two ℚ)) (r : ℝ) (x y : L) :
    w.eval (k := ℚ) (NilpotentBCH.inputMap (r • x) (r • y)) =
      r ^ w.length • w.eval (k := ℚ) (NilpotentBCH.inputMap x y) := by
  induction w with
  | letter a =>
    change (a 0 : ℝ) • (r • x) + (a 1 : ℝ) • (r • y) =
      r ^ 1 • ((a 0 : ℝ) • x + (a 1 : ℝ) • y)
    simp only [pow_one, smul_add, smul_comm (a 0 : ℝ) r, smul_comm (a 1 : ℝ) r]
  | bracket a b ha hb =>
    simp only [NilpotentBCH.Word.eval, NilpotentBCH.Word.length, ha, hb, pow_add,
      smul_lie, lie_smul, smul_smul, mul_comm]

private noncomputable def part {L : Type u} [LieRing L] [LieAlgebra ℝ L]
    (n : ℕ) (x y : L) : L :=
  (NilpotentBCH.coefficientPolynomial ℚ n).eval (NilpotentBCH.inputMap x y)

private theorem part_scale {L : Type u} [LieRing L] [LieAlgebra ℝ L]
    (n : ℕ) (r : ℝ) (x y : L) : part n (r • x) (r • y) = r ^ n • part n x y := by
  have hh := (NilpotentBCH.coefficient_spec ℚ n).1
  unfold part
  generalize NilpotentBCH.coefficientPolynomial ℚ n = P at hh ⊢
  induction P with
  | nil => simp [NilpotentBCH.Polynomial.eval]
  | cons a P ih =>
    have ha := hh a (List.mem_cons_self ..)
    have htail : NilpotentBCH.Polynomial.Homogeneous P n := fun b hb => hh b (List.mem_cons_of_mem _ hb)
    change (a.1 : ℝ) • a.2.eval (k := ℚ) (NilpotentBCH.inputMap (r • x) (r • y)) +
        NilpotentBCH.Polynomial.eval (NilpotentBCH.inputMap (r • x) (r • y)) P =
      r ^ n • ((a.1 : ℝ) • a.2.eval (k := ℚ) (NilpotentBCH.inputMap x y) +
        NilpotentBCH.Polynomial.eval (NilpotentBCH.inputMap x y) P)
    rw [word_eval_scale, ha, ih htail, smul_add, smul_comm (a.1 : ℝ) (r ^ n)]

private theorem law_sum {L : Type u} [LieRing L] [LieAlgebra ℝ L]
    (s : ℕ) (x y : L) :
    BchPolynomialSpec.lawValue s x y = ∑ j ∈ Finset.range (s + 1), part j x y := by
  change NilpotentBCH.Polynomial.eval (NilpotentBCH.inputMap x y)
    ((List.range (s + 1)).flatMap (NilpotentBCH.coefficientPolynomial ℚ)) = _
  rw [NilpotentBCH.Polynomial.eval_flatMap]
  simpa only [List.toFinset_range, part] using (List.sum_toFinset (fun j => part j x y) List.nodup_range).symm

/-- If the two radial lines commute in the polynomial group, the quadratic
coefficient of their scaled BCH products gives the zero bracket. -/
private theorem lie_eq_zero_of_law_commutes {L : Type u} [LieRing L] [LieAlgebra ℝ L]
    (hfirst : BchPolynomialSpec.firstTermsStatement.{u})
    (s : ℕ) (hs : 2 ≤ s) {x y : L}
    (hcomm : ∀ r : ℝ,
      BchPolynomialSpec.lawValue s (r • x) (r • y) =
        BchPolynomialSpec.lawValue s (r • y) (r • x)) : ⁅x, y⁆ = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
  intro f
  let p (a b : L) : Polynomial ℝ :=
    ∑ j ∈ Finset.range (s + 1), Polynomial.monomial j (f (part j a b))
  have hp : p x y = p y x := by
    apply Polynomial.funext
    intro r
    have h := congrArg f (hcomm r)
    simp only [law_sum, map_sum, part_scale, map_smul, smul_eq_mul] at h
    simpa only [p, Polynomial.eval_finsetSum, Polynomial.eval_monomial, mul_comm] using h
  have hcoeff (a b : L) : (p a b).coeff 2 = f (part 2 a b) := by
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single 2]
    · simp
    · intro j _ hj
      simp [hj]
    · intro h
      exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hs))).elim
  have h := congrArg (fun p : Polynomial ℝ => p.coeff 2) hp
  change (p x y).coeff 2 = (p y x).coeff 2 at h
  rw [hcoeff, hcoeff] at h
  have hxy : part 2 x y = (2 : ℝ)⁻¹ • ⁅x, y⁆ := (hfirst x y).2.2
  have hyx : part 2 y x = (2 : ℝ)⁻¹ • ⁅y, x⁆ := (hfirst y x).2.2
  rw [hxy, hyx, ← lie_skew y x, map_smul, map_smul, map_neg] at h
  change (2 : ℝ)⁻¹ * f ⁅x, y⁆ = (2 : ℝ)⁻¹ * - f ⁅x, y⁆ at h
  linarith


theorem bracketBridge_of_diffeomorphism
    (hcoord : BchSpec.coordinateLawStatement.{u,v})
    (hg : BchPolynomialSpec.groupStatement.{u})
    (hfirst : BchPolynomialSpec.firstTermsStatement.{u})
    (hnat : BchPolynomialSpec.naturalityStatement.{u,u})
    (hn : ExpDerivativeSpec.nilpotentAlgebraStatement.{u,v})
    (hd : BchSpec.diffeomorphismStatement.{u,v}) : BchSpec.bracketBridgeStatement.{u,v} := by
  intro N H K M S T U hH hK hM
  refine ⟨?_, commutator_le_of_lie hcoord hg hfirst hnat hn hd N H K M S T U hH hK hM⟩
  intro hincl x y hx hy
  obtain ⟨t, ht⟩ := exists_cutoff hn N
  let s := max 2 t
  have ht' : LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra t = ⊥ := by
    simpa [NilpotentLieGroup.lowerCentral] using ht
  have hs' : LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra s = ⊥ :=
    eq_bot_iff.mpr <| ht' ▸ LieModule.antitone_lowerCentralSeries ℝ N.Algebra N.Algebra
      (le_max_right 2 t)
  have hs : N.lowerCentral (s + 1) = ⊥ := by
    simpa [NilpotentLieGroup.lowerCentral] using hs'
  let : Group (N.Algebra ⧸ U) := lawGroup hg s (quotient_cutoff U hs')
  let f := quotientHom hcoord hnat N U s hs (fun _ _ => rfl)
  have hcomm (r : ℝ) :
      BchPolynomialSpec.lawValue s (r • idealProjection U x) (r • idealProjection U y) =
        BchPolynomialSpec.lawValue s (r • idealProjection U y) (r • idealProjection U x) := by
    have hx' : N.exp (r • x) ∈ H := by
      change N.exp (r • x) ∈ (H : Set N.G)
      rw [hH]
      exact ⟨r • x, S.smul_mem r hx, rfl⟩
    have hy' : N.exp (r • y) ∈ K := by
      change N.exp (r • y) ∈ (K : Set N.G)
      rw [hK]
      exact ⟨r • y, T.smul_mem r hy, rfl⟩
    have hm := hincl (Subgroup.commutator_mem_commutator hx' hy')
    change ⁅N.exp (r • x), N.exp (r • y)⁆ ∈ (M : Set N.G) at hm
    rw [hM, ← projection_eq_zero_iff N U hd] at hm
    change f ⁅N.exp (r • x), N.exp (r • y)⁆ = 1 at hm
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at hm
    change BchPolynomialSpec.lawValue s
        (idealProjection U (N.log (N.exp (r • x)))) (idealProjection U (N.log (N.exp (r • y)))) =
      BchPolynomialSpec.lawValue s
        (idealProjection U (N.log (N.exp (r • y)))) (idealProjection U (N.log (N.exp (r • x)))) at hm
    simpa only [(hd N).1 x, (hd N).1 y, show ∀ z, N.log (N.exp z) = z from (hd N).1,
      map_smul] using hm
  have hz := lie_eq_zero_of_law_commutes hfirst s (le_max_left 2 t) hcomm
  rw [← LieHom.map_lie] at hz
  exact (Submodule.Quotient.mk_eq_zero U.toSubmodule).mp hz


private theorem part_continuous (N : NilpotentLieGroup.{u,v}) (j : ℕ) :
    Continuous (fun p : N.Algebra × N.Algebra => part j p.1 p.2) := by
  unfold part
  generalize NilpotentBCH.coefficientPolynomial ℚ j = P
  induction P with
  | nil => exact continuous_const
  | cons a P ih =>
    change Continuous (fun p : N.Algebra × N.Algebra =>
      (a.1 : ℝ) • a.2.eval (k := ℚ) (NilpotentBCH.inputMap p.1 p.2) +
        NilpotentBCH.Polynomial.eval (NilpotentBCH.inputMap p.1 p.2 : _ →ₗ[ℚ] _) P)
    exact ((word_continuous N a.2).const_smul _).add ih

private noncomputable def scaledCorrection {L : Type u} [LieRing L] [LieAlgebra ℝ L]
    (s : ℕ) (t : ℝ) (x y : L) : L :=
  ∑ j ∈ Finset.range (s - 1), t ^ j • part (j + 2) x y

private theorem scaledCorrection_continuous (N : NilpotentLieGroup.{u,v}) (s : ℕ) :
    Continuous (fun p : ℝ × (N.Algebra × N.Algebra) =>
      scaledCorrection s p.1 p.2.1 p.2.2) := by
  unfold scaledCorrection
  exact continuous_finsetSum _ fun j _ =>
    (continuous_fst.pow j).smul ((part_continuous N (j + 2)).comp continuous_snd)

private theorem scaledCorrection_zero {L : Type u} [LieRing L] [LieAlgebra ℝ L]
    (hfirst : BchPolynomialSpec.firstTermsStatement.{u})
    {s : ℕ} (hs : 2 ≤ s) (x y : L) :
    scaledCorrection s 0 x y = (2 : ℝ)⁻¹ • ⁅x, y⁆ := by
  unfold scaledCorrection
  rw [Finset.sum_eq_single 0]
  · simpa only [pow_zero, one_smul, zero_add, part] using (hfirst x y).2.2
  · intro j _ hj
    simp [zero_pow hj]
  · simp only [Finset.mem_range, not_lt]
    omega

private theorem law_scaled {L : Type u} [LieRing L] [LieAlgebra ℝ L]
    (hfirst : BchPolynomialSpec.firstTermsStatement.{u})
    {s : ℕ} (hs : 2 ≤ s) (t : ℝ) (x y : L) :
    BchPolynomialSpec.lawValue s (t • x) (t • y) =
      t • (x + y + t • scaledCorrection s t x y) := by
  have h0 : part 0 x y = 0 := (hfirst x y).1
  have h1 : part 1 x y = x + y := (hfirst x y).2.1
  have hs₁ : s + 1 = (s - 1 + 1) + 1 := by omega
  rw [law_sum, hs₁, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [part_scale, h0, h1, smul_zero, add_zero, zero_add, pow_one, scaledCorrection,
    smul_add, Finset.smul_sum, smul_smul]
  rw [add_comm]
  apply congrArg₂ (· + ·) rfl
  apply Finset.sum_congr rfl
  intro j _
  simp only [pow_succ]; ring_nf

private theorem exists_cutoff_ge_two (hn : ExpDerivativeSpec.nilpotentAlgebraStatement.{u,v})
    (N : NilpotentLieGroup.{u,v}) : ∃ s ≥ 2, N.lowerCentral (s + 1) = ⊥ := by
  obtain ⟨s, hs⟩ := exists_cutoff hn N
  have hs' : LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra s = ⊥ := by
    simpa [NilpotentLieGroup.lowerCentral] using hs
  refine ⟨max 2 s, le_max_left .., ?_⟩
  have h := LieModule.antitone_lowerCentralSeries ℝ N.Algebra N.Algebra (le_max_right 2 s)
  rw [hs', le_bot_iff] at h
  simpa [NilpotentLieGroup.lowerCentral] using h


set_option maxHeartbeats 300000 in
/-- The commutator of two radial curves has quadratic leading term the Lie bracket. -/
theorem commutator_quadratic
    (hcoord : BchSpec.coordinateLawStatement.{u,v})
    (hg : BchPolynomialSpec.groupStatement.{u})
    (hfirst : BchPolynomialSpec.firstTermsStatement.{u})
    (hd : BchSpec.diffeomorphismStatement.{u,v})
    (N : NilpotentLieGroup.{u,v}) {s : ℕ} (hs : 2 ≤ s)
    (hs₀ : N.lowerCentral (s + 1) = ⊥) (x y : N.Algebra) :
    ∃ c : ℝ → N.Algebra, Continuous c ∧ c 0 = ⁅x, y⁆ ∧
      ∀ t : ℝ, N.log ⁅N.exp (t • x), N.exp (t • y)⁆ = t ^ 2 • c t := by
  have hs' : LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra s = ⊥ := by
    simpa [NilpotentLieGroup.lowerCentral] using hs₀
  have hlog1 : N.log 1 = 0 := by
    have he := hcoord N s hs₀ 1 (N.exp 0)
    rw [one_mul, (hd N).1, ((hg s hs').2.1 _).2] at he
    exact he.symm
  have hinv (z : N.Algebra) : (N.exp z)⁻¹ = N.exp (-z) := by
    symm
    apply eq_inv_of_mul_eq_one_left
    apply (hd N).2.1.injective
    rw [hcoord N s hs₀, (hd N).1, (hd N).1, ((hg s hs').2.2 z).1, hlog1]
  let a (t : ℝ) := x + y + t • scaledCorrection s t x y
  let b (t : ℝ) := a t + -x + t • scaledCorrection s t (a t) (-x)
  let c (t : ℝ) := scaledCorrection s t x y + scaledCorrection s t (a t) (-x) +
    scaledCorrection s t (b t) (-y)
  have hQ := scaledCorrection_continuous N s
  have hc₁ : Continuous (fun t : ℝ => scaledCorrection s t x y) := by
    have ht : Continuous (fun t : ℝ => (t, (x, y))) :=
      continuous_id.prodMk continuous_const
    exact hQ.comp ht
  have ha : Continuous a := by
    change Continuous (fun t : ℝ => x + y + t • scaledCorrection s t x y)
    exact continuous_const.add (continuous_id.smul hc₁)
  have hc₂ : Continuous (fun t : ℝ => scaledCorrection s t (a t) (-x)) := by
    have ht : Continuous (fun t : ℝ => (t, (a t, -x))) :=
      continuous_id.prodMk (ha.prodMk continuous_const)
    exact hQ.comp ht
  have hb : Continuous b := by
    change Continuous (fun t : ℝ => a t + -x + t • scaledCorrection s t (a t) (-x))
    exact (ha.add continuous_const).add (continuous_id.smul hc₂)
  have hc₃ : Continuous (fun t : ℝ => scaledCorrection s t (b t) (-y)) := by
    have ht : Continuous (fun t : ℝ => (t, (b t, -y))) :=
      continuous_id.prodMk (hb.prodMk continuous_const)
    exact hQ.comp ht
  refine ⟨c, (hc₁.add hc₂).add hc₃, ?_, ?_⟩
  ·
    have ha₀ : a 0 = x + y := by simp [a]
    have hb₀ : b 0 = y := by simp [b, ha₀, add_comm x y]
    simp only [c, ha₀, hb₀, scaledCorrection_zero hfirst hs,
      add_lie, lie_neg, lie_self, neg_zero, zero_add, smul_zero, add_zero]
    rw [← lie_skew]
    simp only [← add_smul]
    norm_num
  ·
    intro t
    rw [commutatorElement_def, hinv, hinv, ← smul_neg, ← smul_neg]
    simp only [hcoord N s hs₀, show ∀ z, N.log (N.exp z) = z from (hd N).1]
    rw [law_scaled hfirst hs]
    change BchPolynomialSpec.lawValue s
      (BchPolynomialSpec.lawValue s (t • a t) (t • (-x))) (t • (-y)) = _
    rw [law_scaled hfirst hs]
    change BchPolynomialSpec.lawValue s (t • b t) (t • (-y)) = _
    rw [law_scaled hfirst hs]
    have hsum : b t + -y + t • scaledCorrection s t (b t) (-y) = t • c t := by
      dsimp only [b, a, c]
      simp only [smul_add]
      abel
    rw [hsum, smul_smul, pow_two]


/-- A closed linear space containing the log of every scaled commutator
contains the Lie bracket. No ideal hypothesis on the space is needed. -/
theorem lie_mem_of_log_commutators
    (hcoord : BchSpec.coordinateLawStatement.{u,v})
    (hg : BchPolynomialSpec.groupStatement.{u})
    (hfirst : BchPolynomialSpec.firstTermsStatement.{u})
    (hn : ExpDerivativeSpec.nilpotentAlgebraStatement.{u,v})
    (hd : BchSpec.diffeomorphismStatement.{u,v})
    (N : NilpotentLieGroup.{u,v}) (V : Submodule ℝ N.Algebra)
    (hV : IsClosed (V : Set N.Algebra)) (x y : N.Algebra)
    (hmem : ∀ t : ℝ, N.log ⁅N.exp (t • x), N.exp (t • y)⁆ ∈ V) :
    ⁅x, y⁆ ∈ V := by
  obtain ⟨s, hs, hs₀⟩ := exists_cutoff_ge_two hn N
  obtain ⟨c, hc, hc₀, heq⟩ := commutator_quadratic hcoord hg hfirst hd N hs hs₀ x y
  rw [← hc₀]
  apply hV.mem_of_tendsto (hc.continuousAt.continuousWithinAt :
    Tendsto c (𝓝[≠] (0 : ℝ)) (𝓝 (c 0)))
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  have hm := V.smul_mem ((t ^ 2)⁻¹) (hmem t)
  rw [heq, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 ht'), one_smul] at hm
  exact hm

theorem logarithmFiltration_of_subgroup
    (hcoord : BchSpec.coordinateLawStatement.{u,v})
    (hg : BchPolynomialSpec.groupStatement.{u})
    (hfirst : BchPolynomialSpec.firstTermsStatement.{u})
    (hn : ExpDerivativeSpec.nilpotentAlgebraStatement.{u,v})
    (hd : BchSpec.diffeomorphismStatement.{u,v})
    (hsub : BchSpec.subgroupStatement.{u,v}) :
    BchSpec.logarithmFiltrationStatement.{u,v} := by
  classical
  intro N k F
  choose S hS hSexp using fun i => hsub N (F.layer i) (F.closed i) (F.connected i)
  obtain ⟨s, hs⟩ := exists_cutoff hn N
  have hs' : LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra s = ⊥ := by
    simpa [NilpotentLieGroup.lowerCentral] using hs
  have hlog1 : N.log 1 = 0 := by
    have he := hcoord N s hs 1 (N.exp 0)
    rw [one_mul, (hd N).1, ((hg s hs').2.1 _).2] at he
    exact he.symm
  have hmem (i : ℕ) (z : N.Algebra) : z ∈ S i ↔ N.exp z ∈ F.layer i :=
    Set.ext_iff.mp (hS i) z
  have htop (i : ℕ) (hi : F.layer i = ⊤) : S i = ⊤ := by
    ext z
    rw [hmem, hi]
    simp
  refine ⟨{
    layer := S
    layer_zero := htop 0 F.layer_zero
    layer_one := htop 1 F.layer_one
    decreasing := ?_
    trivial := ?_
    bracket_mem := ?_ }, fun i => ⟨hS i, hSexp i⟩⟩
  · intro i j hij z hz
    exact (hmem i z).mpr (F.decreasing hij ((hmem j z).mp hz))
  · intro i hi
    apply le_antisymm _ bot_le
    intro z hz
    have hz' := (hmem i z).mp hz
    rw [F.trivial i hi, Subgroup.mem_bot] at hz'
    rw [LieSubalgebra.mem_bot, ← (hd N).1 z, hz', hlog1]
  · intro i j x y hx hy
    apply lie_mem_of_log_commutators hcoord hg hfirst hn hd N (S (i + j)).toSubmodule
    · change IsClosed (S (i + j) : Set N.Algebra)
      rw [hS]
      exact (F.closed _).preimage (hd N).2.2.1.continuous
    · intro t
      change N.log ⁅N.exp (t • x), N.exp (t • y)⁆ ∈ S (i + j)
      rw [hmem, (hd N).2.1]
      exact F.commutator_le i j (Subgroup.commutator_mem_commutator
        ((hmem i _).mp ((S i).smul_mem t hx)) ((hmem j _).mp ((S j).smul_mem t hy)))


private theorem exp_nat_smul
    (hpow : BchSpec.integerPowerStatement.{u,v})
    (hd : BchSpec.diffeomorphismStatement.{u,v})
    (N : NilpotentLieGroup.{u,v}) (n : ℕ) (x : N.Algebra) :
    N.exp ((n : ℝ) • x) = N.exp x ^ n := by
  have he := hpow N (N.exp x) (n : ℤ)
  unfold NilpotentLieGroup.realPower at he
  rw [(hd N).1] at he
  simpa only [Int.cast_natCast, zpow_natCast] using he

private theorem inv_succ_tendsto :
    Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
  exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
    (tendsto_add_atTop_nat 1))

private theorem exp_bracket_mem_of_commutators
    (hcoord : BchSpec.coordinateLawStatement.{u,v})
    (hg : BchPolynomialSpec.groupStatement.{u})
    (hfirst : BchPolynomialSpec.firstTermsStatement.{u})
    (hd : BchSpec.diffeomorphismStatement.{u,v})
    (hpow : BchSpec.integerPowerStatement.{u,v})
    (N : NilpotentLieGroup.{u,v}) {s : ℕ} (hs : 2 ≤ s)
    (hs₀ : N.lowerCentral (s + 1) = ⊥)
    (H : Subgroup N.G) (hH : IsClosed (H : Set N.G)) (x y : N.Algebra)
    (hm : ∀ t : ℝ, ⁅N.exp (t • x), N.exp (t • y)⁆ ∈ H) :
    N.exp ⁅x, y⁆ ∈ H := by
  obtain ⟨c, hc, hc₀, heq⟩ := commutator_quadratic hcoord hg hfirst hd N hs hs₀ x y
  change N.exp (⁅x, y⁆) ∈ (H : Set N.G)
  rw [← hc₀]
  have hlim : Tendsto (fun n : ℕ => N.exp (c (((n + 1 : ℕ) : ℝ)⁻¹))) atTop
      (𝓝 (N.exp (c 0))) :=
    (hd N).2.2.1.continuous.continuousAt.tendsto.comp
      (hc.continuousAt.tendsto.comp inv_succ_tendsto)
  apply hH.mem_of_tendsto hlim
  apply Eventually.of_forall
  intro n
  let t : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹
  have hn' : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hmul : (((n + 1 : ℕ) ^ 2 : ℕ) : ℝ) * t ^ 2 = 1 := by
    rw [Nat.cast_pow, ← mul_pow, mul_inv_cancel₀ hn', one_pow]
  have he : N.exp (t ^ 2 • c t) ∈ H := by
    rw [← heq, (hd N).2.1]
    exact hm t
  have hmem := H.pow_mem he ((n + 1) ^ 2)
  rw [← exp_nat_smul hpow hd, smul_smul, hmul, one_smul] at hmem
  exact hmem

/-- Vectors generating one-parameter subgroups inside a closed subgroup form a Lie subalgebra. -/
noncomputable def radialLieSubalgebra
    (hexp : BchPolynomialSpec.exponentialStatement.{u,v})
    (hg : BchPolynomialSpec.groupStatement.{u})
    (hfirst : BchPolynomialSpec.firstTermsStatement.{u})
    (hn : ExpDerivativeSpec.nilpotentAlgebraStatement.{u,v})
    (hd : BchSpec.diffeomorphismStatement.{u,v})
    (hpow : BchSpec.integerPowerStatement.{u,v})
    (N : NilpotentLieGroup.{u,v}) (H : Subgroup N.G) (hH : IsClosed (H : Set N.G)) :
    LieSubalgebra ℝ N.Algebra := by
  have hcoord := coordinateLaw_of_diffeomorphism hexp hd
  let s := (exists_cutoff_ge_two hn N).choose
  have hs : 2 ≤ s := (exists_cutoff_ge_two hn N).choose_spec.1
  have hs₀ : N.lowerCentral (s + 1) = ⊥ := (exists_cutoff_ge_two hn N).choose_spec.2
  have hzero : N.exp 0 = 1 := by
    have he := exp_nat_smul hpow hd N 0 (0 : N.Algebra)
    simpa only [Nat.cast_zero, zero_smul, pow_zero] using he
  refine {
    carrier := {x | ∀ t : ℝ, N.exp (t • x) ∈ H}
    zero_mem' := fun t => by simpa only [smul_zero, hzero] using H.one_mem
    smul_mem' := ?_
    add_mem' := ?_
    lie_mem' := ?_ }
  · intro x y hx hy r
    let a (t : ℝ) : N.Algebra := r • x + r • y + t • scaledCorrection s t (r • x) (r • y)
    have ha₀ : a 0 = r • (x + y) := by simp only [a, zero_smul, add_zero, smul_add]
    have ha : Continuous a := by
      have ht : Continuous (fun t : ℝ => (t, (r • x, r • y))) :=
        continuous_id.prodMk continuous_const
      exact continuous_const.add (continuous_id.smul ((scaledCorrection_continuous N s).comp ht))
    change N.exp (r • (x + y)) ∈ (H : Set N.G)
    rw [← ha₀]
    have hlim : Tendsto (fun n : ℕ => N.exp (a (((n + 1 : ℕ) : ℝ)⁻¹))) atTop
        (𝓝 (N.exp (a 0))) :=
      (hd N).2.2.1.continuous.continuousAt.tendsto.comp
        (ha.continuousAt.tendsto.comp inv_succ_tendsto)
    apply hH.mem_of_tendsto hlim
    apply Eventually.of_forall
    intro n
    let t : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹
    have hn' : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hmul : ((n + 1 : ℕ) : ℝ) * t = 1 := mul_inv_cancel₀ hn'
    have he : N.exp (t • a t) ∈ H := by
      change N.exp (t • (r • x + r • y + t • scaledCorrection s t (r • x) (r • y))) ∈ H
      rw [← law_scaled hfirst hs, hexp N s hs₀]
      exact H.mul_mem (by rw [smul_smul]; exact hx _) (by rw [smul_smul]; exact hy _)
    have hmem := H.pow_mem he (n + 1)
    rw [← exp_nat_smul hpow hd, smul_smul, hmul, one_smul] at hmem
    exact hmem
  · intro r x hx t
    rw [smul_smul]
    exact hx (t * r)
  · intro x y hx hy r
    change N.exp (r • ⁅x, y⁆) ∈ H
    rw [← smul_lie]
    apply exp_bracket_mem_of_commutators hcoord hg hfirst hd hpow N hs hs₀ H hH
    intro t
    rw [commutatorElement_def]
    have hx' : N.exp (t • (r • x)) ∈ H := by rw [smul_smul]; exact hx _
    have hy' : N.exp (t • y) ∈ H := hy _
    exact H.mul_mem (H.mul_mem (H.mul_mem hx' hy') (H.inv_mem hx')) (H.inv_mem hy')

/-- A complementary vector space contains no arbitrarily small nonzero logarithms
of subgroup elements, if all radial directions of the subgroup lie in the first summand. -/
private theorem transverse_isolation
    (hd : BchSpec.diffeomorphismStatement.{u,v})
    (hpow : BchSpec.integerPowerStatement.{u,v})
    (N : NilpotentLieGroup.{u,v}) (H : Subgroup N.G) (hH : IsClosed (H : Set N.G))
    (V W : Submodule ℝ N.Algebra) (hdisj : Disjoint V W)
    (hradial : ∀ x : N.Algebra, (∀ r : ℝ, N.exp (r • x) ∈ H) → x ∈ V) :
    ∀ᶠ z : N.Algebra in 𝓝 0, z ∈ W → N.exp z ∈ H → z = 0 := by
  let : NormedAddCommGroup N.Algebra := inferInstanceAs (NormedAddCommGroup N.Model)
  let : NormedSpace ℝ N.Algebra := inferInstanceAs (NormedSpace ℝ N.Model)
  let : FiniteDimensional ℝ N.Algebra := inferInstanceAs (FiniteDimensional ℝ N.Model)
  let : FirstCountableTopology N.Algebra := inferInstanceAs (FirstCountableTopology N.Model)
  let A : Set N.Algebra := {z | z ∈ W ∧ N.exp z ∈ H ∧ z ≠ 0}
  by_contra h
  have hcl : (0 : N.Algebra) ∈ closure A := by
    rw [mem_closure_iff_nhds]
    intro U hU
    by_contra hU'
    apply h
    filter_upwards [hU] with z hz hzW hzH
    by_contra hz0
    exact hU' ⟨z, hz, hzW, hzH, hz0⟩
  obtain ⟨z, hz, hzlim⟩ := mem_closure_iff_seq_limit.mp hcl
  let d (n : ℕ) : N.Algebra := ‖z n‖⁻¹ • z n
  have hpos (n : ℕ) : 0 < ‖z n‖ := norm_pos_iff.mpr (hz n).2.2
  have hdn (n : ℕ) : ‖d n‖ = 1 := by
    dsimp only [d]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hpos n).le),
      inv_mul_cancel₀ (hpos n).ne']
  have hds (n : ℕ) : d n ∈ Metric.sphere (0 : N.Algebra) 1 ∩ (W : Set N.Algebra) :=
    ⟨by simpa only [Metric.mem_sphere, dist_zero_right] using hdn n, W.smul_mem _ (hz n).1⟩
  have hs : IsCompact (Metric.sphere (0 : N.Algebra) 1 ∩ (W : Set N.Algebra)) :=
    (isCompact_sphere _ _).inter_right W.closed_of_finiteDimensional
  obtain ⟨w, hw, φ, hφ, hdlim⟩ := hs.tendsto_subseq hds
  have hwn : ‖w‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hw.1
  have hwV : w ∈ V := by
    apply hradial
    intro r
    let a (n : ℕ) : ℝ := ‖z (φ n)‖
    let m (n : ℕ) : ℤ := ⌊r / a n⌋
    have ha : Tendsto a atTop (𝓝 0) := by
      simpa only [norm_zero, a, Function.comp_apply] using (hzlim.comp hφ.tendsto_atTop).norm
    have herror (n : ℕ) : ‖((m n : ℤ) : ℝ) * a n - r‖ ≤ a n := by
      have hp : 0 < a n := hpos (φ n)
      have h₁ := (le_div_iff₀ hp).mp (Int.floor_le (r / a n))
      have h₂ := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (r / a n))
      rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr h₁)]
      change r < (((m n : ℤ) : ℝ) + 1) * a n at h₂
      nlinarith
    have hm : Tendsto (fun n => ((m n : ℤ) : ℝ) * a n) atTop (𝓝 r) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr
        (squeeze_zero (fun n => norm_nonneg _) herror ha)
    have hwlim : Tendsto (fun n => (((m n : ℤ) : ℝ) * a n) • d (φ n)) atTop (𝓝 (r • w)) :=
      hm.smul hdlim
    apply hH.mem_of_tendsto ((hd N).2.2.1.continuous.continuousAt.tendsto.comp hwlim)
    apply Eventually.of_forall
    intro n
    have he := hpow N (N.exp (z (φ n))) (m n)
    unfold NilpotentLieGroup.realPower at he
    rw [(hd N).1] at he
    change N.exp ((((m n : ℤ) : ℝ) * a n) • d (φ n)) ∈ (H : Set N.G)
    dsimp only [d]
    rw [smul_smul, mul_assoc]
    change N.exp ((((m n : ℤ) : ℝ) * (a n * (a n)⁻¹)) • z (φ n)) ∈ (H : Set N.G)
    rw [mul_inv_cancel₀ (hpos (φ n)).ne', mul_one, he]
    exact H.zpow_mem (hz (φ n)).2.1 _
  have hw0 := (Submodule.disjoint_def.mp hdisj) w hwV hw.2
  rw [hw0, norm_zero] at hwn
  norm_num at hwn


section LawCalculus

variable (N : NilpotentLieGroup.{u,v})

noncomputable local instance algebraNorm : NormedAddCommGroup N.Algebra :=
  inferInstanceAs (NormedAddCommGroup N.Model)

noncomputable local instance algebraScalar : NormedSpace ℝ N.Algebra :=
  inferInstanceAs (NormedSpace ℝ N.Model)

local instance algebraFinite : FiniteDimensional ℝ N.Algebra :=
  inferInstanceAs (FiniteDimensional ℝ N.Model)

private theorem law_contDiff (s : ℕ) :
    ContDiff ℝ 1 (fun p : N.Algebra × N.Algebra => BchPolynomialSpec.lawValue s p.1 p.2) := by
  let f : N.Algebra →ₗ[ℝ] N.Algebra →ₗ[ℝ] N.Algebra := LieModule.toEnd ℝ N.Algebra N.Algebra
  let c : N.Algebra →L[ℝ] N.Algebra →L[ℝ] N.Algebra :=
    ((LinearMap.toContinuousLinearMap : (N.Algebra →ₗ[ℝ] N.Algebra) ≃ₗ[ℝ] _).toLinearMap
      ∘ₗ f).toContinuousLinearMap
  have hsmooth : ContDiff ℝ 1 (fun p : N.Algebra × N.Algebra => ⁅p.1, p.2⁆) :=
    (c.contDiff.comp contDiff_fst).clm_apply contDiff_snd
  have hword (w : NilpotentBCH.Word (FormalBCH.Two ℚ)) :
      ContDiff ℝ 1 (fun p : N.Algebra × N.Algebra =>
        w.eval (k := ℚ) (NilpotentBCH.inputMap p.1 p.2)) := by
    induction w with
    | letter a =>
      change ContDiff ℝ 1 (fun p : N.Algebra × N.Algebra =>
        (a 0 : ℝ) • p.1 + (a 1 : ℝ) • p.2)
      exact (contDiff_fst.const_smul _).add (contDiff_snd.const_smul _)
    | bracket a b ha hb =>
      exact hsmooth.comp (ha.prodMk hb)
  change ContDiff ℝ 1 (fun p : N.Algebra × N.Algebra =>
    (NilpotentBCH.truncatedPolynomial ℚ s).eval (NilpotentBCH.inputMap p.1 p.2))
  generalize NilpotentBCH.truncatedPolynomial ℚ s = P
  induction P with
  | nil => exact contDiff_const
  | cons a P ih =>
    change ContDiff ℝ 1 (fun p : N.Algebra × N.Algebra =>
      (a.1 : ℝ) • a.2.eval (k := ℚ) (NilpotentBCH.inputMap p.1 p.2) +
        NilpotentBCH.Polynomial.eval (NilpotentBCH.inputMap p.1 p.2 : _ →ₗ[ℚ] _) P)
    exact ((hword a.2).const_smul _).add ih

private theorem law_hasFDerivAt_zero
    (hg : BchPolynomialSpec.groupStatement.{u}) (s : ℕ)
    (hs : LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra s = ⊥) :
    HasFDerivAt (fun p : N.Algebra × N.Algebra => BchPolynomialSpec.lawValue s p.1 p.2)
      (ContinuousLinearMap.fst ℝ N.Algebra N.Algebra +
        ContinuousLinearMap.snd ℝ N.Algebra N.Algebra) 0 := by
  let f (p : N.Algebra × N.Algebra) := BchPolynomialSpec.lawValue s p.1 p.2
  have hd : DifferentiableAt ℝ f 0 := (law_contDiff N s).contDiffAt.differentiableAt one_ne_zero
  have hf := hd.hasFDerivAt
  let i := ContinuousLinearMap.inl ℝ N.Algebra N.Algebra
  let j := ContinuousLinearMap.inr ℝ N.Algebra N.Algebra
  have hi : HasFDerivAt (fun x => f (i x)) ((fderiv ℝ f 0).comp i) 0 := by
    have hfi : HasFDerivAt f (fderiv ℝ f 0) (i 0) := by rw [map_zero]; exact hf
    exact hfi.comp 0 i.hasFDerivAt
  have hj : HasFDerivAt (fun x => f (j x)) ((fderiv ℝ f 0).comp j) 0 := by
    have hfj : HasFDerivAt f (fderiv ℝ f 0) (j 0) := by rw [map_zero]; exact hf
    exact hfj.comp 0 j.hasFDerivAt
  have hfi : (fun x => f (i x)) = id := funext fun x => ((hg s hs).2.1 x).2
  have hfj : (fun x => f (j x)) = id := funext fun x => ((hg s hs).2.1 x).1
  rw [hfi] at hi
  rw [hfj] at hj
  have hi' := hi.unique (hasFDerivAt_id (0 : N.Algebra))
  have hj' := hj.unique (hasFDerivAt_id (0 : N.Algebra))
  have he : fderiv ℝ f 0 = ContinuousLinearMap.fst ℝ N.Algebra N.Algebra +
      ContinuousLinearMap.snd ℝ N.Algebra N.Algebra := by
    apply ContinuousLinearMap.ext
    rintro ⟨x, y⟩
    have hxi := DFunLike.congr_fun hi' x
    have hyj := DFunLike.congr_fun hj' y
    change (fderiv ℝ f 0) (x, 0) = x at hxi
    change (fderiv ℝ f 0) (0, y) = y at hyj
    change (fderiv ℝ f 0) (x, y) = x + y
    calc
      (fderiv ℝ f 0) (x, y) = (fderiv ℝ f 0) ((x, 0) + (0, y)) := by simp
      _ = x + y := by rw [map_add, hxi, hyj]
  rw [he] at hf
  exact hf


private theorem bch_complement_coordinates
    (hg : BchPolynomialSpec.groupStatement.{u}) {s : ℕ}
    (hs : LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra s = ⊥)
    (V W : Submodule ℝ N.Algebra) (hVW : IsCompl V W) :
    ∃ e : OpenPartialHomeomorph (V × W) N.Algebra, 0 ∈ e.source ∧
      e 0 = 0 ∧ ∀ p : V × W, e p = BchPolynomialSpec.lawValue s p.1.val p.2.val := by
  let f (p : V × W) := BchPolynomialSpec.lawValue s p.1.val p.2.val
  let J : (V × W) →L[ℝ] (N.Algebra × N.Algebra) :=
    (V.subtypeL.comp (ContinuousLinearMap.fst ℝ V W)).prod
      (W.subtypeL.comp (ContinuousLinearMap.snd ℝ V W))
  let e := (Submodule.prodEquivOfIsCompl V W hVW).toContinuousLinearEquiv
  have he : (e : (V × W) →L[ℝ] N.Algebra) =
      (ContinuousLinearMap.fst ℝ N.Algebra N.Algebra +
        ContinuousLinearMap.snd ℝ N.Algebra N.Algebra).comp J := rfl
  let _ : CompleteSpace (V × W) := FiniteDimensional.complete ℝ _
  have hc : ContDiffAt ℝ 1 f 0 := ((law_contDiff N s).comp J.contDiff).contDiffAt
  have hd : HasFDerivAt f (e : (V × W) →L[ℝ] N.Algebra) 0 := by
    rw [he]
    have h := law_hasFDerivAt_zero N hg s hs
    have h' : HasFDerivAt (fun p : N.Algebra × N.Algebra =>
        BchPolynomialSpec.lawValue s p.1 p.2)
        (ContinuousLinearMap.fst ℝ N.Algebra N.Algebra +
          ContinuousLinearMap.snd ℝ N.Algebra N.Algebra) (J 0) := by
      rw [map_zero]
      exact h
    exact h'.comp 0 J.hasFDerivAt
  let E := hc.toOpenPartialHomeomorph f hd one_ne_zero
  refine ⟨E, hc.mem_toOpenPartialHomeomorph_source hd one_ne_zero, ?_, fun _ => rfl⟩
  change BchPolynomialSpec.lawValue s (0 : N.Algebra) 0 = 0
  exact ((hg s hs).2.1 0).1

theorem subgroup_of_diffeomorphism
    (hexp : BchPolynomialSpec.exponentialStatement.{u,v})
    (hg : BchPolynomialSpec.groupStatement.{u})
    (hfirst : BchPolynomialSpec.firstTermsStatement.{u})
    (hn : ExpDerivativeSpec.nilpotentAlgebraStatement.{u,v})
    (hd : BchSpec.diffeomorphismStatement.{u,v})
    (hpow : BchSpec.integerPowerStatement.{u,v}) : BchSpec.subgroupStatement.{u,v} := by
  classical
  intro G H hH hconn
  let S := radialLieSubalgebra hexp hg hfirst hn hd hpow G H hH
  have hradial (x : G.Algebra) : x ∈ S ↔ ∀ r : ℝ, G.exp (r • x) ∈ H := Iff.rfl
  obtain ⟨H₀, hH₀, _, _⟩ := subalgebra_of_diffeomorphism hexp hg hn hd G S
  have hle : H₀ ≤ H := by
    intro g hg'
    change g ∈ (H₀ : Set G.G) at hg'
    rw [hH₀] at hg'
    obtain ⟨x, hx, rfl⟩ := hg'
    simpa only [one_smul] using (hradial x).mp hx 1
  let V := S.toSubmodule
  obtain ⟨W, hVW⟩ := V.exists_isCompl
  have hisol := transverse_isolation hd hpow G H hH V W hVW.disjoint
    (fun x hx => (hradial x).mpr hx)
  obtain ⟨s, hs⟩ := exists_cutoff hn G
  have hs' : LieModule.lowerCentralSeries ℝ G.Algebra G.Algebra s = ⊥ := by
    simpa [NilpotentLieGroup.lowerCentral] using hs
  obtain ⟨e, he₀, hezero, he⟩ := bch_complement_coordinates G hg hs' V W hVW
  have ht₀ : 0 ∈ e.target := hezero ▸ e.map_source he₀
  have hinv₀ : e.symm 0 = 0 := by rw [← e.left_inv he₀, hezero]
  have hnear : ∀ᶠ z : G.Algebra in 𝓝 0, G.exp z ∈ H → G.exp z ∈ H₀ := by
    have hC : ContinuousAt (fun z => (e.symm z).2.val) 0 :=
      continuous_subtype_val.continuousAt.comp (e.continuousAt_symm ht₀).snd
    have hC₀ : (e.symm (0 : G.Algebra)).2.val = 0 := by rw [hinv₀]; rfl
    have ht : Tendsto (fun z => (e.symm z).2.val) (𝓝 0) (𝓝 (0 : G.Algebra)) := by
      simpa only [hC₀] using hC.tendsto
    have hsmall := ht.eventually hisol
    filter_upwards [e.open_target.mem_nhds ht₀, hsmall] with z hz hzs hzH
    have hzprod : G.exp z = G.exp (e.symm z).1.val * G.exp (e.symm z).2.val := by
      have h := e.right_inv hz
      rw [he] at h
      exact (congrArg G.exp h.symm).trans (hexp G s hs _ _)
    have hx : G.exp (e.symm z).1.val ∈ H₀ := by
      change G.exp (e.symm z).1.val ∈ (H₀ : Set G.G)
      rw [hH₀]
      exact ⟨_, (e.symm z).1.property, rfl⟩
    have hy : G.exp (e.symm z).2.val ∈ H := by
      rw [hzprod] at hzH
      exact (H.mul_mem_cancel_left (hle hx)).mp hzH
    have hy₀ := hzs (e.symm z).2.property hy
    have hexp₀ : G.exp 0 = 1 := by
      simpa only [Nat.cast_zero, zero_smul, pow_zero] using exp_nat_smul hpow hd G 0 (0 : G.Algebra)
    rw [hy₀, hexp₀, mul_one] at hzprod
    rw [hzprod]
    exact hx
  have hlog₀ : G.log 1 = 0 := by
    have h := coordinateLaw_of_diffeomorphism hexp hd G s hs 1 (G.exp 0)
    rw [one_mul, (hd G).1, ((hg s hs').2.1 _).2] at h
    exact h.symm
  let K := H₀.subgroupOf H
  have hc : ContinuousAt (fun g : H => G.log (g : G.G)) (1 : H) :=
    (hd G).2.2.2.continuous.continuousAt.comp continuous_subtype_val.continuousAt
  have ht : Tendsto (fun g : H => G.log (g : G.G)) (𝓝 (1 : H)) (𝓝 0) :=
    hc.tendsto.trans_eq (congrArg nhds hlog₀)
  have hnhds : (K : Set H) ∈ 𝓝 (1 : H) := by
    filter_upwards [ht.eventually hnear] with g hg'
    change (g : G.G) ∈ H₀
    change G.exp (G.log (g : G.G)) ∈ H → G.exp (G.log (g : G.G)) ∈ H₀ at hg'
    rw [(hd G).2.1] at hg'
    exact hg' g.property
  have ho : IsOpen (K : Set H) := K.isOpen_of_mem_nhds hnhds
  let : ConnectedSpace H := isConnected_iff_connectedSpace.mp hconn
  have hfull : (K : Set H) = univ :=
    (show IsClopen (K : Set H) from ⟨K.isClosed_of_isOpen ho, ho⟩).eq_univ ⟨1, K.one_mem⟩
  have hle' : H ≤ H₀ := fun g hg' =>
    show (⟨g, hg'⟩ : H) ∈ (K : Set H) from hfull.symm ▸ mem_univ _
  have hEq : H₀ = H := le_antisymm hle hle'
  refine ⟨S, ?_, hEq ▸ hH₀.symm⟩
  ext x
  change x ∈ S ↔ G.exp x ∈ H
  rw [← hEq]
  change x ∈ S ↔ G.exp x ∈ (H₀ : Set G.G)
  rw [hH₀]
  exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, hxy⟩ => (hd G).1.injective hxy ▸ hy⟩

set_option backward.isDefEq.respectTransparency false in
/-- Velocities of smooth curves through the identity in a subgroup, expressed
in exponential coordinates. -/
private def curveVelocities (s : ℕ) (hs : N.lowerCentral (s + 1) = ⊥)
    (hexp : BchPolynomialSpec.exponentialStatement.{u,v})
    (hg : BchPolynomialSpec.groupStatement.{u}) (hzero : N.exp 0 = 1)
    (C : Subgroup N.G) : Submodule ℝ N.Algebra where
  carrier := {v | ∃ f : ℝ → N.Algebra, ContDiff ℝ 1 f ∧ f 0 = 0 ∧
    (∀ t, N.exp (f t) ∈ C) ∧ HasDerivAt f v 0}
  zero_mem' := ⟨fun _ => 0, contDiff_const, rfl, fun _ => hzero.symm ▸ C.one_mem,
    hasDerivAt_const 0 0⟩
  add_mem' := by
    rintro a b ⟨f, hf, hf0, hfC, hf'⟩ ⟨g, hg₀, hg0, hgC, hg'⟩
    have hs' : LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra s = ⊥ := by
      simpa [NilpotentLieGroup.lowerCentral] using hs
    refine ⟨fun t => BchPolynomialSpec.lawValue s (f t) (g t),
      (law_contDiff N s).comp (hf.prodMk hg₀), ?_, ?_, ?_⟩
    · simpa only [hf0, hg0] using ((hg s hs').2.1 (0 : N.Algebra)).1
    · intro t
      rw [hexp N s hs]
      exact C.mul_mem (hfC t) (hgC t)
    · have h := law_hasFDerivAt_zero N hg s hs'
      have hfg := (hf'.hasFDerivAt.prodMk hg'.hasFDerivAt)
      have he : (f 0, g 0) = 0 := by simp [hf0, hg0]
      rw [← he] at h
      have h' := h.comp 0 hfg
      simpa [Function.comp_def] using h'.hasDerivAt
  smul_mem' := by
    rintro r a ⟨f, hf, hf0, hfC, hf'⟩
    refine ⟨fun t => f (t * r), hf.comp (contDiff_id.mul contDiff_const), by simpa,
      fun t => hfC (t * r), ?_⟩
    have h : HasDerivAt (fun t : ℝ => t * r) r 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const r
    simpa [Function.comp_def] using hf'.scomp_of_eq 0 h (by simp)

open private ExpDerivative.radial_deriv_at_zero from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ExpDerivative

set_option backward.isDefEq.respectTransparency false in
private theorem log_commutator_velocity
    (hd : BchSpec.diffeomorphismStatement.{u,v}) (g : N.G) (y : N.Algebra) :
    HasDerivAt (fun t : ℝ => N.log ⁅g, N.exp (t • y)⁆)
      (ExpDerivative.adjoint N g y - y) 0 := by
  let I := 𝓘(ℝ, N.Model)
  let J := 𝓘(ℝ, ℝ)
  have he0 := (ExpDerivative.exponential N).1.1
  have hr0 (z : N.Algebra) : N.exp ((0 : ℝ) • z) = 1 := by simpa using he0
  have hlog : MDifferentiableAt I I (show N.G → N.Model from N.log) 1 :=
    (hd N).2.2.2.mdifferentiableAt (by simp)
  have hr (z : N.Algebra) : MDifferentiableAt J I (fun t : ℝ => N.exp (t • z)) 0 :=
    (ExpDerivative.oneParameter N z).1.mdifferentiableAt (by simp)
  let L : N.Model →L[ℝ] N.Model := mfderiv I I (show N.G → N.Model from N.log) 1
  have hlog_apply (z : N.Model) : L z = z := by
    have h := mfderiv_comp (0 : ℝ) (g := (show N.G → N.Model from N.log))
      (f := fun t : ℝ => N.exp (t • z)) (by rw [hr0]; exact hlog) (hr z)
    rw [hr0] at h
    have heq : (show N.G → N.Model from N.log) ∘ (fun t : ℝ => N.exp (t • z)) =
        fun t : ℝ => t • z := funext fun t => (hd N).1 _
    rw [heq, mfderiv_eq_fderiv] at h
    have hz : HasDerivAt (fun t : ℝ => t • z) z 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const z
    let R : ℝ →L[ℝ] N.Model := mfderiv J I (fun t : ℝ => N.exp (t • z)) 0
    have hR : R 1 = z := ExpDerivative.radial_deriv_at_zero N z
    have hz' := DFunLike.congr_fun h (1 : ℝ)
    change fderiv ℝ (fun t : ℝ => t • z) 0 1 = L (R 1) at hz'
    rw [hR, hz.hasFDerivAt.fderiv] at hz'
    simpa using hz'.symm
  let c : N.G → N.G := fun a => ⁅g, a⁆
  have hc : ContMDiff I I ∞ c := by
    unfold c
    simp only [commutatorElement_def]
    exact ((contMDiff_const.mul contMDiff_id).mul contMDiff_const).mul
      (contMDiff_inv I ∞)
  have hc1 : c 1 = 1 := by simp [c, commutatorElement_def]
  have hmr := (hc.mdifferentiableAt (x := N.exp ((0 : ℝ) • y)) (by simp)).hasMFDerivAt.comp
    0 (hr y).hasMFDerivAt
  have hlr := (show MDifferentiableAt I I (show N.G → N.Model from N.log)
      ((c ∘ fun t : ℝ => N.exp (t • y)) 0) by
        change MDifferentiableAt I I _ (c (N.exp ((0 : ℝ) • y)))
        rw [hr0, hc1]
        exact hlog).hasMFDerivAt.comp 0 hmr
  have hh := hlr.hasFDerivAt.hasDerivAt
  change HasDerivAt (fun t : ℝ => N.log ⁅g, N.exp (t • y)⁆)
    (show N.Model from mfderiv I I (show N.G → N.Model from N.log)
      (c (N.exp ((0 : ℝ) • y))) (mfderiv I I c (N.exp ((0 : ℝ) • y))
        (mfderiv J I (fun t : ℝ => N.exp (t • y)) 0 (1 : ℝ)))) 0 at hh
  rw [hr0, hc1] at hh
  let R : ℝ →L[ℝ] N.Model := mfderiv J I (fun t : ℝ => N.exp (t • y)) 0
  let D : N.Model →L[ℝ] N.Model := mfderiv I I c 1
  change HasDerivAt (fun t : ℝ => N.log ⁅g, N.exp (t • y)⁆) (L (D (R 1))) 0 at hh
  have hR : R 1 = (show N.Model from y) := ExpDerivative.radial_deriv_at_zero N y
  have hD : D y = (show N.Model from ExpDerivative.adjoint N g y - y) :=
    ExpDerivative.mfderiv_commutator_at_one N g y
  rw [hR, hD, hlog_apply] at hh
  exact hh

set_option backward.isDefEq.respectTransparency false in
/-- Products of curves with basis velocities fill a neighborhood in the
exponential image of the subspace. -/
private theorem mem_nhds_of_curveVelocities
    (s : ℕ) (hs : N.lowerCentral (s + 1) = ⊥)
    (hexp : BchPolynomialSpec.exponentialStatement.{u,v})
    (hg : BchPolynomialSpec.groupStatement.{u}) (hzero : N.exp 0 = 1)
    (hd : BchSpec.diffeomorphismStatement.{u,v})
    (C M : Subgroup N.G) (hle : C ≤ M) (V : Submodule ℝ N.Algebra)
    (hM : (M : Set N.G) = N.exp '' (V : Set N.Algebra))
    (hV : V ≤ curveVelocities N s hs hexp hg hzero C) :
    (C.subgroupOf M : Set M) ∈ 𝓝 (1 : M) := by
  classical
  have hs' : LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra s = ⊥ := by
    simpa [NilpotentLieGroup.lowerCentral] using hs
  let b := Module.finBasis ℝ V
  let ι := Fin (Module.finrank ℝ V)
  have hv (i : ι) : ∃ f : ℝ → N.Algebra, ContDiff ℝ 1 f ∧ f 0 = 0 ∧
      (∀ t, N.exp (f t) ∈ C) ∧ HasDerivAt f (b i : N.Algebra) 0 :=
    hV (b i).property
  choose f hf hf0 hfC hf' using hv
  let c (i : ι) : V →L[ℝ] ℝ := (b.coord i).toContinuousLinearMap
  let A (i : ι) : V →L[ℝ] N.Algebra := (c i).smulRight (b i : N.Algebra)
  let prodCurve (l : List ι) (x : V) :=
    l.foldr (fun i a => BchPolynomialSpec.lawValue s (f i (c i x)) a) (0 : N.Algebra)
  have hprod (l : List ι) : ContDiff ℝ 1 (prodCurve l) ∧ prodCurve l 0 = 0 ∧
      (∀ x, N.exp (prodCurve l x) ∈ C) ∧
      HasFDerivAt (prodCurve l) (l.map A).sum 0 := by
    induction l with
    | nil =>
      exact ⟨contDiff_const, rfl, fun _ => hzero.symm ▸ C.one_mem, hasFDerivAt_const 0 0⟩
    | cons i l ih =>
      obtain ⟨hls, hl0, hlC, hl'⟩ := ih
      have hi0 : f i (c i 0) = 0 := by rw [map_zero, hf0]
      refine ⟨(law_contDiff N s).comp (((hf i).comp (c i).contDiff).prodMk hls), ?_, ?_, ?_⟩
      · change BchPolynomialSpec.lawValue s (f i (c i 0)) (prodCurve l 0) = 0
        rw [hi0, hl0, ((hg s hs').2.1 0).1]
      · intro x
        change N.exp (BchPolynomialSpec.lawValue s (f i (c i x)) (prodCurve l x)) ∈ C
        rw [hexp N s hs]
        exact C.mul_mem (hfC i (c i x)) (hlC x)
      · have hi := (hf' i).hasFDerivAt
        have hie : c i 0 = 0 := map_zero _
        rw [← hie] at hi
        have hp := (hi.comp 0 (c i).hasFDerivAt).prodMk hl'
        have hb := law_hasFDerivAt_zero N hg s hs'
        have he : (f i (c i 0), prodCurve l 0) = 0 := by rw [hi0, hl0]; rfl
        rw [← he] at hb
        have hc := hb.comp 0 hp
        change HasFDerivAt (prodCurve (i :: l)) _ 0 at hc
        have hD : (List.map A (i :: l)).sum =
            (ContinuousLinearMap.fst ℝ N.Algebra N.Algebra +
              ContinuousLinearMap.snd ℝ N.Algebra N.Algebra).comp
              (((ContinuousLinearMap.toSpanSingleton ℝ (b i : N.Algebra)).comp
                (c i)).prod (l.map A).sum) := by
          apply ContinuousLinearMap.ext
          intro x
          rfl
        rw [hD]
        exact hc
  let l : List ι := Finset.univ.toList
  obtain ⟨hFs, hF0, hFC, hF'⟩ := hprod l
  have hA : (l.map A).sum = V.subtypeL := by
    rw [Finset.sum_map_toList]
    ext x
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply, A]
    change (∑ i, ((b.repr x) i) • (b i : N.Algebra)) = (x : N.Algebra)
    exact (map_sum V.subtype (fun i => (b.repr x) i • b i) Finset.univ).symm.trans
      (congrArg (fun z : V => (z : N.Algebra)) (b.sum_repr x))
  rw [hA] at hF'
  obtain ⟨W, hW⟩ := V.exists_isCompl
  let P : N.Algebra →L[ℝ] V := (V.projectionOnto W hW).toContinuousLinearMap
  have hP (x : V) : P (x : N.Algebra) = x := Submodule.projectionOnto_apply_left hW x
  let F := P ∘ prodCurve l
  have hFs' : ContDiff ℝ 1 F := P.contDiff.comp hFs
  have hFD : HasFDerivAt F (ContinuousLinearEquiv.refl ℝ V : V →L[ℝ] V) 0 := by
    convert P.hasFDerivAt.comp 0 hF' using 1
    apply ContinuousLinearMap.ext
    intro x
    change x = P (x : N.Algebra)
    exact (hP x).symm
  let _ : CompleteSpace V := FiniteDimensional.complete ℝ _
  let e := hFs'.contDiffAt.toOpenPartialHomeomorph F hFD one_ne_zero
  have he : (0 : V) ∈ e.source :=
    hFs'.contDiffAt.mem_toOpenPartialHomeomorph_source hFD one_ne_zero
  have he0 : e 0 = 0 := by change P (prodCurve l 0) = 0; rw [hF0, map_zero]
  have hFmem (x : V) : N.exp (e x : N.Algebra) ∈ C := by
    have hm : N.exp (prodCurve l x) ∈ (M : Set N.G) := hle (hFC x)
    rw [hM] at hm
    obtain ⟨z, hz, heq⟩ := hm
    have heq' : z = prodCurve l x := (hd N).1.injective heq
    change N.exp ((P (prodCurve l x) : V) : N.Algebra) ∈ C
    rw [← heq', hP ⟨z, hz⟩]
    change N.exp z ∈ C
    rw [heq']
    exact hFC x
  have hnear : {x : V | N.exp (x : N.Algebra) ∈ C} ∈ 𝓝 (0 : V) := by
    have h := e.image_mem_nhds he (univ_mem : (univ : Set V) ∈ 𝓝 0)
    rw [he0] at h
    exact mem_of_superset h (by rintro _ ⟨x, _, rfl⟩; exact hFmem x)
  let q (g : M) : V := P (N.log g)
  have hq : Continuous q :=
    P.continuous.comp ((hd N).2.2.2.continuous.comp continuous_subtype_val)
  have hq0 : q 1 = 0 := by
    change P (N.log 1) = 0
    rw [← hzero, (hd N).1]
    exact P.map_zero
  have ht := hq.continuousAt (x := (1 : M))
  rw [ContinuousAt, hq0] at ht
  filter_upwards [ht.eventually hnear] with g hg'
  change N.exp ((q g : V) : N.Algebra) ∈ C at hg'
  have hmem : (g : N.G) ∈ (M : Set N.G) := g.property
  rw [hM] at hmem
  obtain ⟨z, hz, hzg⟩ := hmem
  have hlog : N.log (g : N.G) = z := by rw [← hzg, (hd N).1]
  change N.exp ((P (N.log g) : V) : N.Algebra) ∈ C at hg'
  rw [hlog, hP ⟨z, hz⟩] at hg'
  change N.exp z ∈ C at hg'
  rwa [hzg] at hg'

end LawCalculus


/-- The BCH law on a single radial line is addition. This gives integer powers using
the global inverse and the BCH identities alone, once an algebra cutoff is known. -/
theorem integerPower_of_bch
    (hexp : BchPolynomialSpec.exponentialStatement.{u,v})
    (hfirst : BchPolynomialSpec.firstTermsStatement.{u})
    (hnat : BchPolynomialSpec.naturalityStatement.{u,u})
    (hn : ExpDerivativeSpec.nilpotentAlgebraStatement.{u,v})
    (hd : BchSpec.diffeomorphismStatement.{u,v}) : BchSpec.integerPowerStatement.{u,v} := by
  apply integerPower_of_oneParameter _ hd
  intro N x
  obtain ⟨s, hs⟩ := exists_cutoff hn N
  have hs' : LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra s = ⊥ := by
    simpa [NilpotentLieGroup.lowerCentral] using hs
  refine ⟨?_, ?_⟩
  · let z : N.Model := x
    have hr : ContDiff ℝ ∞ (fun t : ℝ => t • z) :=
      contDiff_id.smul contDiff_const
    exact (hd N).2.2.1.comp hr.contMDiff
  · intro t r
    have hbr : ⁅t • x, r • x⁆ = 0 := by rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
    have h := hexp N s hs (t • x) (r • x)
    rw [law_of_lie_eq_zero hfirst hnat hs' hbr, ← add_smul] at h
    exact h


/-- The closure of the algebraic commutator subgroup has exactly the expected
Lie ideal in exponential coordinates. -/
theorem idealCommutator_closure
    (hexp : BchPolynomialSpec.exponentialStatement.{u,v})
    (hg : BchPolynomialSpec.groupStatement.{u})
    (hfirst : BchPolynomialSpec.firstTermsStatement.{u})
    (hnat : BchPolynomialSpec.naturalityStatement.{u,u})
    (hn : ExpDerivativeSpec.nilpotentAlgebraStatement.{u,v})
    (hd : BchSpec.diffeomorphismStatement.{u,v})
    (N : NilpotentLieGroup.{u,v}) (I : LieIdeal ℝ N.Algebra) (H : Subgroup N.G)
    (hH : (H : Set N.G) = N.exp '' (I : Set N.Algebra)) :
    (↑(⁅(⊤ : Subgroup N.G), H⁆ : Subgroup N.G).topologicalClosure : Set N.G) =
      N.exp '' (↑⁅(⊤ : LieIdeal ℝ N.Algebra), I⁆ : Set N.Algebra) := by
  let C : Subgroup N.G := ⁅(⊤ : Subgroup N.G), H⁆
  let J : LieIdeal ℝ N.Algebra := ⁅(⊤ : LieIdeal ℝ N.Algebra), I⁆
  change (C.topologicalClosure : Set N.G) = N.exp '' (J : Set N.Algebra)
  let hcoord := coordinateLaw_of_diffeomorphism hexp hd
  obtain ⟨M, hM, hMc, _⟩ := subalgebra_of_diffeomorphism hexp hg hn hd N J.toLieSubalgebra
  change (M : Set N.G) = N.exp '' (J : Set N.Algebra) at hM
  have hu : C.topologicalClosure ≤ M :=
    C.topologicalClosure_minimal (idealCommutator_le hcoord hg hfirst hnat hn hd N I H M hH hM) hMc
  let hpow := integerPower_of_bch hexp hfirst hnat hn hd
  let S := radialLieSubalgebra hexp hg hfirst hn hd hpow N C.topologicalClosure
    C.isClosed_topologicalClosure
  obtain ⟨s, hs, hs₀⟩ := exists_cutoff_ge_two hn N
  have hb (x y : N.Algebra) (hy : y ∈ I) : ⁅x, y⁆ ∈ S := by
    intro r
    rw [← smul_lie]
    apply exp_bracket_mem_of_commutators hcoord hg hfirst hd hpow N hs hs₀
      C.topologicalClosure C.isClosed_topologicalClosure
    intro t
    apply Subgroup.le_topologicalClosure
    apply Subgroup.commutator_mem_commutator (Subgroup.mem_top _)
    change N.exp (t • y) ∈ (H : Set N.G)
    rw [hH]
    exact ⟨t • y, I.smul_mem t hy, rfl⟩
  have hJS : J.toSubmodule ≤ S.toSubmodule := by
    change (⁅(⊤ : LieIdeal ℝ N.Algebra), I⁆ : LieIdeal ℝ N.Algebra).toSubmodule ≤ S.toSubmodule
    rw [LieSubmodule.lieIdeal_oper_eq_linear_span']
    apply Submodule.span_le.mpr
    rintro _ ⟨x, _, y, hy, rfl⟩
    exact hb x y hy
  refine le_antisymm (fun g hg' => ?_) (fun g hg' => ?_)
  · rw [← hM]
    exact hu hg'
  · obtain ⟨x, hx, rfl⟩ := hg'
    have hradial : ∀ r : ℝ, N.exp (r • x) ∈ C.topologicalClosure := hJS hx
    change N.exp x ∈ C.topologicalClosure
    simpa only [one_smul] using hradial 1


theorem logarithmFiltration_of_diffeomorphism
    (hexp : BchPolynomialSpec.exponentialStatement.{u,v})
    (hg : BchPolynomialSpec.groupStatement.{u})
    (hfirst : BchPolynomialSpec.firstTermsStatement.{u})
    (hnat : BchPolynomialSpec.naturalityStatement.{u,u})
    (hn : ExpDerivativeSpec.nilpotentAlgebraStatement.{u,v})
    (hd : BchSpec.diffeomorphismStatement.{u,v}) :
    BchSpec.logarithmFiltrationStatement.{u,v} :=
  logarithmFiltration_of_subgroup (coordinateLaw_of_diffeomorphism hexp hd) hg hfirst hn hd
    (subgroup_of_diffeomorphism hexp hg hfirst hn hd
      (integerPower_of_bch hexp hfirst hnat hn hd))

theorem covering : BchSpec.coveringStatement.{u,v} :=
  covering_of_localInverse BchPolynomial.exponential BchPolynomial.group
    ExpDerivative.nilpotentAlgebra ExpDerivative.localInverse

theorem diffeomorphism : BchSpec.diffeomorphismStatement.{u,v} :=
  diffeomorphism_of_localInverse covering ExpDerivative.localInverse

theorem coordinateLaw : BchSpec.coordinateLawStatement.{u,v} :=
  coordinateLaw_of_diffeomorphism BchPolynomial.exponential diffeomorphism

theorem adjoint : BchSpec.adjointStatement.{u,v} :=
  ExpDerivative.adjointExponential

theorem subalgebra : BchSpec.subalgebraStatement.{u,v} :=
  subalgebra_of_diffeomorphism BchPolynomial.exponential BchPolynomial.group
    ExpDerivative.nilpotentAlgebra diffeomorphism

theorem integerPower : BchSpec.integerPowerStatement.{u,v} :=
  integerPower_of_oneParameter ExpDerivative.oneParameter diffeomorphism

theorem subgroup : BchSpec.subgroupStatement.{u,v} :=
  subgroup_of_diffeomorphism BchPolynomial.exponential BchPolynomial.group
    BchPolynomial.firstTerms ExpDerivative.nilpotentAlgebra diffeomorphism integerPower

theorem ideal : BchSpec.idealStatement.{u,v} :=
  ideal_of_diffeomorphism subalgebra coordinateLaw BchPolynomial.group
    BchPolynomial.naturality ExpDerivative.nilpotentAlgebra diffeomorphism

theorem quotient : BchSpec.quotientStatement.{u,v} :=
  quotient_of_diffeomorphism coordinateLaw BchPolynomial.group
    BchPolynomial.naturality ExpDerivative.nilpotentAlgebra diffeomorphism

theorem bracketBridge : BchSpec.bracketBridgeStatement.{u,v} :=
  bracketBridge_of_diffeomorphism coordinateLaw BchPolynomial.group BchPolynomial.firstTerms
    BchPolynomial.naturality ExpDerivative.nilpotentAlgebra diffeomorphism

theorem exponentiateFiltration : BchSpec.exponentiateFiltrationStatement.{u,v} :=
  exponentiateFiltration_of_diffeomorphism coordinateLaw BchPolynomial.group
    BchPolynomial.firstTerms BchPolynomial.naturality ExpDerivative.nilpotentAlgebra
    diffeomorphism subalgebra

theorem logarithmFiltration : BchSpec.logarithmFiltrationStatement.{u,v} :=
  logarithmFiltration_of_subgroup coordinateLaw BchPolynomial.group BchPolynomial.firstTerms
    ExpDerivative.nilpotentAlgebra diffeomorphism subgroup

set_option backward.isDefEq.respectTransparency false in
theorem idealCommutator : BchSpec.idealCommutatorStatement.{u,v} := by
  intro N I H hH
  let : NormedAddCommGroup N.Algebra := algebraNorm N
  let : NormedSpace ℝ N.Algebra := algebraScalar N
  let : FiniteDimensional ℝ N.Algebra := algebraFinite N
  let C : Subgroup N.G := ⁅(⊤ : Subgroup N.G), H⁆
  let J : LieIdeal ℝ N.Algebra := ⁅(⊤ : LieIdeal ℝ N.Algebra), I⁆
  obtain ⟨M, hM, _, hconn⟩ := subalgebra N J.toLieSubalgebra
  change (M : Set N.G) = N.exp '' (J : Set N.Algebra) at hM
  have hle : C ≤ M := idealCommutator_le coordinateLaw BchPolynomial.group
    BchPolynomial.firstTerms BchPolynomial.naturality ExpDerivative.nilpotentAlgebra
    diffeomorphism N I H M hH hM
  obtain ⟨s, hs⟩ := exists_cutoff ExpDerivative.nilpotentAlgebra N
  have hzero := (ExpDerivative.exponential N).1.1
  let V := curveVelocities N s hs BchPolynomial.exponential BchPolynomial.group hzero C
  have hlogzero : N.log 1 = 0 := hzero ▸ (diffeomorphism N).1 0
  have hv (g : N.G) (y : N.Algebra) (hy : y ∈ I) :
      ExpDerivative.adjoint N g y - y ∈ V := by
    let f (t : ℝ) := N.log ⁅g, N.exp (t • y)⁆
    have hr := (ExpDerivative.oneParameter N y).1
    have hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, N.Model) ∞ (fun t : ℝ => ⁅g, N.exp (t • y)⁆) := by
      simp only [commutatorElement_def]
      exact ((contMDiff_const.mul hr).mul contMDiff_const).mul hr.inv
    refine ⟨f, ((diffeomorphism N).2.2.2.comp hc).contDiff.of_le (by simp), ?_, ?_,
      log_commutator_velocity N diffeomorphism g y⟩
    · change N.log ⁅g, N.exp ((0 : ℝ) • y)⁆ = 0
      simp [hzero, hlogzero, commutatorElement_def]
    · intro t
      change N.exp (N.log ⁅g, N.exp (t • y)⁆) ∈ C
      rw [(diffeomorphism N).2.1]
      apply Subgroup.commutator_mem_commutator (Subgroup.mem_top _)
      change N.exp (t • y) ∈ (H : Set N.G)
      rw [hH]
      exact ⟨t • y, I.smul_mem t hy, rfl⟩
  have hj : J.toSubmodule ≤ V := by
    change (⁅(⊤ : LieIdeal ℝ N.Algebra), I⁆ : LieIdeal ℝ N.Algebra).toSubmodule ≤ V
    rw [LieSubmodule.lieIdeal_oper_eq_linear_span']
    apply Submodule.span_le.mpr
    rintro _ ⟨x, _, y, hy, rfl⟩
    let a (t : ℝ) := ExpDerivative.adjoint N (N.exp (t • x)) y - y
    have ha : HasDerivAt a ⁅x, y⁆ 0 := by
      simpa [a] using (ExpDerivative.hasDerivAt_adjoint_exp_zero N x y).sub_const
        (show N.Model from y)
    apply V.closed_of_finiteDimensional.mem_of_tendsto ha.tendsto_slope_zero
    exact Eventually.of_forall fun t => V.smul_mem _ (V.sub_mem (hv _ y hy) (hv _ y hy))
  have hop := mem_nhds_of_curveVelocities N s hs BchPolynomial.exponential
    BchPolynomial.group hzero diffeomorphism C M hle J.toSubmodule hM hj
  let K := C.subgroupOf M
  have ho : IsOpen (K : Set M) := K.isOpen_of_mem_nhds hop
  let : ConnectedSpace M := isConnected_iff_connectedSpace.mp hconn
  have hfull : (K : Set M) = univ :=
    (show IsClopen (K : Set M) from ⟨K.isClosed_of_isOpen ho, ho⟩).eq_univ ⟨1, K.one_mem⟩
  have hMC : M ≤ C := fun g hg =>
    show (⟨g, hg⟩ : M) ∈ (K : Set M) from hfull.symm ▸ mem_univ _
  change (C : Set N.G) = _
  rw [le_antisymm hle hMC, hM]

end LocalUniformity.Bch
