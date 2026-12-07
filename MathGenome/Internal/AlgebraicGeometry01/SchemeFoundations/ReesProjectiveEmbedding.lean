import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ReesProjectiveEmbedding
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.BlowupOfIdeal
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite HomogeneousLocalization
open scoped AlgebraicGeometry
open Specs.SchemeFoundations.BlowupOfIdeal (blowup)
open Specs.SchemeFoundations.RelativeProj (QCGradedAlgebra Gluing)
open Specs.SchemeFoundations.RelativeProjectiveSpace (PolynomialPieces projectiveSpace)
open Specs.SchemeFoundations.ReesProjectiveEmbedding

universe u v

namespace SchemeFoundations.ReesProjectiveEmbedding

noncomputable section

theorem reesEvaluation_surjective {R : Type u} [CommRing R] {ι : Type v}
    (I : Ideal R) (s : ι → I) (hs : Ideal.span (Set.range fun j => (s j : R)) = I) :
    Function.Surjective (MvPolynomial.aeval (R := R) fun j =>
      (⟨Polynomial.monomial 1 (s j : R), reesAlgebra.monomial_mem.mpr
        (by simpa only [pow_one] using (s j).property)⟩ : reesAlgebra I)) := by
  let g (j : ι) : reesAlgebra I :=
    ⟨Polynomial.monomial 1 (s j : R), reesAlgebra.monomial_mem.mpr
      (by simpa only [pow_one] using (s j).property)⟩
  let G : MvPolynomial ι R →ₐ[R] Polynomial R :=
    MvPolynomial.aeval (fun j => Polynomial.monomial 1 (s j : R))
  have hG : G.range = reesAlgebra I := by
    rw [← adjoin_monomial_eq_reesAlgebra, ← hs]
    change (MvPolynomial.aeval (fun j => Polynomial.monomial 1 (s j : R))).range =
      Algebra.adjoin R (Submodule.map (Polynomial.monomial 1 : R →ₗ[R] Polynomial R)
        (Submodule.span R (Set.range fun j => (s j : R))) : Set (Polynomial R))
    rw [Submodule.map_span, Algebra.adjoin_span, ← Algebra.adjoin_range_eq_range_aeval]
    congr 1
    exact (Set.range_comp (Polynomial.monomial 1) (fun j => (s j : R)))
  intro x
  have hx : (x : Polynomial R) ∈ G.range := hG.symm ▸ x.property
  obtain ⟨p, hp⟩ := hx
  refine ⟨p, Subtype.ext ?_⟩
  change (reesAlgebra I).val ((MvPolynomial.aeval g) p) = _
  have hcomp : (reesAlgebra I).val.comp (MvPolynomial.aeval g) = G := by
    ext j
    simp [g, G]
  exact (DFunLike.congr_fun hcomp p).trans hp

open Specs.SchemeFoundations.BlowupOfIdeal (ReesModel)

/-- Evaluation at degree-one elements gives a graded polynomial presentation. -/
def polynomialToGraded {R : Type u} [CommRing R] {B : Type u} [CommRing B] [Algebra R B]
    (Bdeg : ℕ → Submodule R B) [GradedAlgebra Bdeg] {ι : Type v}
    (s : ι → Bdeg 1) : MvPolynomial.homogeneousSubmodule ι R →+*ᵍ Bdeg where
  toRingHom := (MvPolynomial.aeval fun j => (s j : B)).toRingHom
  map_mem := by
    intro n p hp
    let f := MvPolynomial.aeval (R := R) fun j => (s j : B)
    change f p ∈ Bdeg n
    have heq : f p = ∑ v ∈ p.support, f (MvPolynomial.monomial v (p.coeff v)) := by
      calc
        _ = f (∑ v ∈ p.support, MvPolynomial.monomial v (p.coeff v)) := congrArg f p.as_sum
        _ = _ := map_sum f _ _
    rw [heq]
    apply Submodule.sum_mem
    intro v hv
    change MvPolynomial.aeval (fun j => (s j : B))
      (MvPolynomial.monomial v (p.coeff v)) ∈ Bdeg n
    rw [MvPolynomial.aeval_monomial]
    have hd := (show p.IsHomogeneous n from hp).degree_eq_sum_deg_support hv
    have hv' : v.prod (fun j k => (s j : B) ^ k) ∈ Bdeg n := by
      rw [hd]
      simpa only [Finsupp.prod, smul_eq_mul, mul_one] using
        SetLike.prod_pow_mem_graded Bdeg (fun _ : ι => (1 : ℕ)) (fun j => (s j : B)) v
          (F := v.support) (fun j _ => (s j).property)
    simpa only [zero_add] using SetLike.mul_mem_graded
      (SetLike.algebraMap_mem_graded Bdeg (s := p.coeff v)) hv'

/-- The graded polynomial map on an affine chart of the actual Rees model
is surjective as soon as the selected ideal sections generate on that chart. -/
theorem reesChartPolynomial_surjective {X : Scheme.{u}} {I : X.IdealSheafData}
    (M : ReesModel I) (U : X.affineOpens) {ι : Type v} (s : ι → I.ideal U)
    (hs : Ideal.span (Set.range fun j => (s j : Γ(X, U.1))) = I.ideal U)
    (e : M.algebra.ring U.1 ≃ₐ[Γ(X, U.1)] reesAlgebra (I.ideal U))
    (he : ∀ b, (e b : Polynomial Γ(X, U.1)) = M.polynomial U.1 b) :
    Function.Surjective (polynomialToGraded (M.algebra.grading U.1)
      (fun j => M.generator U (s j))) := by
  let c (j : ι) := (M.generator U (s j) : M.algebra.ring U.1)
  let d (j : ι) : reesAlgebra (I.ideal U) :=
    ⟨Polynomial.monomial 1 (s j : Γ(X, U.1)), reesAlgebra.monomial_mem.mpr
      (by simpa only [pow_one] using (s j).property)⟩
  have hgen (j : ι) : e (c j) = d j := by
    apply Subtype.ext
    rw [he]
    exact M.polynomial_term _ _ _
  have hcomp : e.toAlgHom.comp (MvPolynomial.aeval c) = MvPolynomial.aeval d := by
    ext j
    simp [hgen]
  intro b
  obtain ⟨p, hp⟩ := reesEvaluation_surjective (I.ideal U) s hs (e b)
  refine ⟨p, e.injective ?_⟩
  change e (MvPolynomial.aeval c p) = e b
  exact (DFunLike.congr_fun hcomp p).trans hp

section
variable {A B : Type u} [CommRing A] [CommRing B]
variable {σ τ : Type u} [SetLike σ A] [AddSubgroupClass σ A]
variable [SetLike τ B] [AddSubgroupClass τ B]
variable {𝒜 : ℕ → σ} {ℬ : ℕ → τ}
variable [GradedRing 𝒜] [GradedRing ℬ]

private theorem homogeneous_preimage (f : 𝒜 →+*ᵍ ℬ) (hf : Function.Surjective f)
    {d : ℕ} {b : B} (hb : b ∈ ℬ d) : ∃ a ∈ 𝒜 d, f a = b := by
  obtain ⟨a, rfl⟩ := hf b
  exact ⟨DirectSum.decompose 𝒜 a d, (DirectSum.decompose 𝒜 a d).property,
    f.map_directSumDecompose.trans (DirectSum.decompose_of_mem_same ℬ hb)⟩

/-- A surjective graded map maps the irrelevant ideal onto the irrelevant ideal. -/
theorem irrelevant_le_map_of_gradedSurjective (f : 𝒜 →+*ᵍ ℬ) (hf : Function.Surjective f) :
    HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f := by
  apply (HomogeneousIdeal.irrelevant_le ℬ).mpr
  intro i hi b hb
  obtain ⟨a, ha, rfl⟩ := homogeneous_preimage f hf hb
  exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hi ha)

/-- A surjective graded ring homomorphism induces a closed immersion on Proj. -/
theorem projMap_isClosedImmersion (f : 𝒜 →+*ᵍ ℬ) (hf : Function.Surjective f)
    (h : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f) :
    IsClosedImmersion (Proj.map f h) := by
  let C := (Proj.affineOpenCover 𝒜).openCover
  have hcov : ⨆ i : (Σ d : PNat, 𝒜 d), Proj.basicOpen 𝒜 (i.2 : A) = ⊤ := by
    simp_rw [← Proj.opensRange_awayι 𝒜 _ (Subtype.property _) (PNat.pos _)]
    exact C.iSup_opensRange
  apply IsZariskiLocalAtTarget.of_iSup_eq_top _ hcov
  rintro ⟨d, s, hs⟩
  have hsurj : Function.Surjective (Away.map f s) := by
    intro x
    obtain ⟨n, b, hb, rfl⟩ := Away.mk_surjective ℬ (f.map_mem hs) x
    obtain ⟨a, ha, rfl⟩ := homogeneous_preimage f hf hb
    exact ⟨Away.mk _ hs n a ha, Away.map_mk f s hs n a ha⟩
  let φ := Spec.map (CommRingCat.ofHom (Away.map f s))
  have : IsClosedImmersion φ := IsClosedImmersion.spec_of_surjective _ hsurj
  let e := Proj.basicOpenIsoSpec ℬ (f s) (f.map_mem hs) d.pos
  let e' := Proj.basicOpenIsoSpec 𝒜 s hs d.pos
  have hm : (Proj.map f h ∣_ Proj.basicOpen 𝒜 s) = e.hom ≫ φ ≫ e'.inv := by
    apply (cancel_mono (Proj.basicOpen 𝒜 s).ι).mp
    rw [morphismRestrict_ι]
    apply (cancel_epi e.inv).mp
    change e.inv ≫ (Proj.basicOpen ℬ (f s)).ι ≫ Proj.map f h =
      e.inv ≫ (e.hom ≫ φ ≫ e'.inv) ≫ (Proj.basicOpen 𝒜 s).ι
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact Proj.awayι_comp_map f h d.pos s hs
  rw [hm]
  exact IsClosedImmersion.comp e.hom (φ ≫ e'.inv)

end

section
variable {A B σ τ : Type u} [CommRing A] [CommRing B]
variable [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
variable {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]

/-- Scaling the degree-`n` map by the `n`th power of a unit does not change
the induced map on Proj. The homogeneous fractions have equal degrees. -/
theorem projMap_eq_of_unitScaling (f g : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    (hg : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map g)
    (u₀ : Bˣ) (hscale : ∀ {d : ℕ} {s : A}, s ∈ 𝒜 d → g s = (u₀ : B) ^ d * f s) :
    Proj.map f hf = Proj.map g hg := by
  let I := Σ d : PNat, 𝒜 d
  let x (i : I) := f i.2 * g i.2
  have ho (i : I) : Proj.basicOpen ℬ (x i) = Proj.basicOpen ℬ (f i.2) := by
    rw [show x i = f i.2 * g i.2 from rfl, Proj.basicOpen_mul, hscale i.2.2, Proj.basicOpen_mul]
    have hunit : Proj.basicOpen ℬ ((u₀ : B) ^ (i.1 : ℕ)) = ⊤ := by
      apply top_unique
      rw [← Proj.basicOpen_one ℬ]
      exact Proj.basicOpen_mono ℬ _ _ (IsUnit.dvd ((Units.isUnit u₀).pow _))
    rw [hunit, top_inf_eq, inf_idem]
  have hcovA : ⨆ i : I, Proj.basicOpen 𝒜 i.2 = ⊤ := by
    simp_rw [← Proj.opensRange_awayι 𝒜 _ (Subtype.property _) (PNat.pos _)]
    exact (Proj.affineOpenCover 𝒜).openCover.iSup_opensRange
  have hcov : ⨆ i : I, Proj.basicOpen ℬ (x i) = ⊤ := by
    simp_rw [ho, ← Proj.map_preimage_basicOpen f hf]
    exact (Proj.map f hf).iSup_preimage_eq_top hcovA
  let 𝒰 := (Proj ℬ).openCoverOfIsOpenCover (fun i : I => Proj.basicOpen ℬ (x i)) hcov
  apply 𝒰.hom_ext
  intro i
  change I at i
  let d : ℕ := i.1
  have hpos : 0 < d + d := i.1.2.trans_le (Nat.le_add_right _ _)
  let s : A := i.2
  have hs : s ∈ 𝒜 d := i.2.2
  let es := Proj.basicOpenIsoSpec ℬ (x i) (SetLike.mul_mem_graded (f.map_mem hs) (g.map_mem hs))
    (show 0 < d + d from i.1.2.trans_le (Nat.le_add_right _ _))
  apply (cancel_epi es.inv).mp
  change Proj.awayι ℬ (f s * g s) (SetLike.mul_mem_graded (f.map_mem hs) (g.map_mem hs)) hpos ≫
    Proj.map f hf = Proj.awayι ℬ (f s * g s)
      (SetLike.mul_mem_graded (f.map_mem hs) (g.map_mem hs)) hpos ≫ Proj.map g hg
  let lf : Away ℬ (f s) →+* Away ℬ (f s * g s) := awayMap ℬ (g.map_mem hs) rfl
  let lg : Away ℬ (g s) →+* Away ℬ (f s * g s) := awayMap ℬ (f.map_mem hs) (mul_comm _ _)
  have Hf := Proj.SpecMap_awayMap_awayι ℬ (f.map_mem hs) i.1.2 (g.map_mem hs) (x := f s * g s) rfl
  have Hg := Proj.SpecMap_awayMap_awayι ℬ (g.map_mem hs) i.1.2 (f.map_mem hs) (mul_comm (f s) (g s))
  have h1 : Spec.map (CommRingCat.ofHom lf) ≫ Proj.awayι ℬ (f s) (f.map_mem hs) i.1.2 =
      Proj.awayι ℬ (f s * g s) (SetLike.mul_mem_graded (f.map_mem hs) (g.map_mem hs)) hpos := Hf
  have h2 : Spec.map (CommRingCat.ofHom lg) ≫ Proj.awayι ℬ (g s) (g.map_mem hs) i.1.2 =
      Proj.awayι ℬ (f s * g s) (SetLike.mul_mem_graded (f.map_mem hs) (g.map_mem hs)) hpos := by
    exact Hg
  have heq : lf.comp (Away.map f s) = lg.comp (Away.map g s) := by
    ext z
    obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective 𝒜 hs z
    simp only [RingHom.comp_apply, Away.map_mk, lf, lg, awayMap_mk]
    simp only [Away.val_mk]
    have hnum : f a * (g s) ^ n = g a * (f s) ^ n := by
      simp only [hscale hs, hscale ha, mul_pow, smul_eq_mul, ← pow_mul, Nat.mul_comm n d]
      ring
    let den : Submonoid.powers (f s * g s) := ⟨(f s * g s) ^ n, ⟨n, rfl⟩⟩
    exact congrArg (fun b => Localization.mk b den) hnum
  calc
    _ = Spec.map (CommRingCat.ofHom lf) ≫ Proj.awayι ℬ (f s) (f.map_mem hs) i.1.2 ≫
        Proj.map f hf := by rw [← Category.assoc, h1]
    _ = Spec.map (CommRingCat.ofHom (lf.comp (Away.map f s))) ≫ Proj.awayι 𝒜 s hs i.1.2 := by
      calc
        _ = Spec.map (CommRingCat.ofHom lf) ≫ Spec.map (CommRingCat.ofHom (Away.map f s)) ≫
            Proj.awayι 𝒜 s hs i.1.2 :=
          congrArg (Spec.map (CommRingCat.ofHom lf) ≫ ·) (Proj.awayι_comp_map f hf i.1.2 s hs)
        _ = _ := by rw [← Category.assoc, ← Spec.map_comp]; rfl
    _ = Spec.map (CommRingCat.ofHom (lg.comp (Away.map g s))) ≫ Proj.awayι 𝒜 s hs i.1.2 := by rw [heq]
    _ = Spec.map (CommRingCat.ofHom lg) ≫ Proj.awayι ℬ (g s) (g.map_mem hs) i.1.2 ≫
        Proj.map g hg := by
      symm
      calc
        _ = Spec.map (CommRingCat.ofHom lg) ≫ Spec.map (CommRingCat.ofHom (Away.map g s)) ≫
            Proj.awayι 𝒜 s hs i.1.2 :=
          congrArg (Spec.map (CommRingCat.ofHom lg) ≫ ·) (Proj.awayι_comp_map g hg i.1.2 s hs)
        _ = _ := by rw [← Category.assoc, ← Spec.map_comp]; rfl
    _ = _ := by rw [← Category.assoc, h2]

end

open Specs.SchemeFoundations.ProjAffineBaseChange (structureMap scalarToZero)

open private map_toSpecZero mapZero from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjAffineBaseChange

/-- A scalar-preserving graded ring map induces a map of the polynomial
presentation over its affine base. -/
theorem projMap_over {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] {D : ℕ → Submodule R A} {E : ℕ → Submodule R B}
    [GradedAlgebra D] [GradedAlgebra E] (f : D →+*ᵍ E)
    (hf : HomogeneousIdeal.irrelevant E ≤ (HomogeneousIdeal.irrelevant D).map f)
    (hscalar : ∀ r : R, f (algebraMap R A r) = algebraMap R B r) :
    Proj.map f hf ≫ structureMap D = structureMap E := by
  rw [structureMap, structureMap, ← Category.assoc, map_toSpecZero, Category.assoc, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  exact Subtype.ext (hscalar r)

open Specs.SchemeFoundations.RelativeProj.QCGradedAlgebra
open MvPolynomial in
/-- Evaluation of the degree-one coordinates at the chosen sections of the ideal. -/
private def reesChartEvaluation {X : Scheme.{u}} {I : X.IdealSheafData} {n : ℕ}
    (D : PolynomialPieces X n) (M : ReesModel I) (U : X.affineOpens)
    (s : Fin (n + 1) → I.ideal U) :
    D.algebra.grading U.1 →+*ᵍ M.algebra.grading U.1 where
  toRingHom := (aeval fun j => (M.generator U (s j) : M.algebra.ring U.1)).toRingHom
  map_mem hx := by
    let f := polynomialToGraded (M.algebra.grading U.1)
      (fun j : Fin (n + 1) => M.generator U (s j))
    exact f.map_mem hx

private theorem reesChartEvaluation_surjective {X : Scheme.{u}} {I : X.IdealSheafData}
    {n : ℕ} (D : PolynomialPieces X n) (M : ReesModel I) (U : X.affineOpens)
    (s : Fin (n + 1) → I.ideal U)
    (hs : Ideal.span (Set.range fun j => (s j : Γ(X, U.1))) = I.ideal U) :
    Function.Surjective (reesChartEvaluation D M U s) := by
  obtain ⟨e, he⟩ := SchemeFoundations.BlowupOfIdeal.affineRees M U
  exact reesChartPolynomial_surjective M U s hs e he

private theorem reesChartEvaluation_over {X : Scheme.{u}} {I : X.IdealSheafData}
    {n : ℕ} (D : PolynomialPieces X n) (M : ReesModel I) (U : X.affineOpens)
    (s : Fin (n + 1) → I.ideal U)
    (h : HomogeneousIdeal.irrelevant (M.algebra.grading U.1) ≤
      (HomogeneousIdeal.irrelevant (D.algebra.grading U.1)).map
        (reesChartEvaluation D M U s)) :
    Proj.map (reesChartEvaluation D M U s) h ≫ D.algebra.chartBase U =
      M.algebra.chartBase U := by
  rw [chartBase, chartBase, ← Category.assoc]
  congr 1
  apply projMap_over
  intro r
  exact MvPolynomial.aeval_C _ _

private theorem eval₂Hom_scale {R B : Type u} {ι : Type v} [CommRing R] [CommRing B]
    (a : R →+* B) (g : ι → B) (c : B) {d : ℕ} {p : MvPolynomial ι R}
    (hp : p.IsHomogeneous d) :
    MvPolynomial.eval₂Hom a (fun j => c * g j) p =
      c ^ d * MvPolynomial.eval₂Hom a g p := by
  have heq := p.as_sum
  conv_lhs => rw [heq]
  conv_rhs => arg 2; rw [heq]
  simp only [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [MvPolynomial.eval₂Hom_monomial, MvPolynomial.eval₂Hom_monomial]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← hp.degree_eq_sum_deg_support hm]
  ac_rfl

set_option backward.isDefEq.respectTransparency false in
private theorem reesChartEvaluation_overlap {X : Scheme.{u}} {I : X.IdealSheafData}
    {n : ℕ} (D : PolynomialPieces X n) (M : ReesModel I) {U V : X.affineOpens} (h : V ≤ U)
    (s : Fin (n + 1) → I.ideal U) (t : Fin (n + 1) → I.ideal V)
    (z : Γ(X, V.1)ˣ)
    (hz : ∀ j, (t j).val = (z : Γ(X, V.1)) *
      X.presheaf.map (homOfLE (show V.1 ≤ U.1 from h)).op (s j).val)
    (HR : M.algebra.HasProjRestrictions) (HP : D.algebra.HasProjRestrictions)
    (hs : HomogeneousIdeal.irrelevant (M.algebra.grading U.1) ≤
      (HomogeneousIdeal.irrelevant (D.algebra.grading U.1)).map
        (reesChartEvaluation D M U s))
    (ht : HomogeneousIdeal.irrelevant (M.algebra.grading V.1) ≤
      (HomogeneousIdeal.irrelevant (D.algebra.grading V.1)).map
        (reesChartEvaluation D M V t)) :
    (M.algebra.charts HR).map (homOfLE h) ≫ Proj.map (reesChartEvaluation D M U s) hs =
      Proj.map (reesChartEvaluation D M V t) ht ≫ (D.algebra.charts HP).map (homOfLE h) := by
  let f := reesChartEvaluation D M U s
  let g := reesChartEvaluation D M V t
  let m := M.algebra.res h
  let l := D.algebra.res h
  change Proj.map m (HR h) ≫ Proj.map f hs = Proj.map g ht ≫ Proj.map l (HP h)
  rw [← Proj.map_comp, ← Proj.map_comp]
  let r := (X.presheaf.map (homOfLE (show V.1 ≤ U.1 from h)).op).hom
  let a := (algebraMap Γ(X, V.1) (M.algebra.ring V.1)).comp r
  let b (j : Fin (n + 1)) := m (M.generator U (s j))
  let w : (M.algebra.ring V.1)ˣ := Units.map (algebraMap Γ(X, V.1) (M.algebra.ring V.1)).toMonoidHom z
  have hgen (j : Fin (n + 1)) : (M.generator V (t j) : M.algebra.ring V.1) = w.val * b j := by
    apply M.injective V.1
    rw [map_mul, M.naturality (show V.1 ≤ U.1 from h)]
    change M.polynomial V.1 (M.generator V (t j)) =
      M.polynomial V.1 (algebraMap Γ(X, V.1) _ z.val) *
        (M.polynomial U.1 (M.generator U (s j))).map r
    simp only [ReesModel.generator, ReesModel.affineTerm, M.polynomial_term,
      AlgHom.commutes, Polynomial.algebraMap_apply, Polynomial.map_monomial,
      Polynomial.C_mul_monomial]
    rw [hz]
    rfl
  have hf : (m.comp f).toRingHom = MvPolynomial.eval₂Hom a b := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [MvPolynomial.eval₂Hom_C]
      change m (MvPolynomial.aeval (fun j => (M.generator U (s j) :
        M.algebra.ring U.1)) (MvPolynomial.C c)) = a c
      rw [MvPolynomial.aeval_C]
      exact congrArg (fun k : Γ(X, U.1) ⟶ M.algebra.ring V.1 => k c)
        (M.algebra.scalar.naturality (homOfLE (show V.1 ≤ U.1 from h)).op).symm
    · intro j
      change m (MvPolynomial.aeval (fun j => (M.generator U (s j) :
        M.algebra.ring U.1)) (MvPolynomial.X j)) = _
      rw [MvPolynomial.aeval_X, MvPolynomial.eval₂Hom_X']
  have hg : (g.comp l).toRingHom = MvPolynomial.eval₂Hom a (fun j => w.val * b j) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change MvPolynomial.aeval (fun j => (M.generator V (t j) :
        M.algebra.ring V.1)) (MvPolynomial.map r (MvPolynomial.C c)) = _
      rw [MvPolynomial.map_C, MvPolynomial.aeval_C, MvPolynomial.eval₂Hom_C]
      rfl
    · intro j
      change MvPolynomial.aeval (fun j => (M.generator V (t j) :
        M.algebra.ring V.1)) (MvPolynomial.map r (MvPolynomial.X j)) = _
      rw [MvPolynomial.map_X, MvPolynomial.aeval_X, MvPolynomial.eval₂Hom_X', hgen]
  apply projMap_eq_of_unitScaling _ _ _ _ w
  intro d p hp
  change (g.comp l).toRingHom p = w.val ^ d * (m.comp f).toRingHom p
  rw [hg, hf]
  exact eval₂Hom_scale a b w.val (show p.IsHomogeneous d from hp)

open private gluingCover gluingCoverCategory gluingCoverDirected chart_cocone
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProj
open private projectiveGluing from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace

set_option backward.isDefEq.respectTransparency false in
private abbrev affineSubcover {X : Scheme.{u}} {B : QCGradedAlgebra X} {P : Over X}
    (G : Gluing B P) (F : X.affineOpens → Prop)
    (hF : ∀ x : X, ∃ U : X.affineOpens, F U ∧ x ∈ U.1) : P.left.OpenCover where
  I₀ := {U : X.affineOpens // F U}
  X U := B.chart U.1
  f U := G.ι.app U.1
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun U => ?_⟩
    · obtain ⟨U, hU, hx⟩ := hF (P.hom x)
      obtain ⟨y, -, hy⟩ := Scheme.exists_preimage_of_isPullback (G.isPullback U)
        (⟨P.hom x, hx⟩ : U.1.toScheme) x rfl
      exact ⟨⟨U, hU⟩, y, hy⟩
    · exact MorphismProperty.of_isPullback (P := @IsOpenImmersion)
        (G.isPullback U.1) inferInstance

private instance affineSubcoverCategory {X : Scheme.{u}} {B : QCGradedAlgebra X} {P : Over X}
    (G : Gluing B P) (F : X.affineOpens → Prop) (hF) :
    Category (affineSubcover G F hF).I₀ :=
  inferInstanceAs (Category {U : X.affineOpens // F U})

set_option backward.isDefEq.respectTransparency false in
@[instance_reducible] private def affineSubcoverDirected {X : Scheme.{u}} {B : QCGradedAlgebra X} {P : Over X}
    (G : Gluing B P) (F : X.affineOpens → Prop) (hF)
    (hdown : ∀ {U V : X.affineOpens}, V ≤ U → F U → F V) :
    (affineSubcover G F hF).LocallyDirected where
  trans i := (B.charts G.hasRestrictions).map (homOfLE i.le)
  trans_id U := (B.charts G.hasRestrictions).map_id U.1
  trans_comp i j := (B.charts G.hasRestrictions).map_comp
    (homOfLE i.le) (homOfLE j.le)
  w i := chart_cocone G (homOfLE i.le)
  property_trans {U V} i :=
    (gluingCover G).property_trans (show U.1 ⟶ V.1 from homOfLE i.le)
  directed {U V} x := by
    let E := gluingCover G
    obtain ⟨K, ku, kv, y, hy⟩ := E.exists_lift_trans_eq (i := U.1) (j := V.1) x
    change X.affineOpens at K
    change K ⟶ U.1 at ku
    change K ⟶ V.1 at kv
    exact ⟨⟨K, hdown ku.le U.2⟩, homOfLE ku.le, homOfLE kv.le, y, hy⟩

set_option backward.isDefEq.respectTransparency false in
private theorem exists_closedImmersion_of_charts {X : Scheme.{u}}
    {B D : QCGradedAlgebra X} {Q P : Over X}
    (G : Gluing B Q) (H : Gluing D P)
    (F : X.affineOpens → Prop) (hF : ∀ x : X, ∃ U : X.affineOpens, F U ∧ x ∈ U.1)
    (hdown : ∀ {U V : X.affineOpens}, V ≤ U → F U → F V)
    (k : ∀ U : {U : X.affineOpens // F U}, B.chart U.1 ⟶ D.chart U.1)
    (hk : ∀ U, IsClosedImmersion (k U))
    (hbase : ∀ U, k U ≫ D.chartBase U.1 = B.chartBase U.1)
    (hnat : ∀ {U V : {U : X.affineOpens // F U}} (h : V ≤ U),
      (B.charts G.hasRestrictions).map (homOfLE h) ≫ k U =
        k V ≫ (D.charts H.hasRestrictions).map (homOfLE h)) :
    ∃ f : Q.left ⟶ P.left, IsClosedImmersion f ∧ f ≫ P.hom = Q.hom := by
  let C := affineSubcover G F hF
  let E := affineSubcover H F hF
  let : C.LocallyDirected := affineSubcoverDirected G F hF hdown
  let g (U : C.I₀) := k U ≫ H.ι.app U.1
  have hg {V U : C.I₀} (i : V ⟶ U) : C.trans i ≫ g U = g V := by
    change (B.charts G.hasRestrictions).map (homOfLE i.le) ≫ k U ≫ H.ι.app U.1 = _
    rw [← Category.assoc, hnat i.le, Category.assoc, chart_cocone H (homOfLE i.le)]
  let f := C.glueMorphismsOfLocallyDirected g hg
  have hfac (U : C.I₀) : G.ι.app U.1 ≫ f = k U ≫ H.ι.app U.1 :=
    C.map_glueMorphismsOfLocallyDirected g hg U
  have hover : f ≫ P.hom = Q.hom := by
    apply C.hom_ext
    intro U
    change G.ι.app U.1 ≫ (f ≫ P.hom) = _
    rw [← Category.assoc, hfac, Category.assoc, ← (H.isPullback U.1).w,
      ← Category.assoc, hbase, (G.isPullback U.1).w]
  refine ⟨f, ?_, hover⟩
  apply IsZariskiLocalAtTarget.of_openCover (P := @IsClosedImmersion) E
  intro U
  have hout : IsPullback (G.ι.app U.1) (k U ≫ D.chartBase U.1)
      (f ≫ P.hom) U.1.1.ι := by
    rw [hbase, hover]
    exact (G.isPullback U.1).flip
  have hsquare := hout.of_bot (hfac U) (H.isPullback U.1).flip
  change IsClosedImmersion (pullback.snd f (H.ι.app U.1))
  rw [← hsquare.isoPullback_inv_snd]
  have := hk U
  exact IsClosedImmersion.comp _ _

theorem projective_of_localGenerators : ProjectiveOfLocalGenerators.{u} := by
  intro X I n F hF hdown s hs hscale
  obtain ⟨M, hM⟩ := SchemeFoundations.BlowupOfIdeal.blowupModel X I
  let W := SchemeFoundations.RelativeProjectiveSpace.polynomialPieces X n
  let D := Classical.choice W
  let G := Classical.choice (SchemeFoundations.RelativeProj.gluing X M.algebra)
  let H := projectiveGluing X n W
  let a (U : {U : X.affineOpens // F U}) := reesChartEvaluation D M U.1 (s U)
  have ha (U : {U : X.affineOpens // F U}) : Function.Surjective (a U) :=
    reesChartEvaluation_surjective D M U.1 (s U) (hs U)
  let b (U : {U : X.affineOpens // F U}) :=
    irrelevant_le_map_of_gradedSurjective (a U) (ha U)
  rw [hM]
  refine exists_closedImmersion_of_charts G H F hF hdown
    (fun U => Proj.map (a U) (b U)) (fun U => projMap_isClosedImmersion _ (ha U) _)
    (fun U => reesChartEvaluation_over D M U.1 (s U) (b U)) ?_
  intro U V h
  obtain ⟨z, hz⟩ := hscale h
  exact reesChartEvaluation_overlap D M h (s U) (s V) z hz
    G.hasRestrictions H.hasRestrictions (b U) (b V)

end

end SchemeFoundations.ReesProjectiveEmbedding
