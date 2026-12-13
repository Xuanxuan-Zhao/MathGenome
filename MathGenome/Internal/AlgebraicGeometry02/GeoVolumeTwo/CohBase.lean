import Mathlib.CategoryTheory.Idempotents.HomologicalComplex
import Mathlib.Algebra.Homology.Linear
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.CohBase
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentBaseChange
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PerfectFlatComplex
import Mathlib.RingTheory.LocalRing.Module

open CategoryTheory CategoryTheory.Limits SchemeFoundations.PerfectComplex
open scoped TensorProduct
universe u
noncomputable section
namespace GeoVolumeTwo.CohBase

theorem proper : Specs.GeoVolumeTwo.CohBase.proper.{u} :=
  SchemeFoundations.CoherentBaseChange.properBaseChange

theorem flatModel : Specs.GeoVolumeTwo.CohBase.flatModel.{u} :=
  SchemeFoundations.perfectFlatComplex

variable {A M N : Type u} [CommRing A] [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N]

private lemma detect [Module.Projective A N] (p : PrimeSpectrum A) (f : M →ₗ[A] N)
    (hf : f.baseChange p.asIdeal.ResidueField ≠ 0) :
    ∃ x : M, ∃ l : N →ₗ[A] A, l (f x) ∉ p.asIdeal := by
  by_contra! h
  obtain ⟨s, hs⟩ := Module.projective_def.mp (inferInstance : Module.Projective A N)
  apply hf
  apply TensorProduct.AlgebraTensorModule.ext
  intro a x
  rw [LinearMap.baseChange_tmul, LinearMap.zero_apply, ← hs (f x),
    Finsupp.linearCombination_apply, Finsupp.sum, TensorProduct.tmul_sum]
  apply Finset.sum_eq_zero
  intro i _
  have hi : algebraMap A p.asIdeal.ResidueField (s (f x) i) = 0 :=
    Ideal.algebraMap_residueField_eq_zero.mpr (h x ((Finsupp.lapply i).comp s))
  rw [← TensorProduct.smul_tmul, Algebra.smul_def, hi, zero_mul, TensorProduct.zero_tmul]

private lemma grow (p : PrimeSpectrum A) (d : M →ₗ[A] N) (h g : N →ₗ[A] M)
    (t : A) (ht : t ∉ p.asIdeal) (u : M) (l : N →ₗ[A] A)
    (hh : ∀ x, g (d (h x)) = t • h x) (hu : g (d u) = t • u)
    (hl : ∀ x, l (d (h x)) = 0) (hn : l (d u) ∉ p.asIdeal) :
    LinearMap.range (h.baseChange p.asIdeal.ResidueField) <
      LinearMap.range (g.baseChange p.asIdeal.ResidueField) := by
  let k := p.asIdeal.ResidueField
  have hgt : g ∘ₗ d ∘ₗ h = t • h := LinearMap.ext hh
  have hlt : l ∘ₗ d ∘ₗ h = 0 := LinearMap.ext hl
  have H := congrArg (LinearMap.baseChange k) hgt
  have L := congrArg (LinearMap.baseChange k) hlt
  simp only [LinearMap.baseChange_comp, LinearMap.baseChange_smul, LinearMap.baseChange_zero] at H L
  have ht' : algebraMap A k t ≠ 0 := mt Ideal.algebraMap_residueField_eq_zero.mp ht
  have aux (x : k ⊗[A] M) (hx : g.baseChange k (d.baseChange k x) = t • x) :
      x ∈ LinearMap.range (g.baseChange k) := by
    refine ⟨(algebraMap A k t)⁻¹ • d.baseChange k x, ?_⟩
    rw [map_smul, hx, ← IsScalarTower.algebraMap_smul k t x, inv_smul_smul₀ ht']
  refine lt_of_le_not_ge ?_ ?_
  · rintro _ ⟨x,rfl⟩
    exact aux _ (DFunLike.congr_fun H x)
  · intro he
    have hx := aux ((1 : k) ⊗ₜ[A] u) (by
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, hu, TensorProduct.tmul_smul])
    obtain ⟨y, hy⟩ := he hx
    have hz := DFunLike.congr_fun L y
    change l.baseChange k (d.baseChange k (h.baseChange k y)) = 0 at hz
    rw [hy, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul] at hz
    have hz' := congrArg (TensorProduct.AlgebraTensorModule.rid A k k) hz
    apply hn
    apply Ideal.algebraMap_residueField_eq_zero.mp
    simpa [Algebra.smul_def, k] using hz'

private def Pair (p : PrimeSpectrum A) (d : M →ₗ[A] N) (c : A) (h : N →ₗ[A] M) : Prop :=
  (∀ x, h (d (h x)) = c • h x) ∧
  (c • d - d ∘ₗ h ∘ₗ d).baseChange p.asIdeal.ResidueField = 0

/-- Enlarge the fibre image of a partial inverse by a rank-one correction whenever
its residual differential is nonzero. Maximality uses only finite dimension over κ(p). -/
private lemma pivot [Module.Finite A M] [Module.Projective A N]
    (p : PrimeSpectrum A) (d : M →ₗ[A] N) :
    ∃ c : A, c ∉ p.asIdeal ∧ ∃ h, Pair p d c h := by
  let k := p.asIdeal.ResidueField
  let S : Set (Submodule k (k ⊗[A] M)) := {V | ∃ c : A, c ∉ p.asIdeal ∧
    ∃ h : N →ₗ[A] M, (∀ x, h (d (h x)) = c • h x) ∧
      LinearMap.range (h.baseChange k) = V}
  have hS : S.Nonempty := ⟨_, 1, p.isPrime.one_notMem, 0, by simp, rfl⟩
  obtain ⟨V, ⟨c,hc,h,hh,rfl⟩, hmax⟩ :=
    (IsNoetherian.wf (inferInstance : IsNoetherian k (k ⊗[A] M))).has_min S hS
  refine ⟨c,hc,h,hh,?_⟩
  by_contra he
  obtain ⟨x,l,hl⟩ := detect p _ he
  let v := c • x - h (d x)
  let a := l (d v)
  have ha : a ∉ p.asIdeal := by simpa [a,v] using hl
  let w := l ∘ₗ (c • LinearMap.id - d ∘ₗ h)
  have hv : h (d v) = 0 := by simp [v,hh]
  have hw (y) : w (d (h y)) = 0 := by simp [w,hh]
  have hwu : w (d v) = c * a := by simp [w,hv,a]
  let g := a • h + w.smulRight v
  have hg (y) : g (d (h y)) = (c*a) • h y := by
    simp [g,hw,hh,smul_smul,mul_comm]
  have hgv : g (d v) = (c*a) • v := by simp [g,hv,hwu]
  have hgg (y) : g (d (g y)) = (c*a) • g y := by
    change g (d (a • h y + w y • v)) = (c*a) • (a • h y + w y • v)
    rw [map_add,map_smul,map_smul,map_add,map_smul,map_smul,hg,hgv,smul_add,
      smul_comm a,smul_comm (w y)]
  have ht := p.isPrime.mul_notMem hc ha
  exact hmax _ ⟨c*a, ht, g, hgg, rfl⟩
    (grow p d h g _ ht v w hg hgv hw (hwu.symm ▸ ht))

/-- A scaled idempotent whose fibre vanishes has finite image supported away from p. -/
private lemma kill [Module.Finite A M] (p : PrimeSpectrum A) (c : A) (hc : c ∉ p.asIdeal)
    (e : M →ₗ[A] M) (he : ∀ x, e (e x) = c • e x)
    (hz : e.baseChange p.asIdeal.ResidueField = 0) :
    ∃ t : A, t ∉ p.asIdeal ∧ ∀ x, t • e x = 0 := by
  let k := p.asIdeal.ResidueField
  have hc' : algebraMap A k c ≠ 0 := mt Ideal.algebraMap_residueField_eq_zero.mp hc
  have h : (e.rangeRestrict ∘ₗ e.range.subtype) = c • LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨_,x,rfl⟩
    apply Subtype.ext
    exact he x
  have h' := congrArg (LinearMap.baseChange k) h
  have h'' := congrArg (LinearMap.baseChange k)
    (show e.range.subtype ∘ₗ e.rangeRestrict = e from rfl)
  simp only [LinearMap.baseChange_comp,LinearMap.baseChange_smul,LinearMap.baseChange_id] at h' h''
  rw [show e.baseChange k = 0 from hz] at h''
  have hn : p ∉ Module.support A e.range := by
    rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct]
    rintro ⟨x,y,hxy⟩
    have aux (z : k ⊗[A] e.range) : z = 0 := by
      let i := e.range.subtype.baseChange k
      let r := e.rangeRestrict.baseChange k
      have H (w) : r (i w) = algebraMap A k c • w := by
        rw [IsScalarTower.algebraMap_smul]
        exact DFunLike.congr_fun h' w
      have G : i (r (i z)) = 0 := DFunLike.congr_fun h'' (i z)
      rw [H,map_smul,smul_eq_zero] at G
      have F := H z
      rw [G.resolve_left hc',map_zero] at F
      exact (smul_eq_zero.mp F.symm).resolve_left hc'
    exact hxy ((aux x).trans (aux y).symm)
  rw [Module.support_eq_zeroLocus] at hn
  change ¬ (Module.annihilator A e.range : Set A) ⊆ p.asIdeal at hn
  obtain ⟨t,ht,ht'⟩ := Set.not_subset.mp hn
  refine ⟨t,ht',fun x => ?_⟩
  exact congrArg Subtype.val (Module.mem_annihilator.mp ht (e.rangeRestrict x))

private lemma Pair.scale {p : PrimeSpectrum A} {d : M →ₗ[A] N} {c : A} {h : N →ₗ[A] M}
    (H : Pair p d c h) (t : A) : Pair p d (t*c) (t • h) := by
  constructor
  · intro x
    simp [H.1,smul_smul,mul_left_comm,mul_comm]
  · rw [mul_smul, LinearMap.smul_comp, LinearMap.comp_smul, ← smul_sub,
      LinearMap.baseChange_smul,H.2,smul_zero]

variable {P : Type u} [AddCommGroup P] [Module A P]
variable {p : PrimeSpectrum A} {c : A}
  {f : M →ₗ[A] N} {g : N →ₗ[A] P} {a : N →ₗ[A] M} {b : P →ₗ[A] N}

/-- Remove the component in the preceding contractible pair to make consecutive
backward arrows compose to zero. -/
private def norm (c : A) (f : M →ₗ[A] N) (a : N →ₗ[A] M) (b : P →ₗ[A] N) :=
  c • b - f ∘ₗ a ∘ₗ b

private lemma normalize (hg : Pair p g c b) (hfg : ∀ x, g (f x) = 0) :
    Pair p g (c*c) (norm c f a b) := by
  have H : g ∘ₗ norm c f a b = c • (g ∘ₗ b) := by
    ext x
    simp [norm,hfg]
  constructor
  · intro x
    simp [norm,hfg,hg.1,mul_smul,smul_sub]
  · rw [← LinearMap.comp_assoc,H,LinearMap.smul_comp,LinearMap.comp_assoc,
      mul_smul, ← smul_sub, LinearMap.baseChange_smul,hg.2,smul_zero]

private lemma norm_zero (ha : Pair p f c a) (x : P) :
    a (norm c f a b x) = 0 := by simp [norm,ha.1]

private lemma Pair.fiber (H : Pair p f c a) :
    let k := p.asIdeal.ResidueField
    f.baseChange k ∘ₗ a.baseChange k ∘ₗ f.baseChange k = c • f.baseChange k := by
  have h := H.2
  rw [LinearMap.baseChange_sub,LinearMap.baseChange_smul,
    LinearMap.baseChange_comp,LinearMap.baseChange_comp] at h
  apply LinearMap.ext
  intro x
  exact (sub_eq_zero.mp (DFunLike.congr_fun h x)).symm

private lemma end_split [Module.Finite A N] (hc : c ∉ p.asIdeal)
    (hf : Pair p f c a) (hg : Pair p g c b) (hfg : ∀ x, g (f x) = 0)
    (hab : ∀ x, a (b x) = 0)
    (hex : ∀ x, g.baseChange p.asIdeal.ResidueField x = 0 →
      ∃ y, f.baseChange p.asIdeal.ResidueField y = x) :
    ∃ t : A, t ∉ p.asIdeal ∧ ∀ x, t • (f (a x) + b (g x)) = t • c • x := by
  let e : N →ₗ[A] N := c • LinearMap.id - (f ∘ₗ a + b ∘ₗ g)
  have he (x) : e (e x) = c • e x := by
    have ha : a (e x) = 0 := by simp [e,hab,hf.1]
    have hb : b (g (e x)) = 0 := by simp [e,hfg,hg.1]
    change c • e x - (f (a (e x)) + b (g (e x))) = _
    rw [ha,hb,map_zero,add_zero,sub_zero]
  let k := p.asIdeal.ResidueField
  have hz : e.baseChange k = 0 := by
    have H : g ∘ₗ f = 0 := LinearMap.ext hfg
    have H' := congrArg (LinearMap.baseChange k) H
    rw [LinearMap.baseChange_comp,LinearMap.baseChange_zero] at H'
    apply LinearMap.ext
    intro x
    have hx : g.baseChange k (e.baseChange k x) = 0 := by
      have h₁ : g.baseChange k (f.baseChange k (a.baseChange k x)) = 0 :=
        DFunLike.congr_fun H' _
      have h₂ : g.baseChange k (b.baseChange k (g.baseChange k x)) = c • g.baseChange k x :=
        DFunLike.congr_fun hg.fiber x
      simp only [e,LinearMap.baseChange_sub,LinearMap.baseChange_smul,LinearMap.baseChange_id,
        LinearMap.baseChange_add,LinearMap.baseChange_comp,LinearMap.sub_apply,
        LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,LinearMap.comp_apply,
        map_sub,map_add,LinearMap.map_smul_of_tower,h₁,h₂,zero_add,sub_self]
    obtain ⟨y,hy⟩ := hex _ hx
    have h₁ : f.baseChange k (a.baseChange k (f.baseChange k y)) = c • f.baseChange k y :=
      DFunLike.congr_fun hf.fiber y
    have h₂ : g.baseChange k (f.baseChange k y) = 0 := DFunLike.congr_fun H' _
    have h₃ : e.baseChange k (f.baseChange k y) = 0 := by
      simp [e,LinearMap.baseChange_sub,LinearMap.baseChange_smul,LinearMap.baseChange_id,
        LinearMap.baseChange_add,LinearMap.baseChange_comp,h₁,h₂]
    rw [show f.baseChange k y = e.baseChange k x from hy] at h₃
    have hei : e ∘ₗ e = c • e := LinearMap.ext he
    have hei' := congrArg (LinearMap.baseChange k) hei
    rw [LinearMap.baseChange_comp,LinearMap.baseChange_smul] at hei'
    have Hc : algebraMap A k c • e.baseChange k x = 0 := by
      rw [IsScalarTower.algebraMap_smul]
      exact (DFunLike.congr_fun hei' x).symm.trans h₃
    exact (smul_eq_zero.mp Hc).resolve_left (mt Ideal.algebraMap_residueField_eq_zero.mp hc)
  obtain ⟨t,ht,H⟩ := kill p c hc e he hz
  refine ⟨t,ht,fun x => ?_⟩
  have h : t • (c • x - (f (a x) + b (g x))) = 0 := H x
  rw [smul_sub,sub_eq_zero] at h
  exact h.symm

/-- Clear all denominators simultaneously on a finite interval. -/
private lemma common (p : PrimeSpectrum A) (s : Finset ℤ) (Q : ℤ → A → Prop)
    (H : ∀ i, ∃ t, t ∉ p.asIdeal ∧ Q i t)
    (out : ∀ i, i ∉ s → ∀ t, Q i t)
    (scale : ∀ i t, Q i t → ∀ r, Q i (r*t)) :
    ∃ c, c ∉ p.asIdeal ∧ ∀ i, Q i c := by
  choose t ht h using H
  refine ⟨∏ i ∈ s, t i, ?_, fun i => ?_⟩
  · rw [Ideal.IsPrime.prod_mem_iff]
    exact fun ⟨i,_,hi⟩ => ht i hi
  · by_cases hi : i ∈ s
    · rw [← s.prod_erase_mul t hi]
      exact scale i _ (h i) _
    · exact out i hi _

private lemma zero_out (K : Cochain A) {i : ℤ} (hi : IsZero (K.X i)) (x : K.X i) :
    x = 0 := by
  have H : 𝟙 (K.X i) = 0 := hi.eq_of_src _ _
  exact ConcreteCategory.congr_hom H x

private lemma pairs (K : Cochain A) (hK : BoundedFiniteProjective K) (p : PrimeSpectrum A) :
    ∃ c : A, c ∉ p.asIdeal ∧ ∃ h : ∀ i j : ℤ, K.X j →ₗ[A] K.X i,
      ∀ i j, i + 1 = j → Pair p (K.d i j).hom c (h i j) := by
  obtain ⟨⟨a,b,hb⟩,hp⟩ := hK
  let Q (i : ℤ) (t : A) := ∃ h, Pair p (K.d i (i+1)).hom t h
  have H (i) : ∃ t, t ∉ p.asIdeal ∧ Q i t := by
    have := (hp i).1
    have := (hp (i+1)).2
    exact pivot p _
  have out (i) (hi : i ∉ Finset.Icc a b) (t) : Q i t := by
    simp only [Finset.mem_Icc] at hi
    have hd : (K.d i (i+1)).hom = 0 := by
      ext x
      rw [zero_out K (hb i (by omega)) x,map_zero,map_zero]
    refine ⟨0, by simp, ?_⟩
    simp [hd,LinearMap.baseChange_zero]
  obtain ⟨c,hc,Hc⟩ := common p _ Q H out
    (fun _ _ ⟨h,hh⟩ r => ⟨_, hh.scale r⟩)
  have H' (i j) : ∃ h, i + 1 = j → Pair p (K.d i j).hom c h := by
    by_cases he : i + 1 = j
    · subst j
      obtain ⟨h,hh⟩ := Hc i
      exact ⟨h,fun _ => hh⟩
    · exact ⟨0,fun e => (he e).elim⟩
  choose h hh using H'
  exact ⟨c,hc,h,hh⟩

private lemma dd (K : Cochain A) (i j k : ℤ) (x : K.X i) :
    K.d j k (K.d i j x) = 0 := ConcreteCategory.congr_hom (K.d_comp_d i j k) x

private lemma at_exact (K : Cochain A) (p : PrimeSpectrum A) (i j k : ℤ)
    (hi : i+1 = j) (hk : j+1 = k)
    (he : (SchemeFoundations.PerfectComplex.baseChange (algebraMap A p.asIdeal.ResidueField) K).ExactAt j) :
    ∀ x, (K.d j k).hom.baseChange p.asIdeal.ResidueField x = 0 →
      ∃ y, (K.d i j).hom.baseChange p.asIdeal.ResidueField y = x := by
  rw [HomologicalComplex.exactAt_iff' _ i j k (ComplexShape.prev_eq' _ hi)
    (ComplexShape.next_eq' _ hk), ShortComplex.moduleCat_exact_iff] at he
  let L := p.asIdeal.ResidueField
  let Q (alg : Algebra A L) : Prop :=
    letI := alg
    ∀ x, (K.d j k).hom.baseChange L x = 0 → ∃ y, (K.d i j).hom.baseChange L y = x
  exact (congrArg Q (toAlgebra_algebraMap (R := A) (S := L))).mp he

theorem cancellation : Specs.GeoVolumeTwo.CohBase.cancellation.{u} := by
  intro A _ K hK p
  obtain ⟨r,hr,z,hz⟩ := pairs K hK p
  let c := r*r
  have hc : c ∉ p.asIdeal := p.isPrime.mul_notMem hr hr
  let h (i j : ℤ) := norm r (K.d (i-1) i).hom (z (i-1) i) (z i j)
  have hh (i j : ℤ) (e : i+1 = j) : Pair p (K.d i j).hom c (h i j) :=
    normalize (hz i j e) (dd K (i-1) i j)
  have sq (i j k : ℤ) (e : i+1 = j) (x : K.X k) : h i j (h j k x) = 0 := by
    have H : z i j (h j k x) = 0 := by
      unfold h
      rw [show j-1 = i by omega]
      exact norm_zero (hz i j e) x
    change r • z i j (h j k x) - K.d (i-1) i (z (i-1) i (z i j (h j k x))) = 0
    rw [H,smul_zero,map_zero,map_zero,sub_zero]
  obtain ⟨⟨a,b,hb⟩,hp⟩ := hK
  let Q (j : ℤ) (t : A) := ∀ i k, i+1 = j → j+1 = k →
    (SchemeFoundations.PerfectComplex.baseChange (algebraMap A p.asIdeal.ResidueField) K).ExactAt j →
    ∀ x, t • (K.d i j (h i j x) + h j k (K.d j k x)) = t • c • x
  have H (j) : ∃ t, t ∉ p.asIdeal ∧ Q j t := by
    by_cases he : (SchemeFoundations.PerfectComplex.baseChange (algebraMap A p.asIdeal.ResidueField) K).ExactAt j
    · have := (hp j).1
      have hj : j-1+1 = j := by omega
      obtain ⟨t,ht,Ht⟩ := end_split hc (hh (j-1) j hj) (hh j (j+1) rfl)
        (dd K _ _ _) (sq _ _ _ hj) (at_exact K p _ _ _ hj rfl he)
      refine ⟨t,ht,?_⟩
      intro i k hi hk _
      subst k
      rw [show i = j-1 by omega]
      exact Ht
    · exact ⟨1,p.isPrime.one_notMem,fun _ _ _ _ e => (he e).elim⟩
  have out (j) (hj : j ∉ Finset.Icc a b) (t) : Q j t := by
    simp only [Finset.mem_Icc] at hj
    intro i k hi hk he x
    exact (zero_out K (hb j (by omega)) _).trans (zero_out K (hb j (by omega)) _).symm
  obtain ⟨t,ht,Ht⟩ := common p _ Q H out (by
    intro j s hs u i k hi hk he x
    rw [mul_smul,mul_smul,hs i k hi hk he x])
  refine ⟨t*c,p.isPrime.mul_notMem ht hc,fun i j => t • h i j,
    fun i j e => ((hh i j e).scale t).1, ?_, fun i j e => ((hh i j e).scale t).fiber, ?_⟩
  · intro i j k hi hk x
    simp [sq i j k hi]
  · intro i j k hi hk he x
    simpa only [LinearMap.smul_apply,map_smul,smul_add,mul_smul] using Ht j i k hi hk he x


open private SchemeFoundations.PerfectComplex.boundedFiniteProjective_baseChange from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PerfectComplexFiberDimensions

open Specs.SchemeFoundations.ProperPerfectCohomologyModel in
theorem tower : Specs.GeoVolumeTwo.CohBase.tower.{u} := by
  intro A _ X p _ F hF hFlat
  obtain ⟨K,hK,hm,ht,_⟩ := proper p F hF hFlat
  refine ⟨K,hK,hm,fun φ => ⟨SchemeFoundations.PerfectComplex.boundedFiniteProjective_baseChange φ.hom K hK,?_⟩⟩
  intro D ψ T q
  obtain ⟨e⟩ := ht T q
  exact ⟨(HomologicalComplex.homologyFunctor _ _ (q : ℤ)).mapIso
    ((extendComplexComp φ ψ).symm.app K) ≪≫ e⟩


private lemma retract (K : Cochain A) (hK : BoundedFiniteProjective K)
    (e : K ⟶ K) (he : e ≫ e = e) (H : Homotopy e 0) :
    ∃ L : Cochain A, BoundedFiniteProjective L ∧
      (∀ j, e.f j = 𝟙 _ → IsZero (L.X j)) ∧
      ∃ (i : L ⟶ K) (r : K ⟶ L), i ≫ r = 𝟙 L ∧ Nonempty (Homotopy (r ≫ i) (𝟙 _)) := by
  obtain ⟨L,i,r,hi,hr⟩ := IsIdempotentComplete.idempotents_split K _
    (Idempotents.idem_of_id_sub_idem e he)
  have ir (j) : i.f j ≫ r.f j = 𝟙 _ := HomologicalComplex.congr_hom hi j
  refine ⟨L, ⟨?_,?_⟩, ?_, i,r,hi,?_⟩
  · obtain ⟨a,b,hb⟩ := hK.1
    refine ⟨a,b,fun j hj => ?_⟩
    rw [IsZero.iff_id_eq_zero,← ir j,(hb j hj).eq_of_tgt (i.f j) 0,zero_comp]
  · intro j
    obtain ⟨hf,hp⟩ := hK.2 j
    refine ⟨Module.Finite.of_surjective (r.f j).hom (fun x => ⟨i.f j x,?_⟩),
      Module.Projective.of_split (i.f j).hom (r.f j).hom ?_⟩
    · exact ConcreteCategory.congr_hom (ir j) x
    · exact congrArg ModuleCat.Hom.hom (ir j)
  · intro j hj
    have h : r.f j ≫ i.f j = 𝟙 _ - e.f j := HomologicalComplex.congr_hom hr j
    rw [hj,sub_self] at h
    have g := congrArg (fun z => i.f j ≫ z) h
    rw [← Category.assoc,ir,Category.id_comp,comp_zero] at g
    rw [IsZero.iff_id_eq_zero,← ir j,g,zero_comp]
  · rw [hr]
    refine ⟨Homotopy.symm (Homotopy.equivSubZero.symm ?_)⟩
    rw [sub_sub_cancel]
    exact H

variable {B : Type u} [CommRing B]
open scoped ChangeOfRings in
private lemma map_scalar (φ : A →+* B) (X : ModuleCat.{u} A) (f : X ⟶ X) (c : A) :
    (extend φ).map (c • f) = φ c • (extend φ).map f := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  let := φ.toAlgebra
  change (1 : B) ⊗ₜ[A] (c • f x) = φ c • ((1 : B) ⊗ₜ[A] f x)
  rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
    TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  rfl

private lemma map_scaled (φ : A →+* B) (K : Cochain A) (f : K ⟶ K) (c : A) :
    let G := (extend φ).mapHomologicalComplex (ComplexShape.up ℤ)
    G.map (c • f) = φ c • G.map f := by
  apply HomologicalComplex.hom_ext
  intro j
  exact map_scalar φ _ (f.f j) c

open Homotopy in
theorem restrictDegrees : Specs.GeoVolumeTwo.CohBase.restrictDegrees.{u} := by
  intro A _ K hK p
  obtain ⟨c,hc,h,hd,hs,_,hex⟩ := cancellation K hK p
  let w : ∀ i j, (ComplexShape.up ℤ).Rel j i → (K.X i ⟶ K.X j) :=
    fun i j _ => ModuleCat.ofHom (h j i)
  let e : K ⟶ K := nullHomotopicMap' w
  have ew (j : ℤ) (x : K.X j) :
      e.f j x = h j (j+1) (K.d j (j+1) x) + K.d (j-1) j (h (j-1) j x) := by
    have hi : (ComplexShape.up ℤ).Rel (j-1) j := show j-1+1 = j by omega
    have hk : (ComplexShape.up ℤ).Rel j (j+1) := rfl
    unfold e
    rw [nullHomotopicMap'_f hi hk]
    rfl
  have ee : e ≫ e = c • e := by
    apply HomologicalComplex.hom_ext
    intro j
    ext x
    change e.f j (e.f j x) = c • e.f j x
    have hi : j-1+1 = j := by omega
    rw [ew,ew,map_add,dd,add_zero,map_add,hs _ _ _ hi rfl,zero_add,
      hd _ _ hi,hd _ _ rfl,map_smul,smul_add]
  refine ⟨c,hc,?_⟩
  intro B _ φ hu
  obtain ⟨b,hb⟩ := hu.exists_left_inv
  let G := (extend φ).mapHomologicalComplex (ComplexShape.up ℤ)
  let E := b • G.map e
  have hE : E ≫ E = E := by
    unfold E
    rw [Linear.smul_comp, Linear.comp_smul,← G.map_comp,ee,
      map_scaled,← mul_smul b (φ c),hb,one_smul]
  have ht : Homotopy E 0 := by
    have H : Homotopy (G.map e) (G.map 0) := (extend φ).mapHomotopy (nullHomotopy' w)
    have H' := H.smul b
    rw [G.map_zero,smul_zero] at H'
    exact H'
  obtain ⟨L,hL,hj,T⟩ := retract _ (SchemeFoundations.PerfectComplex.boundedFiniteProjective_baseChange
    φ K hK) E hE ht
  refine ⟨L,hL,?_,T⟩
  intro j he
  apply hj
  have H : e.f j = c • 𝟙 _ := by
    ext x
    change e.f j x = c • x
    rw [ew,add_comm]
    exact hex _ _ _ (by omega) rfl he x
  change b • (extend φ).map (e.f j) = 𝟙 _
  rw [H,map_scalar,(extend φ).map_id,← mul_smul,hb,one_smul]

end GeoVolumeTwo.CohBase
