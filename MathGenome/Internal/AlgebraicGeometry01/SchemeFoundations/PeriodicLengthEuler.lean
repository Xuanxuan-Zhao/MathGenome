import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.PeriodicLengthEuler
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionOfCycles
import Batteries.Tactic.OpenPrivate

open CategoryTheory
open Specs.SchemeFoundations.CartierRestrictionOfCycles (intLength mulMap MulCoker)

namespace SchemeFoundations.PeriodicLengthEuler

open private length_of_exact_middle from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionOfCycles

universe u v

noncomputable section

variable {R : Type u} [CommRing R]
variable {M N P Q U V : Type v}
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
variable [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]

open Differentials

private theorem intLength_congr (e : M ≃ₗ[R] N) : intLength R M = intLength R N :=
  congrArg (fun n : ℕ∞ => (n.toNat : ℤ)) e.length_eq

/-- The two degrees, with a differential in both directions. -/
private def periodicShape : ComplexShape Bool where
  Rel i j := j = !i
  next_eq h h' := h.trans h'.symm
  prev_eq h h' := Bool.not_inj (h.symm.trans h')

private def periodicComplex (A : Differentials R M N) :
    HomologicalComplex (ModuleCat.{v} R) periodicShape where
  X
    | false => ModuleCat.of R M
    | true => ModuleCat.of R N
  d
    | false, true => ModuleCat.ofHom A.f
    | true, false => ModuleCat.ofHom A.g
    | false, false => 0
    | true, true => 0
  shape i j h := by
    cases i <;> cases j <;> first | rfl | exact (h rfl).elim
  d_comp_d' i j k hij hjk := by
    cases i <;> cases j <;> cases k <;>
      first | (exfalso; exact Bool.noConfusion hij) | (exfalso; exact Bool.noConfusion hjk) |
        exact ModuleCat.hom_ext A.gf | exact ModuleCat.hom_ext A.fg

private def periodicMap {A : Differentials R M N} {B : Differentials R P Q}
    {i : M →ₗ[R] P} {j : N →ₗ[R] Q} (h : A.Commutes B i j) :
    periodicComplex A ⟶ periodicComplex B where
  f
    | false => ModuleCat.ofHom i
    | true => ModuleCat.ofHom j
  comm' a b hab := by
    cases a <;> cases b <;>
      first | (exfalso; exact Bool.noConfusion hab) |
        exact ModuleCat.hom_ext h.1.symm | exact ModuleCat.hom_ext h.2.symm

private def periodicShortComplex
    {A : Differentials R M N} {B : Differentials R P Q} {C : Differentials R U V}
    {i₀ : M →ₗ[R] P} {i₁ : N →ₗ[R] Q} {p₀ : P →ₗ[R] U} {p₁ : Q →ₗ[R] V}
    (hi : A.Commutes B i₀ i₁) (hp : B.Commutes C p₀ p₁)
    (h₀ : Function.Exact i₀ p₀) (h₁ : Function.Exact i₁ p₁) :
    ShortComplex (HomologicalComplex (ModuleCat.{v} R) periodicShape) :=
  ShortComplex.mk (periodicMap hi) (periodicMap hp) (by
    apply HomologicalComplex.Hom.ext
    funext b
    cases b
    · exact ModuleCat.hom_ext h₀.linearMap_comp_eq_zero
    · exact ModuleCat.hom_ext h₁.linearMap_comp_eq_zero)

private def quotientHomologyEquiv (S : ShortComplex (ModuleCat.{v} R)) :
    S.homology ≃ₗ[R] (S.g.hom.ker ⧸ S.f.hom.range.comap S.g.hom.ker.subtype) :=
  S.moduleCatHomologyIso.toLinearEquiv.trans (Submodule.quotEquivOfEq _ _
    (LinearMap.range_codRestrict S.g.hom.ker S.f.hom S.moduleCat_zero_apply))

private def periodicHomologyFirst (A : Differentials R M N) :
    (periodicComplex A).homology false ≃ₗ[R] A.firstHomology := by
  let K := periodicComplex A
  let e : K.homology false ≅ (K.sc' true false true).homology :=
    K.homologyIsoSc' true false true
      (periodicShape.prev_eq' (show periodicShape.Rel true false from rfl))
      (periodicShape.next_eq' (show periodicShape.Rel false true from rfl))
  exact e.toLinearEquiv.trans (quotientHomologyEquiv (K.sc' true false true))

private def periodicHomologySecond (A : Differentials R M N) :
    (periodicComplex A).homology true ≃ₗ[R] A.secondHomology := by
  let K := periodicComplex A
  let e : K.homology true ≅ (K.sc' false true false).homology :=
    K.homologyIsoSc' false true false
      (periodicShape.prev_eq' (show periodicShape.Rel false true from rfl))
      (periodicShape.next_eq' (show periodicShape.Rel true false from rfl))
  exact e.toLinearEquiv.trans (quotientHomologyEquiv (K.sc' false true false))

private theorem finiteMiddle (S : ShortComplex (ModuleCat.{v} R))
    (h : S.Exact) (ha : IsFiniteLength R S.X₁) (hc : IsFiniteLength R S.X₃) :
    IsFiniteLength R S.X₂ := by
  have hk : IsFiniteLength R S.g.hom.ker := by
    rw [← h.moduleCat_range_eq_ker]
    exact ha.of_surjective (f := S.f.hom.rangeRestrict) S.f.hom.surjective_rangeRestrict
  have hi := hc.of_injective (f := S.g.hom.range.subtype) (Submodule.subtype_injective _)
  rw [← Module.length_ne_top_iff, Module.length_eq_add_of_exact S.g.hom.ker.subtype
    S.g.hom.rangeRestrict (Submodule.subtype_injective _) S.g.hom.surjective_rangeRestrict
    (by rw [LinearMap.exact_iff, Submodule.range_subtype, LinearMap.ker_rangeRestrict])]
  exact (ENat.add_lt_top.mpr ⟨(Module.length_ne_top_iff.mpr hk).lt_top,
    (Module.length_ne_top_iff.mpr hi).lt_top⟩).ne

theorem addOfShortExact : addOfShortExactType.{u,v} := by
  intro R _ M N P Q U V _ _ _ _ _ _ _ _ _ _ _ _ A B C i₀ i₁ p₀ p₁ hi hp
    hi₀ hi₁ he₀ he₁ hp₀ hp₁ hfin
  let S := periodicShortComplex hi hp he₀ he₁
  have hs : S.ShortExact := by
    apply HomologicalComplex.shortExact_of_degreewise_shortExact
    intro b
    cases b
    · refine ShortComplex.ShortExact.mk'
        ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr he₀) ?_ ?_
      · exact (ModuleCat.mono_iff_injective (ModuleCat.ofHom i₀)).mpr hi₀
      · exact (ModuleCat.epi_iff_surjective (ModuleCat.ofHom p₀)).mpr hp₀
    · refine ShortComplex.ShortExact.mk'
        ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr he₁) ?_ ?_
      · exact (ModuleCat.mono_iff_injective (ModuleCat.ofHom i₁)).mpr hi₁
      · exact (ModuleCat.epi_iff_surjective (ModuleCat.ofHom p₁)).mpr hp₁
  have h₀ : periodicShape.Rel false true := rfl
  have h₁ : periodicShape.Rel true false := rfl
  have eA₀ := periodicHomologyFirst A
  have eA₁ := periodicHomologySecond A
  have eB₀ := periodicHomologyFirst B
  have eB₁ := periodicHomologySecond B
  have eC₀ := periodicHomologyFirst C
  have eC₁ := periodicHomologySecond C
  have transfer {T : ModuleCat.{v} R} {W : Type v} [AddCommGroup W] [Module R W]
      (e : T ≃ₗ[R] W) : IsFiniteLength R T ↔ IsFiniteLength R W :=
    ⟨fun h => h.of_surjective e.surjective, fun h => h.of_injective e.injective⟩
  have tA : A.FiniteHomology ↔
      IsFiniteLength R (S.X₁.homology false) ∧ IsFiniteLength R (S.X₁.homology true) :=
    (and_congr (transfer eA₀) (transfer eA₁)).symm
  have tB : B.FiniteHomology ↔
      IsFiniteLength R (S.X₂.homology false) ∧ IsFiniteLength R (S.X₂.homology true) :=
    (and_congr (transfer eB₀) (transfer eB₁)).symm
  have tC : C.FiniteHomology ↔
      IsFiniteLength R (S.X₃.homology false) ∧ IsFiniteLength R (S.X₃.homology true) :=
    (and_congr (transfer eC₀) (transfer eC₁)).symm
  -- The six exact triples form a cycle with one connecting map in each parity.
  have hA₀ := hs.homology_exact₁ true false h₁
  have hA₁ := hs.homology_exact₁ false true h₀
  have hB₀ := hs.homology_exact₂ false
  have hB₁ := hs.homology_exact₂ true
  have hC₀ := hs.homology_exact₃ false true h₀
  have hC₁ := hs.homology_exact₃ true false h₁
  rw [tA, tB, tC] at hfin ⊢
  obtain ⟨⟨a₀, a₁⟩, ⟨b₀, b₁⟩, ⟨c₀, c₁⟩⟩ :
      (IsFiniteLength R (S.X₁.homology false) ∧ IsFiniteLength R (S.X₁.homology true)) ∧
      (IsFiniteLength R (S.X₂.homology false) ∧ IsFiniteLength R (S.X₂.homology true)) ∧
      (IsFiniteLength R (S.X₃.homology false) ∧ IsFiniteLength R (S.X₃.homology true)) := by
    rcases hfin with ⟨a, b⟩ | ⟨a, c⟩ | ⟨b, c⟩
    · exact ⟨a, b, finiteMiddle _ hC₀ b.1 a.2, finiteMiddle _ hC₁ b.2 a.1⟩
    · exact ⟨a, ⟨finiteMiddle _ hB₀ a.1 c.1, finiteMiddle _ hB₁ a.2 c.2⟩, c⟩
    · exact ⟨⟨finiteMiddle _ hA₀ c.2 b.1, finiteMiddle _ hA₁ c.1 b.2⟩, b, c⟩
  refine ⟨⟨a₀, a₁⟩, ⟨b₀, b₁⟩, ⟨c₀, c₁⟩, ?_⟩
  have a₀' := length_of_exact_middle _ hA₀ a₀
  have a₁' := length_of_exact_middle _ hA₁ a₁
  have b₀' := length_of_exact_middle _ hB₀ b₀
  have b₁' := length_of_exact_middle _ hB₁ b₁
  have c₀' := length_of_exact_middle _ hC₀ c₀
  have c₁' := length_of_exact_middle _ hC₁ c₁
  let i := HomologicalComplex.homologyMap S.f
  let p := HomologicalComplex.homologyMap S.g
  let d₀ := hs.δ false true h₀
  let d₁ := hs.δ true false h₁
  change intLength R (S.X₁.homology false) = intLength R d₁.hom.range +
    intLength R (i false).hom.range at a₀'
  change intLength R (S.X₁.homology true) = intLength R d₀.hom.range +
    intLength R (i true).hom.range at a₁'
  change intLength R (S.X₂.homology false) = intLength R (i false).hom.range +
    intLength R (p false).hom.range at b₀'
  change intLength R (S.X₂.homology true) = intLength R (i true).hom.range +
    intLength R (p true).hom.range at b₁'
  change intLength R (S.X₃.homology false) = intLength R (p false).hom.range +
    intLength R d₀.hom.range at c₀'
  change intLength R (S.X₃.homology true) = intLength R (p true).hom.range +
    intLength R d₁.hom.range at c₁'
  unfold Differentials.euler
  rw [← intLength_congr eA₀, ← intLength_congr eA₁, ← intLength_congr eB₀, ← intLength_congr eB₁,
    ← intLength_congr eC₀, ← intLength_congr eC₁]
  change intLength R (S.X₂.homology false) - intLength R (S.X₂.homology true) =
    (intLength R (S.X₁.homology false) - intLength R (S.X₁.homology true)) +
      (intLength R (S.X₃.homology false) - intLength R (S.X₃.homology true))
  omega

private theorem intLength_of_shortExact (i : M →ₗ[R] N) (p : N →ₗ[R] P)
    (hi : Function.Injective i) (hp : Function.Surjective p) (hex : Function.Exact i p)
    (hM : IsFiniteLength R M) (hP : IsFiniteLength R P) :
    IsFiniteLength R N ∧ intLength R N = intLength R M + intLength R P := by
  have h := Module.length_eq_add_of_exact i p hi hp hex
  have hm := Module.length_ne_top_iff.mpr hM
  have hp' := Module.length_ne_top_iff.mpr hP
  refine ⟨Module.length_ne_top_iff.mp (h ▸ ?_), ?_⟩
  · exact (ENat.add_lt_top.mpr ⟨hm.lt_top, hp'.lt_top⟩).ne
  · unfold intLength
    rw [h, ENat.toNat_add hm hp', Int.natCast_add]

private theorem length_ker_add_range (f : M →ₗ[R] N) (hM : IsFiniteLength R M) :
    intLength R M = intLength R f.ker + intLength R f.range :=
  (intLength_of_shortExact f.ker.subtype f.rangeRestrict (Submodule.subtype_injective _)
    f.surjective_rangeRestrict (by
      rw [LinearMap.exact_iff, Submodule.range_subtype, LinearMap.ker_rangeRestrict])
    (hM.of_injective (f := f.ker.subtype) (Submodule.subtype_injective _))
    (hM.of_surjective (f := f.rangeRestrict) f.surjective_rangeRestrict)).2

private theorem length_cyclesQuotient (f : M →ₗ[R] N) (g : N →ₗ[R] M)
    (hfg : f.comp g = 0) (hM : IsFiniteLength R M) :
    IsFiniteLength R (cyclesQuotient f g) ∧
      intLength R f.ker = intLength R g.range + intLength R (cyclesQuotient f g) := by
  let I := g.range.comap f.ker.subtype
  have hk := hM.of_injective (f := f.ker.subtype) (Submodule.subtype_injective _)
  have hI := hk.of_injective (f := I.subtype) (Submodule.subtype_injective _)
  have hq := hk.of_surjective (f := I.mkQ) (Submodule.mkQ_surjective _)
  have e : I ≃ₗ[R] g.range := Submodule.comapSubtypeEquivOfLe
    (by rintro x ⟨z, rfl⟩; exact DFunLike.congr_fun hfg z)
  have h := (intLength_of_shortExact I.subtype I.mkQ (Submodule.subtype_injective _)
    (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ I) hI hq).2
  rw [intLength_congr e] at h
  exact ⟨hq, h⟩

theorem ofFiniteLength : ofFiniteLengthType.{u,v} := by
  intro R _ M _ _ A hM
  obtain ⟨hf, lf⟩ := length_cyclesQuotient A.f A.g A.fg hM
  obtain ⟨hg, lg⟩ := length_cyclesQuotient A.g A.f A.gf hM
  have ef := length_ker_add_range A.f hM
  have eg := length_ker_add_range A.g hM
  refine ⟨⟨hf, hg⟩, ?_⟩
  change intLength R (cyclesQuotient A.f A.g) - intLength R (cyclesQuotient A.g A.f) = 0
  omega

private def restrictTo (A : Differentials R M M) (S : Submodule R M)
    (hf : ∀ x ∈ S, A.f x ∈ S) (hg : ∀ x ∈ S, A.g x ∈ S) :
    Differentials R S S where
  f := A.f.restrict hf
  g := A.g.restrict hg
  fg := LinearMap.ext fun x => Subtype.ext (DFunLike.congr_fun A.fg x.1)
  gf := LinearMap.ext fun x => Subtype.ext (DFunLike.congr_fun A.gf x.1)

private theorem restrictTo_commutes (A : Differentials R M M) (S : Submodule R M)
    (hf : ∀ x ∈ S, A.f x ∈ S) (hg : ∀ x ∈ S, A.g x ∈ S) :
    (restrictTo A S hf hg).Commutes A S.subtype S.subtype :=
  ⟨rfl, rfl⟩

private def descendTo (A : Differentials R M M) (S : Submodule R M)
    (hf : ∀ x ∈ S, A.f x ∈ S) (hg : ∀ x ∈ S, A.g x ∈ S) :
    Differentials R (M ⧸ S) (M ⧸ S) where
  f := S.mapQ S A.f hf
  g := S.mapQ S A.g hg
  fg := by
    apply LinearMap.ext
    intro x
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective S x
    change S.mkQ (A.f (A.g z)) = 0
    rw [show A.f (A.g z) = 0 from DFunLike.congr_fun A.fg z, map_zero]
  gf := by
    apply LinearMap.ext
    intro x
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective S x
    change S.mkQ (A.g (A.f z)) = 0
    rw [show A.g (A.f z) = 0 from DFunLike.congr_fun A.gf z, map_zero]

private theorem descendTo_commutes (A : Differentials R M M) (S : Submodule R M)
    (hf : ∀ x ∈ S, A.f x ∈ S) (hg : ∀ x ∈ S, A.g x ∈ S) :
    A.Commutes (descendTo A S hf hg) S.mkQ S.mkQ :=
  ⟨rfl, rfl⟩

theorem compare : compareType.{u,v} := by
  intro R _ M N _ _ _ _ A B i h hk hc hfin
  have hf (x : M) : i (A.f x) = B.f (i x) := DFunLike.congr_fun h.1 x
  have hg (x : M) : i (A.g x) = B.g (i x) := DFunLike.congr_fun h.2 x
  have hfk : ∀ x ∈ i.ker, A.f x ∈ i.ker := fun x hx => by
    change i (A.f x) = 0
    rw [hf, LinearMap.mem_ker.mp hx, map_zero]
  have hgk : ∀ x ∈ i.ker, A.g x ∈ i.ker := fun x hx => by
    change i (A.g x) = 0
    rw [hg, LinearMap.mem_ker.mp hx, map_zero]
  have hfr : ∀ x ∈ i.range, B.f x ∈ i.range := by
    rintro _ ⟨x, rfl⟩
    exact ⟨A.f x, hf x⟩
  have hgr : ∀ x ∈ i.range, B.g x ∈ i.range := by
    rintro _ ⟨x, rfl⟩
    exact ⟨A.g x, hg x⟩
  let K := restrictTo A i.ker hfk hgk
  let I := restrictTo B i.range hfr hgr
  let C := descendTo B i.range hfr hgr
  have hKI : A.Commutes I i.rangeRestrict i.rangeRestrict :=
    ⟨LinearMap.ext fun x => Subtype.ext (hf x), LinearMap.ext fun x => Subtype.ext (hg x)⟩
  have add₁ := addOfShortExact K A I i.ker.subtype i.ker.subtype i.rangeRestrict i.rangeRestrict
    (restrictTo_commutes A _ hfk hgk) hKI
    (Submodule.subtype_injective _) (Submodule.subtype_injective _)
    (by rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, Submodule.range_subtype])
    (by rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, Submodule.range_subtype])
    i.surjective_rangeRestrict i.surjective_rangeRestrict
  have add₂ := addOfShortExact I B C i.range.subtype i.range.subtype i.range.mkQ i.range.mkQ
    (restrictTo_commutes B _ hfr hgr) (descendTo_commutes B _ hfr hgr)
    (Submodule.subtype_injective _) (Submodule.subtype_injective _)
    (LinearMap.exact_subtype_mkQ _) (LinearMap.exact_subtype_mkQ _)
    (Submodule.mkQ_surjective _) (Submodule.mkQ_surjective _)
  obtain ⟨hkfin, hkzero⟩ := ofFiniteLength K hk
  obtain ⟨hcfin, hczero⟩ := ofFiniteLength C hc
  have iFin : I.FiniteHomology := by
    rcases hfin with ha | hb
    · exact (add₁ (Or.inl ⟨hkfin, ha⟩)).2.2.1
    · exact (add₂ (Or.inr (Or.inr ⟨hb, hcfin⟩))).1
  obtain ⟨-, ha, -, eq₁⟩ := add₁ (Or.inr (Or.inl ⟨hkfin, iFin⟩))
  obtain ⟨-, hb, -, eq₂⟩ := add₂ (Or.inr (Or.inl ⟨iFin, hcfin⟩))
  exact ⟨ha, hb, by omega⟩

private def flip (A : Differentials R M N) : Differentials R N M :=
  ⟨A.g, A.f, A.gf, A.fg⟩

private theorem flip_finite (A : Differentials R M N) :
    (flip A).FiniteHomology ↔ A.FiniteHomology := and_comm

private theorem flip_euler (A : Differentials R M N) :
    (flip A).euler = -A.euler := by
  unfold flip Differentials.euler firstHomology secondHomology
  simp only
  omega

private theorem quotient_length_of_le {J I : Submodule R M} (h : J ≤ I)
    (h₁ : IsFiniteLength R (I ⧸ J.comap I.subtype)) (h₂ : IsFiniteLength R (M ⧸ I)) :
    IsFiniteLength R (M ⧸ J) ∧
      intLength R (M ⧸ J) = intLength R (I ⧸ J.comap I.subtype) + intLength R (M ⧸ I) := by
  let i := (J.comap I.subtype).mapQ J I.subtype le_rfl
  let p := Submodule.factor h
  apply intLength_of_shortExact i p _ (Submodule.factor_surjective h) _ h₁ h₂
  · rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ, Submodule.mkQ_map_self]
  · rw [LinearMap.exact_iff, Submodule.range_mapQ, Submodule.range_subtype]
    change (J.mapQ I LinearMap.id _).ker = _
    rw [Submodule.ker_mapQ, Submodule.comap_id]

theorem scaleFirst : scaleFirstType.{u,v} := by
  intro R _ M _ _ A c hinj hc hA
  let I := A.f.range.comap A.g.ker.subtype
  let J := (c • A.f).range.comap A.g.ker.subtype
  have hJI : J ≤ I := Submodule.comap_mono (LinearMap.range_smul_le_range A.f c)
  have hfk : A.f.range ≤ A.g.ker := by
    rintro _ ⟨z, rfl⟩
    exact DFunLike.congr_fun A.gf z
  let e : I ≃ₗ[R] A.f.range := Submodule.comapSubtypeEquivOfLe hfk
  let q : (I ⧸ J.comap I.subtype) ≃ₗ[R] MulCoker A.f.range c :=
    Submodule.Quotient.equiv _ _ e (by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨w, hw⟩ : (z : M) ∈ (c • A.f).range := hz
        exact ⟨⟨A.f w, LinearMap.mem_range_self _ _⟩, Subtype.ext hw⟩
      · rintro ⟨w, rfl⟩
        obtain ⟨z, hz⟩ := w.2
        refine ⟨e.symm (c • w), ?_, e.apply_symm_apply _⟩
        exact ⟨z, by change c • A.f z = c • (w : M); rw [hz]⟩)
  obtain ⟨hG, lG⟩ := quotient_length_of_le hJI (hc.of_injective q.injective) hA.2
  have hker : (c • A.f).ker = A.f.ker := by
    ext x
    change c • A.f x = 0 ↔ A.f x = 0
    refine ⟨fun h => hinj ?_, fun h => by rw [h, smul_zero]⟩
    change c • A.f x = c • (0 : M)
    rw [h, smul_zero]
  have eqF : (A.scaleFirst c).firstHomology ≃ₗ[R] A.firstHomology := by
    let H (K : Submodule R M) := K ⧸ A.g.range.comap K.subtype
    change H (c • A.f).ker ≃ₗ[R] H A.f.ker
    generalize (c • A.f).ker = L at hker ⊢
    subst L
    exact LinearEquiv.refl R _
  refine ⟨⟨hA.1.of_injective eqF.injective, hG⟩, ?_⟩
  have lF := intLength_congr eqF
  rw [intLength_congr q] at lG
  change intLength R (A.scaleFirst c).firstHomology - intLength R (A.g.ker ⧸ J) =
    intLength R A.firstHomology - intLength R (A.g.ker ⧸ I) -
      intLength R (MulCoker A.f.range c)
  omega

theorem scaleSecond : scaleSecondType.{u,v} := by
  intro R _ M _ _ A c hinj hc hA
  have hcf : IsFiniteLength R (MulCoker (flip A).f.range c) := hc
  obtain ⟨hf, he⟩ := scaleFirst (flip A) c hinj hcf ((flip_finite A).mpr hA)
  change (flip (A.scaleSecond c)).FiniteHomology at hf
  change (flip (A.scaleSecond c)).euler = (flip A).euler - intLength R (MulCoker A.g.range c) at he
  rw [flip_euler, flip_euler] at he
  exact ⟨(flip_finite _).mp hf, by omega⟩

private theorem homology_subsingleton {f : M →ₗ[R] N} {g : N →ₗ[R] M}
    (h : Function.Exact g f) : Subsingleton (cyclesQuotient f g) := by
  apply Submodule.Quotient.subsingleton_iff.mpr
  rw [← LinearMap.exact_iff.mp h]
  exact Submodule.comap_subtype_self _

theorem ofExact (A : Differentials R M N)
    (hf : Function.Exact A.g A.f) (hg : Function.Exact A.f A.g) :
    A.FiniteHomology ∧ A.euler = 0 := by
  have := homology_subsingleton hf
  have := homology_subsingleton hg
  refine ⟨⟨.of_subsingleton, .of_subsingleton⟩, ?_⟩
  unfold Differentials.euler intLength
  rw [Module.length_eq_zero, Module.length_eq_zero]
  rfl

private def contractible (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M] :
    Differentials R M M :=
  ⟨LinearMap.id, 0, LinearMap.comp_zero _, LinearMap.zero_comp _⟩

private theorem contractible_exact :
    (contractible R M).FiniteHomology ∧ (contractible R M).euler = 0 := by
  apply ofExact
  · rw [LinearMap.exact_iff]
    exact LinearMap.ker_id.trans LinearMap.range_zero.symm
  · rw [LinearMap.exact_iff]
    exact LinearMap.ker_zero.trans LinearMap.range_id.symm

private def withContractible (A : Differentials R M M) : Differentials R (M × M) (M × M) where
  f := A.f.prodMap LinearMap.id
  g := A.g.prodMap 0
  fg := LinearMap.ext fun x => Prod.ext (DFunLike.congr_fun A.fg x.1) rfl
  gf := LinearMap.ext fun x => Prod.ext (DFunLike.congr_fun A.gf x.1) rfl

private theorem withContractible_euler (A : Differentials R M M) :
    ((withContractible A).FiniteHomology ↔ A.FiniteHomology) ∧
    (A.FiniteHomology → (withContractible A).euler = A.euler) := by
  let i := LinearMap.inr R M M
  let p := LinearMap.fst R M M
  have hseq := addOfShortExact (contractible R M) (withContractible A) A i i p p
    (by constructor <;> ext x <;> simp [i, contractible, withContractible])
    (by constructor <;> ext x <;> rfl)
    (LinearMap.inr_injective ..) (LinearMap.inr_injective ..)
    Function.Exact.inr_fst Function.Exact.inr_fst
    LinearMap.fst_surjective LinearMap.fst_surjective
  obtain ⟨hd, hzero⟩ := contractible_exact (R := R) (M := M)
  refine ⟨⟨fun h => (hseq (Or.inl ⟨hd, h⟩)).2.2.1,
    fun h => (hseq (Or.inr (Or.inl ⟨hd, h⟩))).2.1⟩, fun h => ?_⟩
  simpa [hzero] using (hseq (Or.inr (Or.inl ⟨hd, h⟩))).2.2.2

/-- The complex for the sum of the exponents becomes an extension of the
two complexes for the summands after adjoining a contractible complex. -/
private theorem powers_add (t : Module.End R M) (n i j : ℕ) (ht : t ^ n = 0) (hij : i+j ≤ n) :
    let A := powers t n i ht (by omega)
    let B := powers t n (i+j) ht hij
    let C := powers t n j ht (by omega)
    ((A.FiniteHomology ∧ B.FiniteHomology) ∨ (A.FiniteHomology ∧ C.FiniteHomology) ∨
      (B.FiniteHomology ∧ C.FiniteHomology)) →
    A.FiniteHomology ∧ B.FiniteHomology ∧ C.FiniteHomology ∧
      B.euler = A.euler + C.euler := by
  dsimp only
  let A := powers t n i ht (by omega)
  let B := powers t n (i+j) ht hij
  let C := powers t n j ht (by omega)
  let a := t ^ i
  let b := t ^ j
  let c := t ^ (n - (i+j))
  have hAf : A.f = a := rfl
  have hAg : A.g = c * b := by
    change t ^ (n-i) = t ^ (n-(i+j)) * t ^ j
    rw [← pow_add, show n - (i+j) + j = n-i by omega]
  have hBf : B.f = b * a := by
    change t ^ (i+j) = t ^ j * t ^ i
    rw [← pow_add, Nat.add_comm j i]
  have hBg : B.g = c := rfl
  have hCf : C.f = b := rfl
  have hCg : C.g = a * c := by
    change t ^ (n-j) = t ^ i * t ^ (n-(i+j))
    rw [← pow_add, show i + (n - (i+j)) = n-j by omega]
  have habc : a * (c * b) = 0 := hAf ▸ hAg ▸ A.fg
  -- The two inclusions are graphs, and the quotient maps subtract the graph coordinates.
  let i₀ : M →ₗ[R] M × M := LinearMap.id.prod a
  let i₁ : M →ₗ[R] M × M := b.prod LinearMap.id
  let p₀ : M × M →ₗ[R] M := LinearMap.snd R M M - a.comp (LinearMap.fst R M M)
  let p₁ : M × M →ₗ[R] M := b.comp (LinearMap.snd R M M) - LinearMap.fst R M M
  have hi : A.Commutes (withContractible B) i₀ i₁ := by
    constructor
    · apply LinearMap.ext
      intro x
      apply Prod.ext
      · change b (A.f x) = B.f x
        rw [hAf, hBf]
        rfl
      · change A.f x = a x
        rw [hAf]
    · apply LinearMap.ext
      intro x
      apply Prod.ext
      · change A.g x = B.g (b x)
        rw [hAg, hBg]
        rfl
      · change a (A.g x) = 0
        rw [hAg]
        exact DFunLike.congr_fun habc x
  have hp : (withContractible B).Commutes C p₀ p₁ := by
    constructor
    · apply LinearMap.ext
      intro x
      change b x.2 - B.f x.1 = C.f (x.2 - a x.1)
      rw [hBf, hCf, map_sub]
      rfl
    · apply LinearMap.ext
      intro x
      change 0 - a (B.g x.1) = C.g (b x.2 - x.1)
      rw [hBg, hCg, map_sub]
      rw [show (a * c) (b x.2) = 0 from DFunLike.congr_fun habc x.2]
      rfl
  have he₀ : Function.Exact i₀ p₀ := by
    intro x
    change x.2 - a x.1 = 0 ↔ x ∈ Set.range i₀
    rw [sub_eq_zero]
    exact ⟨fun h => ⟨x.1, Prod.ext rfl h.symm⟩, by rintro ⟨y, rfl⟩; rfl⟩
  have he₁ : Function.Exact i₁ p₁ := by
    intro x
    change b x.2 - x.1 = 0 ↔ x ∈ Set.range i₁
    rw [sub_eq_zero]
    exact ⟨fun h => ⟨x.2, Prod.ext h rfl⟩, by rintro ⟨y, rfl⟩; rfl⟩
  have add := addOfShortExact A (withContractible B) C i₀ i₁ p₀ p₁ hi hp
    (fun _ _ h => congrArg Prod.fst h) (fun _ _ h => congrArg Prod.snd h) he₀ he₁
    (fun x => ⟨(0, x), by simp [p₀]⟩) (fun x => ⟨(-x, 0), by simp [p₁]⟩)
  obtain ⟨stableFin, stableEuler⟩ := withContractible_euler B
  change ((A.FiniteHomology ∧ B.FiniteHomology) ∨ (A.FiniteHomology ∧ C.FiniteHomology) ∨
      (B.FiniteHomology ∧ C.FiniteHomology)) → _
  intro h
  rw [← stableFin] at h
  obtain ⟨ha, hb, hc, he⟩ := add h
  rw [stableEuler (stableFin.mp hb)] at he
  exact ⟨ha, stableFin.mp hb, hc, he⟩

private theorem differentials_eq {A B : Differentials R M N} (hf : A.f = B.f)
    (hg : A.g = B.g) : A = B := by
  cases A
  cases B
  cases hf
  cases hg
  rfl

private theorem powers_flip (t : Module.End R M) {n j : ℕ}
    (ht : t ^ n = 0) (hj : j ≤ n) :
    powers t n (n-j) ht (Nat.sub_le ..) = flip (powers t n j ht hj) := by
  apply differentials_eq
  · rfl
  · change t ^ (n - (n - j)) = t ^ j
    rw [Nat.sub_sub_self hj]

theorem ofNilpotentPowers : ofNilpotentPowersType.{u,v} := by
  intro R _ M _ _ t n j ht hj hfin
  let D (k : ℕ) := powers t n (min k n) ht (Nat.min_le_right ..)
  let F (k : ℕ) := (D k).FiniteHomology
  let E (k : ℕ) := (D k).euler
  have d_eq (k : ℕ) (hk : k ≤ n) : D k = powers t n k ht hk := by
    apply differentials_eq <;> simp only [D, powers, min_eq_left hk]
  have zeroD : D 0 = contractible R M := by
    rw [d_eq 0 (Nat.zero_le _)]
    apply differentials_eq
    · exact pow_zero _
    · simpa only [powers, contractible, Nat.sub_zero] using ht
  have fzero : F 0 := by
    change (D 0).FiniteHomology
    rw [zeroD]
    exact (contractible_exact (R := R) (M := M)).1
  have ezero : E 0 = 0 := by
    change (D 0).euler = 0
    rw [zeroD]
    exact (contractible_exact (R := R) (M := M)).2
  have flipD (k : ℕ) (hk : k ≤ n) : D (n-k) = flip (D k) := by
    rw [d_eq k hk, d_eq (n-k) (Nat.sub_le ..)]
    exact powers_flip t ht hk
  have fflip (k : ℕ) (hk : k ≤ n) : F (n-k) ↔ F k := by
    unfold F
    rw [flipD k hk, flip_finite]
  have eflip (k : ℕ) (hk : k ≤ n) : E (n-k) = -E k := by
    unfold E
    rw [flipD k hk, flip_euler]
  have add (a b : ℕ) (hab : a+b ≤ n) :
      ((F a ∧ F (a+b)) ∨ (F a ∧ F b) ∨ (F (a+b) ∧ F b)) →
      F a ∧ F (a+b) ∧ F b ∧ E (a+b) = E a + E b := by
    simpa only [F, E, d_eq a (show a ≤ n by omega), d_eq b (show b ≤ n by omega), d_eq _ hab]
      using powers_add t n a b ht hab
  have fj : F j := by simpa only [F, d_eq j hj] using hfin
  suffices E j = 0 by simpa only [E, d_eq j hj] using this
  by_cases hjn : j = n
  · subst j
    simpa only [Nat.sub_zero, ezero, neg_zero] using eflip 0 (Nat.zero_le n)
  have hjlt : j < n := lt_of_le_of_ne hj hjn
  have hn : 0 < n := by omega
  have modularAdd (a b : ℕ) (ha : a < n) (hb : b < n) (fa : F a) (fb : F b) :
      F ((a+b) % n) ∧ E ((a+b) % n) = E a + E b := by
    by_cases h : a+b < n
    · rw [Nat.mod_eq_of_lt h]
      obtain ⟨-, hfin, -, heq⟩ := add a b h.le (Or.inr (Or.inl ⟨fa, fb⟩))
      exact ⟨hfin, heq⟩
    · let s := a+b-n
      have hs : s < n := by dsimp [s]; omega
      have hsa : s+(n-b) = a := by dsimp [s]; omega
      have hcomp : F (n-b) := (fflip b hb.le).mpr fb
      have hsum : F (s+(n-b)) := hsa ▸ fa
      obtain ⟨hfin, -, -, heq⟩ := add s (n-b) (by omega) (Or.inr (Or.inr ⟨hsum, hcomp⟩))
      rw [hsa, eflip b hb.le] at heq
      rw [Nat.mod_eq_sub_mod (by omega : n ≤ a+b), Nat.mod_eq_of_lt hs]
      exact ⟨hfin, by omega⟩
  -- Repeated addition modulo n returns to zero after n steps.
  have multiples (m : ℕ) : F (m*j % n) ∧ E (m*j % n) = (m : ℤ) * E j := by
    induction m with
    | zero => simpa only [Nat.zero_mul, Nat.zero_mod, Int.natCast_zero, zero_mul, ezero]
        using And.intro fzero ezero
    | succ m ih =>
      have hstep := modularAdd (m*j % n) j (Nat.mod_lt _ hn) hjlt ih.1 fj
      rw [Nat.mod_add_mod, ← Nat.succ_mul, ih.2] at hstep
      simpa only [Int.natCast_succ, Int.add_mul, Int.one_mul] using hstep
  have hperiod := (multiples n).2
  rw [Nat.mod_eq_zero_of_dvd (dvd_mul_right n j), ezero] at hperiod
  exact (mul_eq_zero.mp hperiod.symm).resolve_left (by exact_mod_cast hn.ne')

end

end SchemeFoundations.PeriodicLengthEuler
