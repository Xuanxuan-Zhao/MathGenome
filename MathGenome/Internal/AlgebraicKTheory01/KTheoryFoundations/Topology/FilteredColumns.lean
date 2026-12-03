import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.FilteredColumns

namespace KTheoryFoundations.Topology.FilteredColumns

open CategoryTheory
open CategoryTheory.Limits
open Specs.KTheoryFoundations.Topology.FilteredColumns

noncomputable section

universe u v

variable {R : Type u} [CommRing R]
variable {C D : Complex.{u,v} R}

private theorem d_sq (C : Complex.{u,v} R) (i j k : ℕ) (x : C.X i) :
    C.d j k (C.d i j x) = 0 := by
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (C.d_comp_d i j k)) x

private theorem chain_comm (f : C ⟶ D) (i j : ℕ) (x : C.X i) :
    D.d i j (f.f i x) = f.f j (C.d i j x) :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (f.comm i j)) x

private theorem boundary_succ (C : Complex.{u,v} R) (n : ℕ) :
    boundary C (n + 1) = (C.d (n + 1) n).hom := rfl

private theorem boundary_zero (C : Complex.{u,v} R) (x : C.X 0) : boundary C 0 x = 0 := by
  change C.d 0 0 x = 0
  rw [C.shape 0 0 (by decide)]
  rfl

private theorem mem_Z {F : Filtration C} {r p : ℤ} {n : ℕ} {x : C.X n} :
    x ∈ Z F r p n ↔ x ∈ F p n ∧ boundary C n x ∈ F (p - r) (n - 1) :=
  Iff.rfl

private theorem rel_iff {F : Filtration C} {r p : ℤ} {n : ℕ} {x : Z F r p n} :
    x ∈ relations F r p n ↔
      ∃ a ∈ Z F (r - 1) (p - 1) n, ∃ b ∈ Z F (r - 1) (p + r - 1) (n + 1),
        a + C.d (n + 1) n b = x.val := by
  change x.val ∈ Z F (r - 1) (p - 1) n ⊔
    (Z F (r - 1) (p + r - 1) (n + 1)).map (C.d (n + 1) n).hom ↔ _
  simp only [Submodule.mem_sup, Submodule.mem_map]
  constructor
  · rintro ⟨a, ha, _, ⟨b, hb, rfl⟩, h⟩
    exact ⟨a, ha, b, hb, h⟩
  · rintro ⟨a, ha, b, hb, h⟩
    exact ⟨a, ha, _, ⟨b, hb, rfl⟩, h⟩

private theorem boundary_mem_transport {F : Filtration C} (n m : ℕ) (h : n - 1 = m)
    (p : ℤ) (x : C.X n) (hx : boundary C n x ∈ F p (n - 1)) :
    C.d n m x ∈ F p m := by subst m; exact hx

private theorem diff_mem_Z {F : Filtration C} {r p p' : ℤ} {n m : ℕ}
    (hp : p - r = p') (hm : n - 1 = m) {x : C.X n} (hx : x ∈ Z F r p n) :
    C.d n m x ∈ Z F r p' m := by
  subst p'
  subst m
  refine mem_Z.mpr ⟨hx.2, ?_⟩

  change C.d (n - 1) (n - 1 - 1) (C.d n (n - 1) x) ∈ F (p - r - r) _
  rw [d_sq]
  exact Submodule.zero_mem _

private def diffOnZ {F : Filtration C} {r p p' : ℤ} {n m : ℕ}
    (hp : p - r = p') (hm : n - 1 = m) :
    Z F r p n →ₗ[R] Z F r p' m :=
  ((C.d n m).hom.comp (Z F r p n).subtype).codRestrict _ fun x =>
    diff_mem_Z hp hm x.property

private lemma diffOnZ_rel {F : Filtration C} {r p p' : ℤ} {n m : ℕ}
    (hp : p - r = p') (hm : n - 1 = m) (hn : 0 < n) :
    relations F r p n ≤ (relations F r p' m).comap (diffOnZ hp hm) := by
  intro x hx
  obtain ⟨a, ha, b, _, he⟩ := rel_iff.mp hx
  have hmn : m + 1 = n := by omega
  subst n
  apply rel_iff.mpr
  refine ⟨0, Submodule.zero_mem _, a, ?_, ?_⟩
  · have he₁ : p' + r - 1 = p - 1 := by omega
    rwa [he₁]
  · change 0 + C.d (m + 1) m a = C.d (m + 1) m x.val
    rw [← he, map_add, d_sq, zero_add, add_zero]

private def pageDiff (F : Filtration C) (r : ℤ) (a b : ℕ × ℕ)
    (h : (pageShape r).Rel a b) (_hr : 1 ≤ r) :
    PageQuotient F r a.1 (a.1 + a.2) →ₗ[R] PageQuotient F r b.1 (b.1 + b.2) := by
  have hp : (a.1 : ℤ) - r = b.1 := by
    have := h.1
    omega
  have hq := h.2
  have hm : a.1 + a.2 - 1 = b.1 + b.2 := by omega
  have hn : 0 < a.1 + a.2 := by omega
  exact (relations F r a.1 (a.1 + a.2)).mapQ
    (relations F r b.1 (b.1 + b.2)) (diffOnZ hp hm) (diffOnZ_rel hp hm hn)

private theorem pageDiff_mk (F : Filtration C) (r : ℤ) (hr : 1 ≤ r)
    (a b : ℕ × ℕ) (h : (pageShape r).Rel a b) (x : Z F r a.1 (a.1 + a.2)) :
    pageDiff F r a b h hr (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk
        ⟨C.d (a.1 + a.2) (b.1 + b.2) x.val, diff_mem_Z (by have := h.1; omega)
          (by have := h.1; have := h.2; omega) x.property⟩ := rfl

open scoped Classical in
private def pageComplex (F : Filtration C) (r : ℤ) (hr : 1 ≤ r) :
    HomologicalComplex (ModuleCat.{v} R) (pageShape r) where
  X a := ModuleCat.of R (PageQuotient F r a.1 (a.1 + a.2))
  d a b := if h : (pageShape r).Rel a b then ModuleCat.ofHom (pageDiff F r a b h hr) else 0
  shape _ _ h := dite_eq_right h
  d_comp_d' a b c hab hbc := by
    rw [dite_eq_left hab, dite_eq_left hbc]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change pageDiff F r b c hbc hr (pageDiff F r a b hab hr (Submodule.Quotient.mk z)) = 0
    rw [pageDiff_mk, pageDiff_mk]
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk 0
    congr 1
    apply Subtype.ext
    exact d_sq _ _ _ _ _

private theorem pageComplex_apply (F : Filtration C) (r : ℤ) (hr : 1 ≤ r)
    (a b : ℕ × ℕ) (h : (pageShape r).Rel a b) (x : Z F r a.1 (a.1 + a.2)) :
    (pageComplex F r hr).d a b (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk
        ⟨C.d (a.1 + a.2) (b.1 + b.2) x.val, diff_mem_Z (by have := h.1; omega)
          (by have := h.1; have := h.2; omega) x.property⟩ := by
  classical
  change (if h : (pageShape r).Rel a b then ModuleCat.ofHom (pageDiff F r a b h hr) else 0) _ = _
  rw [dite_eq_left h]
  exact pageDiff_mk F r hr a b h x

private lemma cast_d (C : Complex.{u,v} R) (i j k : ℕ) (h : j = k) (x : C.X i) :
    (eqToHom (congrArg C.X h)) (C.d i j x) = C.d i k x := by subst k; rfl


section HomologyRepresentatives

variable {ι : Type*} {c : ComplexShape ι}
variable (K : HomologicalComplex (ModuleCat.{v} R) c)

private theorem cycles_injective (i : ι) : Function.Injective (K.iCycles i) :=
  (ModuleCat.mono_iff_injective _).mp inferInstance

private theorem homology_surjective (i : ι) : Function.Surjective (K.homologyπ i) :=
  (ModuleCat.epi_iff_surjective _).mp inferInstance

private theorem cycle_d (i j : ι) (z : K.cycles i) : K.d i j (K.iCycles i z) = 0 := by
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (K.iCycles_d i j)) z

private def liftLinearCycles {M : Type v} [AddCommGroup M] [Module R M] (i : ι)
    (f : M →ₗ[R] K.X i) (hf : ∀ x, K.d i (c.next i) (f x) = 0) :
    M →ₗ[R] K.cycles i :=
  (K.liftCycles (ModuleCat.ofHom f) _ rfl (ModuleCat.hom_ext (LinearMap.ext hf))).hom

private theorem liftLinearCycles_i {M : Type v} [AddCommGroup M] [Module R M] (i : ι)
    (f : M →ₗ[R] K.X i) (hf : ∀ x, K.d i (c.next i) (f x) = 0) (x : M) :
    K.iCycles i (liftLinearCycles K i f hf x) = f x :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (K.liftCycles_i (ModuleCat.ofHom f) _ rfl (ModuleCat.hom_ext (LinearMap.ext hf)))) x

private theorem homology_zero_iff (i : ι) (z : K.cycles i) :
    K.homologyπ i z = 0 ↔ ∃ w : K.X (c.prev i), K.d (c.prev i) i w = K.iCycles i z := by
  let S := K.sc i
  let ec : S.cycles ≅ ModuleCat.of R (LinearMap.ker S.g.hom) := S.moduleCatCyclesIso
  let eh : S.homology ≅ ModuleCat.of R (LinearMap.ker S.g.hom ⧸ S.moduleCatToCycles.range) :=
    S.moduleCatHomologyIso
  have h₁ : eh.hom (K.homologyπ i z) = Submodule.Quotient.mk (ec.hom z) :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (S.π_moduleCatCyclesIso_hom)) z
  have h₂ : (ec.hom z).val = K.iCycles i z :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (S.moduleCatCyclesIso_hom_i)) z
  have hinj := (ModuleCat.mono_iff_injective eh.hom).mp inferInstance
  have hz : K.homologyπ i z = 0 ↔ eh.hom (K.homologyπ i z) = 0 := by
    rw [← map_zero eh.hom.hom]
    exact hinj.eq_iff.symm
  rw [hz, h₁, Submodule.Quotient.mk_eq_zero]
  change (∃ w : S.X₁, S.moduleCatToCycles w = ec.hom z) ↔ _
  simp only [Subtype.ext_iff]
  change (∃ w : S.X₁, S.f w = (ec.hom z).val) ↔ _
  rw [h₂]
  rfl

private theorem chain_prev (n : ℕ) : (ComplexShape.down ℕ).prev n = n + 1 :=
  (ComplexShape.down ℕ).prev_eq' rfl

private theorem chain_next (n : ℕ) : (ComplexShape.down ℕ).next n = n - 1 := by
  cases n with
  | zero => exact ChainComplex.next_nat_zero
  | succ n => exact ChainComplex.next_nat_succ n

private theorem homology_zero_iff_at (i j : ι) (h : c.prev i = j) (z : K.cycles i) :
    K.homologyπ i z = 0 ↔ ∃ w : K.X j, K.d j i w = K.iCycles i z := by
  subst j
  exact homology_zero_iff K i z

private theorem chain_homology_zero_iff (n : ℕ) (z : C.cycles n) :
    C.homologyπ n z = 0 ↔ ∃ w : C.X (n + 1), C.d (n + 1) n w = C.iCycles n z :=
  homology_zero_iff_at C n (n + 1) (chain_prev n) z

end HomologyRepresentatives

section QuotientComparison

variable {M N P : Type v} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
variable [Module R M] [Module R N] [Module R P]

private def quotientIso (U : Submodule R M) (f : M →ₗ[R] N)
    (hf : Function.Surjective f) (hk : U = LinearMap.ker f) : (M ⧸ U) ≃ₗ[R] N :=
  LinearEquiv.ofBijective (U.liftQ f hk.le) ⟨
    LinearMap.ker_eq_bot.mp (U.ker_liftQ_eq_bot' f hk),
    by intro y; obtain ⟨x, rfl⟩ := hf y; exact ⟨Submodule.Quotient.mk x, rfl⟩⟩

private theorem quotientIso_mk (U : Submodule R M) (f : M →ₗ[R] N)
    (hf : Function.Surjective f) (hk : U = LinearMap.ker f) (x : M) :
    quotientIso U f hf hk (Submodule.Quotient.mk x) = f x := rfl

private def compareQuotients (f : M →ₗ[R] N) (g : M →ₗ[R] P)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (hk : f.ker = g.ker) :
    N ≃ₗ[R] P :=
  (quotientIso f.ker f hf rfl).symm.trans (quotientIso f.ker g hg hk)

private theorem compareQuotients_apply (f : M →ₗ[R] N) (g : M →ₗ[R] P)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (hk : f.ker = g.ker) (x : M) :
    compareQuotients f g hf hg hk (f x) = g x := by
  change quotientIso f.ker g hg hk ((quotientIso f.ker f hf rfl).symm
    (quotientIso f.ker f hf rfl (Submodule.Quotient.mk x))) = g x
  rw [LinearEquiv.symm_apply_apply, quotientIso_mk]

end QuotientComparison

section Stable

variable (A : FilteredComplex.{u,v} R)

private theorem stable_Z (r p : ℤ) (n : ℕ) (hp : p < r) (x : A.C.X n) :
    x ∈ Z A.F r p n ↔ x ∈ A.F p n ∧ boundary A.C n x = 0 := by
  rw [mem_Z, A.valid.below _ _ (by omega : p - r < 0), Submodule.mem_bot]

private def stableCycles (r p : ℤ) (n : ℕ) (hp : p < r) :
    Z A.F r p n →ₗ[R] A.C.cycles n :=
  liftLinearCycles A.C n (Z A.F r p n).subtype fun x => by
    rw [chain_next]
    exact ((stable_Z A r p n hp _).mp x.property).2

private theorem stableCycles_i (r p : ℤ) (n : ℕ) (hp : p < r) (x : Z A.F r p n) :
    A.C.iCycles n (stableCycles A r p n hp x) = x.val :=
  liftLinearCycles_i _ _ _ _ _

private def stableToFilteredHomology (r p : ℤ) (n : ℕ) (hp : p < r) :
    Z A.F r p n →ₗ[R] homologyFiltration A.F p n :=
  ((A.C.homologyπ n).hom.comp (stableCycles A r p n hp)).codRestrict _ fun x =>
    ⟨stableCycles A r p n hp x, by
      change A.C.iCycles n (stableCycles A r p n hp x) ∈ A.F p n
      rw [stableCycles_i]
      exact x.property.1, rfl⟩

private theorem stableToFilteredHomology_surj (r p : ℤ) (n : ℕ) (hp : p < r) :
    Function.Surjective (stableToFilteredHomology A r p n hp) := by
  rintro ⟨_, z, hz, rfl⟩
  have hx : A.C.iCycles n z ∈ Z A.F r p n :=
    (stable_Z A r p n hp _).mpr ⟨hz, cycle_d A.C n (n - 1) z⟩
  refine ⟨⟨_, hx⟩, Subtype.ext ?_⟩
  change A.C.homologyπ n (stableCycles A r p n hp ⟨_, hx⟩) = A.C.homologyπ n z
  congr 1
  apply cycles_injective A.C n
  exact stableCycles_i A r p n hp _

private def stableToGraded (r p : ℤ) (n : ℕ) (hp : p < r) :
    Z A.F r p n →ₗ[R] GradedHomology A.F p n :=
  (Submodule.mkQ _).comp (stableToFilteredHomology A r p n hp)

-- In the stable range, the lower relation comes from an actual cycle
-- in filtration p-1, and the other relation comes from a total boundary.
private theorem stableToGraded_ker (r p : ℤ) (n : ℕ) (hp : p < r)
    (hq : (n + 1 : ℕ) ≤ p + r - 1) :
    (stableToGraded A r p n hp).ker = relations A.F r p n := by
  have htop := A.valid.above (p + r - 1) (n + 1) hq
  ext x
  change Submodule.Quotient.mk (stableToFilteredHomology A r p n hp x) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, rel_iff]
  constructor
  · rintro ⟨z, hz, hzclass⟩
    let zx := stableCycles A r p n hp x
    have heq : A.C.homologyπ n (zx - z) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact hzclass.symm
    obtain ⟨b, hb⟩ := (chain_homology_zero_iff n (zx - z)).mp heq
    have hb' : A.C.d (n + 1) n b = x.val - A.C.iCycles n z := by
      simpa only [map_sub, zx, stableCycles_i] using hb
    refine ⟨A.C.iCycles n z, ?_, b, ?_, ?_⟩
    · exact (stable_Z A (r - 1) (p - 1) n (by omega) _).mpr
        ⟨hz, cycle_d A.C n (n - 1) z⟩
    · rw [mem_Z, htop]
      refine ⟨Submodule.mem_top, ?_⟩
      have he : p + r - 1 - (r - 1) = p := by omega
      rw [he, boundary_succ, hb']
      exact (A.F p n).sub_mem x.property.1 (A.valid.mono n (by omega : p - 1 ≤ p) hz)
    · rw [hb', add_comm, sub_add_cancel]
  · rintro ⟨a, ha, b, _, hab⟩
    let az := stableCycles A (r - 1) (p - 1) n (by omega) ⟨a, ha⟩
    let zx := stableCycles A r p n hp x
    have he : A.C.homologyπ n (zx - az) = 0 := by
      apply (chain_homology_zero_iff n _).mpr
      refine ⟨b, ?_⟩
      rw [map_sub]
      change A.C.d (n + 1) n b = A.C.iCycles n (stableCycles A r p n hp x) -
        A.C.iCycles n (stableCycles A (r - 1) (p - 1) n _ ⟨a, ha⟩)
      rw [stableCycles_i, stableCycles_i, ← hab, add_sub_cancel_left]
    refine ⟨az, ?_, ?_⟩
    · change A.C.iCycles n (stableCycles A (r - 1) (p - 1) n _ ⟨a, ha⟩) ∈ A.F (p - 1) n
      rw [stableCycles_i]
      exact ha.1
    · change A.C.homologyπ n az = A.C.homologyπ n zx
      rw [map_sub, sub_eq_zero] at he
      exact he.symm

private def stableIso (r : ℤ) (a : ℕ × ℕ) (hp : (a.1 : ℤ) < r)
    (hq : (a.2 : ℤ) + 1 < r) :
    PageQuotient A.F r a.1 (a.1 + a.2) ≃ₗ[R] GradedHomology A.F a.1 (a.1 + a.2) :=
  quotientIso _ (stableToGraded A r a.1 (a.1 + a.2) hp)
    ((Submodule.mkQ_surjective _).comp (stableToFilteredHomology_surj A _ _ _ hp))
    (stableToGraded_ker A _ _ _ hp (by omega)).symm

private theorem stableIso_mk (r : ℤ) (a : ℕ × ℕ) (hp : (a.1 : ℤ) < r)
    (hq : (a.2 : ℤ) + 1 < r) (x : Z A.F r a.1 (a.1 + a.2)) :
    stableIso A r a hp hq (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (stableToFilteredHomology A r a.1 (a.1 + a.2) hp x) := rfl

private theorem homologyFiltration_bounded (n : ℕ) :
    homologyFiltration A.F (-1) n = ⊥ ∧ homologyFiltration A.F n n = ⊤ := by
  unfold homologyFiltration
  constructor
  · rw [A.valid.below _ _ (by decide), ← LinearMap.ker, LinearMap.ker_eq_bot.mpr
      (cycles_injective A.C n), Submodule.map_bot]
  · rw [A.valid.above _ _ le_rfl, Submodule.comap_top, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr (homology_surjective A.C n)

end Stable

section Transitions

variable {F : Filtration C}

private theorem advance_mem (hF : IsFiltration F) {r p : ℤ} {n : ℕ} {x : C.X n}
    (h : x ∈ Z F (r + 1) p n) : x ∈ Z F r p n :=
  ⟨h.1, hF.mono _ (by omega : p - (r + 1) ≤ p - r) h.2⟩

private def advanceInclusion (hF : IsFiltration F) (r p : ℤ) (n : ℕ) :
    Z F (r + 1) p n →ₗ[R] Z F r p n :=
  (Z F (r + 1) p n).inclusion (fun _ hx => advance_mem hF hx)

private theorem advance_is_cycle (hF : IsFiltration F) (r : ℤ) (hr : 1 ≤ r) (a b : ℕ × ℕ)
    (x : Z F (r + 1) a.1 (a.1 + a.2)) :
    (pageComplex F r hr).d a b (Submodule.Quotient.mk (advanceInclusion hF r a.1 _ x)) = 0 := by
  by_cases h : (pageShape r).Rel a b
  · rw [pageComplex_apply F r hr a b h]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    apply rel_iff.mpr
    have hp := h.1
    have hq := h.2
    have hn : a.1 + a.2 - 1 = b.1 + b.2 := by omega
    refine ⟨C.d (a.1 + a.2) (b.1 + b.2) x.val, ?_, 0, Submodule.zero_mem _, ?_⟩
    · apply mem_Z.mpr
      constructor
      · have he : (a.1 : ℤ) - (r + 1) = (b.1 : ℤ) - 1 := by omega
        have hx := (mem_Z.mp x.property).2
        exact boundary_mem_transport _ _ hn _ _ (he ▸ hx)
      · change C.d (b.1 + b.2) (b.1 + b.2 - 1) (C.d (a.1 + a.2) (b.1 + b.2) x.val) ∈ _
        rw [d_sq]
        exact Submodule.zero_mem _
    · rw [map_zero, add_zero]
      rfl
  · rw [(pageComplex F r hr).shape a b h]
    rfl

private def advanceCycles (hF : IsFiltration F) (r : ℤ) (hr : 1 ≤ r) (a : ℕ × ℕ) :
    Z F (r + 1) a.1 (a.1 + a.2) →ₗ[R] (pageComplex F r hr).cycles a :=
  liftLinearCycles (pageComplex F r hr) a
    ((relations F r a.1 (a.1 + a.2)).mkQ.comp (advanceInclusion hF r a.1 (a.1 + a.2)))
    (advance_is_cycle hF r hr a _)

private theorem advanceCycles_i (hF : IsFiltration F) (r : ℤ) (hr : 1 ≤ r) (a : ℕ × ℕ)
    (x : Z F (r + 1) a.1 (a.1 + a.2)) :
    (pageComplex F r hr).iCycles a (advanceCycles hF r hr a x) =
      Submodule.Quotient.mk (advanceInclusion hF r a.1 _ x) :=
  liftLinearCycles_i _ _ _ _ _

-- If the image of x is a page boundary, subtract its lower-filtration
-- primitive to move x into the next cycle submodule.
private theorem improve_cycle (hF : IsFiltration F) {r p s : ℤ} {n m : ℕ}
    (hp : p - r = s) (hn : m + 1 = n)
    (x : Z F r p n) (a : C.X m) (b : C.X (m + 1))
    (ha : a ∈ Z F (r - 1) (s - 1) m)
    (hb : b ∈ Z F (r - 1) (s + r - 1) (m + 1))
    (he : a + C.d (m + 1) m b = C.d n m x.val) :
    ∃ y : Z F (r + 1) p n, Submodule.Quotient.mk (advanceInclusion hF r p n y) =
      (Submodule.Quotient.mk x : PageQuotient F r p n) := by
  subst s
  subst n
  have hb' : b ∈ Z F (r - 1) (p - 1) (m + 1) := by
    convert hb using 2
    omega
  have hy : x.val - b ∈ Z F (r + 1) p (m + 1) := by
    apply mem_Z.mpr
    refine ⟨(F p _).sub_mem x.property.1 (hF.mono _ (by omega : p - 1 ≤ p) hb'.1), ?_⟩
    have hcol : p - (r + 1) = p - r - 1 := by omega
    rw [boundary_succ, map_sub, ← he, add_sub_cancel_right, hcol]
    exact ha.1
  refine ⟨⟨_, hy⟩, (Submodule.Quotient.eq _).mpr ?_⟩
  have h : ((advanceInclusion hF r p (m + 1) ⟨_, hy⟩ - x : Z F r p (m + 1))).val
      = -b := by
    change x.val - b - x.val = -b
    rw [sub_right_comm, sub_self, zero_sub]
  exact rel_iff.mpr ⟨-b, (Z F _ _ _).neg_mem hb', 0, Submodule.zero_mem _, by simp [h]⟩

private theorem outgoing_exists (r : ℤ) (hr : 1 ≤ r) (a : ℕ × ℕ) (h : r ≤ a.1) :
    ∃ b, (pageShape r).Rel a b := by
  refine ⟨(((a.1 : ℤ) - r).toNat, ((a.2 : ℤ) + (r - 1)).toNat), ?_⟩
  change (a.1 : ℤ) + -r = _ ∧ (a.2 : ℤ) + (r - 1) = _
  constructor <;> omega

private theorem advanceCycles_surjective (hF : IsFiltration F) (r : ℤ) (hr : 1 ≤ r) (a : ℕ × ℕ) :
    Function.Surjective (advanceCycles hF r hr a) := by
  intro z
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective
    (relations F r a.1 (a.1 + a.2)) ((pageComplex F r hr).iCycles a z)
  by_cases h : (pageShape r).Rel a ((pageShape r).next a)
  · let b := (pageShape r).next a
    have hb : (pageShape r).Rel a b := h
    have hz := cycle_d (pageComplex F r hr) a b z
    rw [← hx, pageComplex_apply F r hr a b hb] at hz
    obtain ⟨l, hl, w, hw, he⟩ := rel_iff.mp ((Submodule.Quotient.mk_eq_zero _).mp hz)
    have hp := hb.1
    have hq := hb.2
    have hn : b.1 + b.2 + 1 = a.1 + a.2 := by omega
    obtain ⟨y, hy⟩ := improve_cycle hF (by omega : (a.1 : ℤ) - r = b.1) hn x l w hl hw he
    exact ⟨y, cycles_injective _ a ((advanceCycles_i hF r hr a y).trans (hy.trans hx))⟩
  · have hp : (a.1 : ℤ) < r := by
      by_contra! hp
      obtain ⟨b, hb⟩ := outgoing_exists r hr a hp
      exact h (by simpa only [(pageShape r).next_eq' hb] using hb)
    have hzero : boundary C (a.1 + a.2) x.val = 0 := by
      have hx' := x.property.2
      change boundary C (a.1 + a.2) x.val ∈ F ((a.1 : ℤ) - r) _ at hx'
      rwa [hF.below _ _ (by omega : (a.1 : ℤ) - r < 0), Submodule.mem_bot] at hx'
    have hy : x.val ∈ Z F (r + 1) a.1 (a.1 + a.2) :=
      mem_Z.mpr ⟨x.property.1, by rw [hzero]; exact Submodule.zero_mem _⟩
    let y : Z F (r + 1) a.1 (a.1 + a.2) := ⟨x.val, hy⟩
    exact ⟨y, cycles_injective _ a ((advanceCycles_i hF r hr a y).trans hx)⟩

private theorem incoming_mem (F : Filtration C) (r p : ℤ) (n : ℕ)
    (y : Z F r (p + r) (n + 1)) : C.d (n + 1) n y.val ∈ Z F r p n := by
  exact diff_mem_Z (by omega) (by omega) y.property

private def incoming_class (F : Filtration C) (r p : ℤ) (n : ℕ)
    (y : Z F r (p + r) (n + 1)) : PageQuotient F r p n :=
  Submodule.Quotient.mk ⟨_, incoming_mem F r p n y⟩

private theorem incoming_classes_congr (F : Filtration C) (r p : ℤ) (n : ℕ)
    (s : ℤ) (m : ℕ) (hp : s - r = p) (hn : m = n + 1) (w : PageQuotient F r p n) :
    (∃ y : Z F r s m,
      Submodule.Quotient.mk (diffOnZ hp (by omega : m - 1 = n) y) = w) ↔
    ∃ y : Z F r (p + r) (n + 1), incoming_class F r p n y = w := by
  have hs : s = p + r := by omega
  subst s
  subst m
  rfl

private theorem incoming_exists (r : ℤ) (hr : 1 ≤ r) (a : ℕ × ℕ)
    (h : r ≤ (a.2 : ℤ) + 1) : ∃ b, (pageShape r).Rel b a := by
  refine ⟨(((a.1 : ℤ) + r).toNat, ((a.2 : ℤ) - (r - 1)).toNat), ?_⟩
  change ((_ : ℕ) : ℤ) + -r = a.1 ∧ ((_ : ℕ) : ℤ) + (r - 1) = a.2
  constructor <;> omega

private theorem incoming_iff (hF : IsFiltration F) (r : ℤ) (hr : 1 ≤ r) (a : ℕ × ℕ)
    (w : PageQuotient F r a.1 (a.1 + a.2)) :
    (∃ y : (pageComplex F r hr).X ((pageShape r).prev a),
      (pageComplex F r hr).d ((pageShape r).prev a) a y = w) ↔
    ∃ y : Z F r ((a.1 : ℤ) + r) (a.1 + a.2 + 1), incoming_class F r a.1 _ y = w := by
  let b := (pageShape r).prev a
  by_cases h : (pageShape r).Rel b a
  · have hp := h.1
    have hq := h.2
    have hh : (b.1 : ℤ) - r = a.1 := by omega
    have hn : b.1 + b.2 = a.1 + a.2 + 1 := by omega
    rw [← incoming_classes_congr F r a.1 (a.1 + a.2) b.1 (b.1 + b.2) hh hn]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective
        (relations F r b.1 (b.1 + b.2)) y
      exact ⟨z, (pageComplex_apply F r hr b a h z).symm.trans hy⟩
    · rintro ⟨z, hz⟩
      exact ⟨Submodule.Quotient.mk z, (pageComplex_apply F r hr b a h z).trans hz⟩
  · -- When the source lies above the allowed columns in degree n+1,
    -- its boundaries already occur among the relations of page r.
    have hq : (a.2 : ℤ) + 1 < r := by
      by_contra! hh
      obtain ⟨b', hb'⟩ := incoming_exists r hr a hh
      apply h
      change (pageShape r).Rel ((pageShape r).prev a) a
      rwa [(pageShape r).prev_eq' hb']
    have ht := hF.above ((a.1 : ℤ) + r - 1) (a.1 + a.2 + 1) (by omega)
    have hy0 (y : Z F r ((a.1 : ℤ) + r) (a.1 + a.2 + 1)) :
        incoming_class F r a.1 (a.1 + a.2) y = 0 := by
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      apply rel_iff.mpr
      refine ⟨0, Submodule.zero_mem _, y.val, ?_, by simp⟩
      apply mem_Z.mpr
      refine ⟨by rw [ht]; exact Submodule.mem_top, ?_⟩
      have he : (a.1 : ℤ) + r - 1 - (r - 1) = a.1 := by omega
      have he' : (a.1 : ℤ) + r - r = a.1 := by omega
      rw [he]
      simpa only [he'] using (mem_Z.mp y.property).2
    change (∃ y : (pageComplex F r hr).X b, (pageComplex F r hr).d b a y = w) ↔ _
    rw [(pageComplex F r hr).shape b a h]
    constructor
    · rintro ⟨_, hh⟩
      exact ⟨0, (hy0 0).trans hh⟩
    · rintro ⟨y, hy⟩
      exact ⟨0, (hy0 y).symm.trans hy⟩

private theorem advanceRelations (hF : IsFiltration F) (r p : ℤ) (n : ℕ)
    (x : Z F (r + 1) p n) :
    (∃ y : Z F r (p + r) (n + 1),
      incoming_class F r p n y = Submodule.Quotient.mk (advanceInclusion hF r p n x)) ↔
    x ∈ relations F (r + 1) p n := by
  have hr₀ : r + 1 - 1 = r := by omega
  have hp₀ : p + (r + 1) - 1 = p + r := by omega
  rw [rel_iff, hr₀, hp₀]
  constructor
  · rintro ⟨y, hy⟩
    have hk := (Submodule.Quotient.eq _).mp hy.symm
    obtain ⟨a, ha, b, hb, he⟩ := rel_iff.mp hk
    change a + C.d (n + 1) n b = x.val - C.d (n + 1) n y.val at he
    have hb' : b ∈ Z F r (p + r) (n + 1) := by
      refine mem_Z.mpr ⟨hF.mono _ (by omega : p + r - 1 ≤ p + r) hb.1, ?_⟩
      have hp₁ : p + r - 1 - (r - 1) = p + r - r := by omega
      rw [← hp₁]
      exact hb.2
    have hx : a + C.d (n + 1) n (b + y.val) = x.val := by
      rw [map_add, ← add_assoc, he, sub_add_cancel]
    refine ⟨a, mem_Z.mpr ⟨ha.1, ?_⟩, b + y.val, (Z F _ _ _).add_mem hb' y.property, hx⟩
    have hd := congrArg (boundary C n) hx
    change _ = boundary C n x.val at hd
    rw [map_add] at hd
    change boundary C n a + C.d n (n - 1) (C.d (n + 1) n (b + y.val)) = _ at hd
    rw [d_sq, add_zero] at hd
    have hp₂ : p - 1 - r = p - (r + 1) := by omega
    rw [hd, hp₂]
    exact x.property.2
  · rintro ⟨a, ha, b, hb, he⟩
    refine ⟨⟨b, hb⟩, (Submodule.Quotient.eq _).mpr ?_⟩
    apply rel_iff.mpr
    have ha' : a ∈ Z F (r - 1) (p - 1) n := by
      exact mem_Z.mpr ⟨ha.1, hF.mono _ (by omega : p - 1 - r ≤ p - 1 - (r - 1)) ha.2⟩
    refine ⟨-a, (Z F _ _ _).neg_mem ha', 0, Submodule.zero_mem _, ?_⟩
    change -a + C.d (n + 1) n 0 = C.d (n + 1) n b - x.val
    rw [← he, map_zero, add_zero, sub_add_eq_sub_sub, sub_right_comm, sub_self, zero_sub]

private def advanceToHomology (hF : IsFiltration F) (r : ℤ) (hr : 1 ≤ r) (a : ℕ × ℕ) :
    Z F (r + 1) a.1 (a.1 + a.2) →ₗ[R] (pageComplex F r hr).homology a :=
  ((pageComplex F r hr).homologyπ a).hom.comp (advanceCycles hF r hr a)

private theorem advanceToHomology_ker (hF : IsFiltration F) (r : ℤ) (hr : 1 ≤ r) (a : ℕ × ℕ) :
    (advanceToHomology hF r hr a).ker = relations F (r + 1) a.1 (a.1 + a.2) := by
  ext x
  change (pageComplex F r hr).homologyπ a (advanceCycles hF r hr a x) = 0 ↔ _
  rw [homology_zero_iff, advanceCycles_i, incoming_iff hF, advanceRelations hF]

private def transitionIso (hF : IsFiltration F) (r : ℤ) (hr : 1 ≤ r) (a : ℕ × ℕ) :
    (pageComplex F r hr).homology a ≅ (pageComplex F (r + 1) (by omega)).X a :=
  (quotientIso _ (advanceToHomology hF r hr a)
    ((homology_surjective _ a).comp (advanceCycles_surjective hF r hr a))
    (advanceToHomology_ker hF r hr a).symm).symm.toModuleIso

private theorem transitionIso_apply (hF : IsFiltration F) (r : ℤ) (hr : 1 ≤ r) (a : ℕ × ℕ)
    (x : Z F (r + 1) a.1 (a.1 + a.2)) :
    (transitionIso hF r hr a).hom ((pageComplex F r hr).homologyπ a
      (advanceCycles hF r hr a x)) = Submodule.Quotient.mk x := by
  exact (quotientIso _ (advanceToHomology hF r hr a)
    ((homology_surjective _ a).comp (advanceCycles_surjective hF r hr a))
    (advanceToHomology_ker hF r hr a).symm).symm_apply_apply (Submodule.Quotient.mk x)

end Transitions

section Functoriality

variable {F : Filtration C} {G : Filtration D}

private def mapZ (f : C ⟶ D) (hf : Preserves F G f) (r p : ℤ) (n : ℕ) :
    Z F r p n →ₗ[R] Z G r p n :=
  ((f.f n).hom.comp (Z F r p n).subtype).codRestrict _ fun x => by
    apply mem_Z.mpr
    refine ⟨hf _ _ x.property.1, ?_⟩
    change D.d n (n - 1) (f.f n x.val) ∈ G (p - r) (n - 1)
    rw [chain_comm]
    exact hf _ _ x.property.2

private lemma mapZ_rel (f : C ⟶ D) (hf : Preserves F G f) (r p : ℤ) (n : ℕ) :
    relations F r p n ≤ (relations G r p n).comap (mapZ f hf r p n) := by
  intro x hx
  obtain ⟨a, ha, b, hb, he⟩ := rel_iff.mp hx
  apply rel_iff.mpr
  refine ⟨f.f n a, (mapZ f hf _ _ _ ⟨a, ha⟩).property,
    f.f (n + 1) b, (mapZ f hf _ _ _ ⟨b, hb⟩).property, ?_⟩
  change f.f n a + D.d (n + 1) n (f.f (n + 1) b) = f.f n x.val
  rw [chain_comm, ← map_add, he]

private def mapPageLinear (f : C ⟶ D) (hf : Preserves F G f) (r p : ℤ) (n : ℕ) :
    PageQuotient F r p n →ₗ[R] PageQuotient G r p n :=
  (relations F r p n).mapQ _ (mapZ f hf r p n) (mapZ_rel f hf r p n)

private theorem mapPageLinear_mk (f : C ⟶ D) (hf : Preserves F G f) (r p : ℤ) (n : ℕ)
    (x : Z F r p n) :
    mapPageLinear f hf r p n (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (mapZ f hf r p n x) := rfl

private def mapPage (f : C ⟶ D) (hf : Preserves F G f) (r : ℤ) (hr : 1 ≤ r) :
    pageComplex F r hr ⟶ pageComplex G r hr where
  f a := ModuleCat.ofHom (mapPageLinear f hf r a.1 (a.1 + a.2))
  comm' a b hab := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective
      (relations F r a.1 (a.1 + a.2)) x
    change (pageComplex G r hr).d a b (mapPageLinear f hf r _ _ (Submodule.Quotient.mk z)) =
      mapPageLinear f hf r _ _ ((pageComplex F r hr).d a b (Submodule.Quotient.mk z))
    rw [mapPageLinear_mk, pageComplex_apply G r hr a b hab, pageComplex_apply F r hr a b hab,
      mapPageLinear_mk]
    congr 1
    apply Subtype.ext
    exact chain_comm _ _ _ _

private theorem cyclesMap_apply {ι : Type*} {c : ComplexShape ι}
    {K L : HomologicalComplex (ModuleCat.{v} R) c} (f : K ⟶ L) (a : ι) (z : K.cycles a) :
    L.iCycles a (HomologicalComplex.cyclesMap f a z) = f.f a (K.iCycles a z) :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (HomologicalComplex.cyclesMap_i f a)) z

private theorem homologyMap_apply {ι : Type*} {c : ComplexShape ι}
    {K L : HomologicalComplex (ModuleCat.{v} R) c} (f : K ⟶ L) (a : ι) (z : K.cycles a) :
    HomologicalComplex.homologyMap f a (K.homologyπ a z) =
      L.homologyπ a (HomologicalComplex.cyclesMap f a z) :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (HomologicalComplex.homologyπ_naturality f a)) z

private theorem map_advanceCycles (hF : IsFiltration F) (hG : IsFiltration G)
    (f : C ⟶ D) (hf : Preserves F G f) (r : ℤ) (hr : 1 ≤ r) (a : ℕ × ℕ)
    (x : Z F (r + 1) a.1 (a.1 + a.2)) :
    HomologicalComplex.cyclesMap (mapPage f hf r hr) a (advanceCycles hF r hr a x) =
      advanceCycles hG r hr a (mapZ f hf (r + 1) _ _ x) := by
  apply cycles_injective (pageComplex G r hr) a
  rw [cyclesMap_apply, advanceCycles_i, advanceCycles_i]
  rfl

private theorem homotopy_lower_mem {f g : C ⟶ D} (H : Homotopy f g)
    (hH : PreservesHomotopy F G H) (p : ℤ) (n : ℕ) (x : C.X n)
    (hx : boundary C n x ∈ F p (n - 1)) :
    H.hom (n - 1) n (boundary C n x) ∈ G p n := by
  cases n with
  | zero =>
    rw [boundary_zero, map_zero]
    exact Submodule.zero_mem _
  | succ n => exact hH p n hx

private theorem pageMap_homotopy (hG : IsFiltration G) (f g : C ⟶ D) (hf : Preserves F G f) (hg : Preserves F G g)
    (H : Homotopy f g) (hH : PreservesHomotopy F G H) (r : ℤ) (hr : 1 ≤ r) (a : ℕ × ℕ)
    (x : Z F r a.1 (a.1 + a.2)) :
    mapPageLinear f hf r a.1 (a.1 + a.2) (Submodule.Quotient.mk x) =
      mapPageLinear g hg r a.1 (a.1 + a.2) (Submodule.Quotient.mk x) := by
  let n := a.1 + a.2
  let p : ℤ := a.1
  let l := H.hom (n - 1) n (boundary C n x.val)
  let b := H.hom n (n + 1) x.val
  have h : f.f n x.val = l + D.d (n + 1) n b + g.f n x.val := by
    have hn := H.comm n
    rw [show dNext n H.hom = C.d n (n - 1) ≫ H.hom (n - 1) n by
      simp only [dNext, AddMonoidHom.mk'_apply]
      have he := chain_next n
      generalize (ComplexShape.down ℕ).next n = k at he ⊢
      subst k
      rfl,
      prevD_eq H.hom (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl)] at hn
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hn) x.val
  have hl : l ∈ G (p - r) n := homotopy_lower_mem H hH _ n x.val x.property.2
  have hd : boundary D n l ∈ G (p - r) (n - 1) := by
    have hh := congrArg (boundary D n) h
    change D.d n (n - 1) (f.f n x.val) =
      boundary D n (l + D.d (n + 1) n b + g.f n x.val) at hh
    rw [map_add, map_add] at hh
    change D.d n (n - 1) (f.f n x.val) = boundary D n l +
      D.d n (n - 1) (D.d (n + 1) n b) + D.d n (n - 1) (g.f n x.val) at hh
    rw [d_sq, add_zero, chain_comm, chain_comm, ← sub_eq_iff_eq_add] at hh
    rw [← hh]
    exact (G (p - r) (n - 1)).sub_mem (hf _ _ x.property.2) (hg _ _ x.property.2)
  have hb : b ∈ G p (n + 1) := hH p n x.property.1
  rw [mapPageLinear_mk, mapPageLinear_mk]
  apply (Submodule.Quotient.eq _).mpr
  apply rel_iff.mpr
  refine ⟨l, mem_Z.mpr ⟨?_, ?_⟩, b, mem_Z.mpr ⟨?_, ?_⟩, ?_⟩
  · exact hG.mono n (by omega : p - r ≤ p - 1) hl
  · have hp : p - 1 - (r - 1) = p - r := by omega
    rw [hp]
    exact hd
  · exact hG.mono (n + 1) (by omega : p ≤ p + r - 1) hb
  · have hp : p + r - 1 - (r - 1) = p := by omega
    rw [hp]
    exact hG.differential p (n + 1) hb
  · change l + D.d (n + 1) n b = f.f n x.val - g.f n x.val
    rw [h, add_sub_cancel_right]

end Functoriality

private def sequenceOf (A : FilteredComplex.{u,v} R) : Sequence.{u,v} R where
  page r hr := pageComplex A.F r hr
  iso r r' a eq hr := by
    subst r'
    exact transitionIso A.valid r hr a

def realization (A : FilteredComplex.{u,v} R) : Realization A where
  sequence := sequenceOf A
  model _ _ _ := LinearEquiv.refl _ _
  differential r hr a b hab x := by
    have hp := hab.1
    have hq := hab.2
    have hn : a.1 + a.2 - 1 = b.1 + b.2 := by omega
    refine ⟨⟨_, diff_mem_Z (by omega : (a.1 : ℤ) - r = b.1) hn x.property⟩, hn, ?_, ?_⟩
    · exact (cast_d A.C _ _ _ hn x.val).symm
    · exact pageComplex_apply A.F r hr a b hab x
  transition r hr a x := ⟨advanceInclusion A.valid r a.1 _ x, advanceCycles A.valid r hr a x,
    rfl, advanceCycles_i A.valid r hr a x, transitionIso_apply A.valid r hr a x⟩
  stable r _ a hp hq := stableIso A r a hp hq
  stableOnCycles r _ a hp hq x := ⟨stableCycles A r a.1 _ hp x,
    stableToFilteredHomology A r a.1 _ hp x, stableCycles_i A r a.1 _ hp x, rfl,
    stableIso_mk A r a hp hq x⟩
  bounded := homologyFiltration_bounded A

private def sequenceMap {A B : FilteredComplex.{u,v} R} (f : A.C ⟶ B.C)
    (hf : Preserves A.F B.F f) : sequenceOf A ⟶ sequenceOf B where
  hom r hr := mapPage f hf r hr
  comm r r' a he hr := by
    subst r'
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨z, rfl⟩ := homology_surjective (pageComplex A.F r hr) a x
    obtain ⟨w, rfl⟩ := advanceCycles_surjective A.valid r hr a z
    change (transitionIso B.valid r hr a).hom
      (HomologicalComplex.homologyMap (mapPage f hf r hr) a
        ((pageComplex A.F r hr).homologyπ a (advanceCycles A.valid r hr a w))) =
      mapPageLinear f hf (r + 1) a.1 (a.1 + a.2)
        ((transitionIso A.valid r hr a).hom
          ((pageComplex A.F r hr).homologyπ a (advanceCycles A.valid r hr a w)))
    rw [homologyMap_apply, map_advanceCycles A.valid B.valid, transitionIso_apply,
      transitionIso_apply, mapPageLinear_mk]

private theorem stableMap_natural {A B : FilteredComplex.{u,v} R} (f : A.C ⟶ B.C)
    (hf : Preserves A.F B.F f) (r : ℤ) (a : ℕ × ℕ)
    (hp : (a.1 : ℤ) < r) (hq : (a.2 : ℤ) + 1 < r)
    (x : homologyFiltration A.F a.1 (a.1 + a.2)) :
    ∃ y : homologyFiltration B.F a.1 (a.1 + a.2),
      y.val = HomologicalComplex.homologyMap f (a.1 + a.2) x.val ∧
      stableIso B r a hp hq
        (mapPageLinear f hf r a.1 (a.1 + a.2)
          ((stableIso A r a hp hq).symm (Submodule.Quotient.mk x))) = Submodule.Quotient.mk y := by
  obtain ⟨z, rfl⟩ := stableToFilteredHomology_surj A r a.1 (a.1 + a.2) hp x
  let w := mapZ f hf r a.1 (a.1 + a.2) z
  refine ⟨stableToFilteredHomology B r a.1 _ hp w, ?_, ?_⟩
  · change B.C.homologyπ _ (stableCycles B r a.1 _ hp w) =
      HomologicalComplex.homologyMap f _ (A.C.homologyπ _ (stableCycles A r a.1 _ hp z))
    rw [homologyMap_apply]
    congr 1
    apply cycles_injective B.C (a.1 + a.2)
    rw [cyclesMap_apply, stableCycles_i, stableCycles_i]
    rfl
  · rw [← stableIso_mk A r a hp hq z, LinearEquiv.symm_apply_apply, mapPageLinear_mk,
      stableIso_mk]

/-- The functorial filtered homology spectral sequence of the specified filtration. -/
def construction (R : Type u) [CommRing R] : Construction.{u,v} R where
  realize := realization
  map := sequenceMap
  mapOnCycles f hf r _ a x := ⟨mapZ f hf r a.1 _ x, rfl, rfl⟩
  mapId A h := by
    apply SpectralSequence.hom_ext
    intro r hr
    apply HomologicalComplex.Hom.ext
    funext a
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective (relations A.F r a.1 _) x
    rfl
  mapComp {A} {B} {D} f g hf hg h := by
    apply SpectralSequence.hom_ext
    intro r hr
    apply HomologicalComplex.Hom.ext
    funext a
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective (relations A.F r a.1 _) x
    rfl
  mapHomotopy {A} {B} {f} {g} hf hg H hH := by
    apply SpectralSequence.hom_ext
    intro r hr
    apply HomologicalComplex.Hom.ext
    funext a
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective (relations A.F r a.1 _) x
    exact pageMap_homotopy B.valid f g hf hg H hH r hr a z
  stableNatural f hf r _ a hp hq x := stableMap_natural f hf r a hp hq x

theorem filteredSpectralSequence : GenericStatement.{u,v} :=
  fun R _ => ⟨construction R⟩

section Columns

open CategoryTheory.Preadditive
open HomologicalComplex₂ (ιTotal ιTotalOrZero ιTotalOrZero_eq ιTotalOrZero_eq_zero
  ιTotalOrZero_map d₁ d₂ D₁ D₂ ι_D₁ ι_D₂ totalDesc ι_totalDesc)

local notation "down" => ComplexShape.down ℕ

variable (B : Bicomplex.{u,v} R)

private theorem columnBoundary (p q m : ℕ) :
    columnInjection B p q ≫ (total B).d (p + q) m =
      (B.d p (p - 1)).f q ≫ ιTotalOrZero B down (p - 1) q m +
      ((-1 : ℤˣ) ^ p) • ((B.X p).d q (q - 1) ≫ ιTotalOrZero B down p (q - 1) m) := by
  change ιTotal B down p q (p + q) rfl ≫ (D₁ B down (p + q) m + D₂ B down (p + q) m) = _
  rw [comp_add, ι_D₁, ι_D₂]
  unfold d₁ d₂
  have hp := chain_next p
  have hq := chain_next q
  generalize (ComplexShape.down ℕ).next p = p' at hp ⊢
  generalize (ComplexShape.down ℕ).next q = q' at hq ⊢
  subst p' q'
  change (1 : ℤˣ) • _ + ((-1 : ℤˣ) ^ p) • _ = _
  rw [one_smul]
  rfl

private theorem column_mem (p : ℤ) (i j n : ℕ) (hi : (i : ℤ) ≤ p) (x : (B.X i).X j) :
    ιTotalOrZero B down i j n x ∈ columnFiltration B p n := by
  have h : LinearMap.range (ιTotalOrZero B down i j n).hom ≤ columnFiltration B p n := by
    unfold columnFiltration
    exact le_iSup_of_le i (le_iSup_of_le hi (le_iSup_of_le j le_rfl))
  exact h ⟨x, rfl⟩

private theorem injection_mem (p : ℤ) (i j : ℕ) (hi : (i : ℤ) ≤ p) (x : (B.X i).X j) :
    columnInjection B i j x ∈ columnFiltration B p (i + j) := by
  have h := column_mem B p i j (i + j) hi x
  rw [ιTotalOrZero_eq B down i j (i+j) rfl] at h
  exact h

private theorem column_le (p : ℤ) (n : ℕ) (U : Submodule R ((total B).X n))
    (h : ∀ (i j : ℕ), (i : ℤ) ≤ p → ∀ x, ιTotalOrZero B down i j n x ∈ U) :
    columnFiltration B p n ≤ U := by
  unfold columnFiltration
  refine iSup_le fun i => iSup_le fun hi => iSup_le fun j => ?_
  rintro _ ⟨x, rfl⟩
  exact h i j hi x

private theorem totalSubmodule_eq_top (n : ℕ) (U : Submodule R ((total B).X n))
    (h : ∀ i j (e : i + j = n) x, ιTotal B down i j n e x ∈ U) : U = ⊤ := by
  have hz : ModuleCat.ofHom U.mkQ = 0 := by
    apply HomologicalComplex₂.total.hom_ext
    intro i j e
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (Submodule.Quotient.mk_eq_zero U).mpr (h i j e x)
  rw [← Submodule.ker_mkQ U]
  exact LinearMap.ker_eq_top.mpr (congrArg ModuleCat.Hom.hom hz)

private theorem columnMono (n : ℕ) :
    Monotone (fun p => columnFiltration B p n) := by
  intro p s hs
  exact column_le B p n _ fun i j hi x => column_mem B s i j n (hi.trans hs) x

private theorem columnBelow (p : ℤ) (n : ℕ) (hp : p < 0) :
    columnFiltration B p n = ⊥ :=
  le_bot_iff.mp (column_le B p n ⊥ fun i j hi x => by omega)

private theorem columnAbove (p : ℤ) (n : ℕ) (hp : (n : ℤ) ≤ p) :
    columnFiltration B p n = ⊤ := by
  apply totalSubmodule_eq_top B n
  intro i j e x
  have h := column_mem B p i j n (by omega : (i : ℤ) ≤ p) x
  rw [ιTotalOrZero_eq B down i j n e] at h
  exact h

private theorem columnDifferential (p : ℤ) (n : ℕ) :
    columnFiltration B p n ≤ (columnFiltration B p (n - 1)).comap (boundary (total B) n) := by
  apply column_le
  intro i j hi x
  by_cases e : i + j = n
  · subst n
    rw [ιTotalOrZero_eq B down i j (i + j) rfl]
    change (total B).d (i + j) (i + j - 1) (columnInjection B i j x) ∈ columnFiltration B p (i + j - 1)
    have hd := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (columnBoundary B i j (i + j - 1))) x
    change (total B).d (i + j) (i + j - 1) (columnInjection B i j x) =
      ιTotalOrZero B down (i - 1) j _ ((B.d i (i - 1)).f j x) +
      ((-1 : ℤˣ) ^ i) • ιTotalOrZero B down i (j - 1) _ ((B.X i).d j (j - 1) x) at hd
    rw [hd]
    exact Submodule.add_mem _ (column_mem B p (i - 1) j _ (by omega) _)
      ((columnFiltration B p _).toAddSubgroup.zsmul_mem (column_mem B p i (j - 1) _ hi _) _)
  · rw [ιTotalOrZero_eq_zero B down i j n e]
    exact Submodule.zero_mem _

theorem columnFiltration_valid : IsFiltration (columnFiltration B) :=
  ⟨columnMono B, columnDifferential B, columnBelow B, columnAbove B⟩

private abbrev filteredTotal : FilteredComplex.{u,v} R :=
  ⟨total B, columnFiltration B, columnFiltration_valid B⟩

private theorem columnPreserves {B D : Bicomplex.{u,v} R} (f : B ⟶ D) :
    Preserves (columnFiltration B) (columnFiltration D)
      (HomologicalComplex₂.total.map f down) := by
  intro p n
  apply column_le
  intro i j hi x
  change (HomologicalComplex₂.total.map f down).f n (ιTotalOrZero B down i j n x) ∈ columnFiltration D p n
  have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (ιTotalOrZero_map B D f down i j n)) x
  exact h.symm ▸ column_mem D p i j n hi ((f.f i).f j x)

private def columnProjection (p q : ℕ) : (total B).X (p + q) ⟶ (B.X p).X q :=
  totalDesc B fun i j h => if hi : i = p then
    have hj : j = q := by change i + j = p + q at h; omega
    eqToHom (by rw [hi, hj]) else 0

private theorem injection_projection (p q : ℕ) :
    columnInjection B p q ≫ columnProjection B p q = 𝟙 _ := by
  rw [columnInjection, columnProjection, ι_totalDesc, dite_eq_left rfl, eqToHom_refl]

private theorem other_projection (p q i j : ℕ) (hi : i ≠ p) :
    ιTotalOrZero B down i j (p + q) ≫ columnProjection B p q = 0 := by
  by_cases h : i + j = p + q
  · rw [ιTotalOrZero_eq B down i j (p + q) h, columnProjection, ι_totalDesc, dite_eq_right hi]
  · rw [ιTotalOrZero_eq_zero B down i j (p + q) h, zero_comp]

private theorem lower_projection (p q : ℕ) (x : (total B).X (p + q))
    (hx : x ∈ columnFiltration B ((p : ℤ) - 1) (p + q)) :
    columnProjection B p q x = 0 := by
  refine (column_le B ((p : ℤ) - 1) (p + q) (columnProjection B p q).hom.ker ?_) hx
  intro i j hi y
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (other_projection B p q i j (by omega))) y

private theorem injection_projection_apply (p q : ℕ) (x : (B.X p).X q) :
    columnProjection B p q (columnInjection B p q x) = x :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (injection_projection B p q)) x

-- Splitting off the pth summand of a chain in filtration p
-- leaves a chain in filtration p-1.
private theorem column_decompose (p q : ℕ) (x : (total B).X (p + q))
    (hx : x ∈ columnFiltration B p (p + q)) :
    x - columnInjection B p q (columnProjection B p q x) ∈
      columnFiltration B ((p : ℤ) - 1) (p + q) := by
  let f := ((𝟙 ((total B).X (p + q))) -
    columnProjection B p q ≫ columnInjection B p q).hom
  refine column_le B p (p + q) ((columnFiltration B ((p : ℤ) - 1) (p + q)).comap f)
    (fun i j hi y => ?_) hx
  change ιTotalOrZero B down i j (p + q) y - columnInjection B p q
    (columnProjection B p q (ιTotalOrZero B down i j (p + q) y)) ∈ columnFiltration B ((p : ℤ) - 1) (p + q)
  by_cases he : i = p
  · subst i
    by_cases hj : j = q
    · subst j
      rw [ιTotalOrZero_eq B down p q (p + q) rfl]
      change columnInjection B p q y - columnInjection B p q
        (columnProjection B p q (columnInjection B p q y)) ∈ columnFiltration B ((p : ℤ) - 1) (p + q)
      rw [injection_projection_apply, sub_self]
      exact Submodule.zero_mem _
    · have hn : p + j ≠ p + q := by omega
      rw [ιTotalOrZero_eq_zero B down p j (p + q) hn]
      change (0 : (total B).X (p + q)) - columnInjection B p q (columnProjection B p q 0) ∈
        columnFiltration B ((p : ℤ) - 1) (p + q)
      simpa only [map_zero, sub_zero] using
        (Submodule.zero_mem (columnFiltration B ((p : ℤ) - 1) (p + q)))
  · have hz := DFunLike.congr_fun
      (congrArg ModuleCat.Hom.hom (other_projection B p q i j he)) y
    change columnProjection B p q (ιTotalOrZero B down i j (p + q) y) = 0 at hz
    rw [hz, map_zero, sub_zero]
    exact column_mem B ((p : ℤ) - 1) i j (p + q) (by omega) y

private theorem columnBoundary_apply (p q m : ℕ) (x : (B.X p).X q) :
    (total B).d (p + q) m (columnInjection B p q x) =
      ιTotalOrZero B down (p - 1) q m ((B.d p (p - 1)).f q x) +
      ((-1 : ℤˣ) ^ p) • ιTotalOrZero B down p (q - 1) m ((B.X p).d q (q - 1) x) :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (columnBoundary B p q m)) x

private theorem horizontal_mem (p q m : ℕ) (x : (B.X p).X q) :
    ιTotalOrZero B down (p - 1) q m ((B.d p (p - 1)).f q x) ∈
      columnFiltration B ((p : ℤ) - 1) m := by
  cases p with
  | zero =>
    rw [B.shape 0 0 (by decide)]
    simp
  | succ p => exact column_mem B _ p q m (by omega) _

set_option maxHeartbeats 1000000 in
private theorem signedProjection (p q : ℕ) (x : (total B).X (p + (q + 1)))
    (hx : x ∈ columnFiltration B p (p + (q + 1))) :
    columnProjection B p q ((total B).d (p + (q + 1)) (p + q) x) =
      ((-1 : ℤˣ) ^ p) • (B.X p).d (q + 1) q (columnProjection B p (q + 1) x) := by
  let y := columnProjection B p (q + 1) x
  let z := x - columnInjection B p (q + 1) y
  have hz : z ∈ columnFiltration B ((p : ℤ) - 1) (p + (q + 1)) := column_decompose B p (q + 1) x hx
  have he : z + columnInjection B p (q + 1) y = x := sub_add_cancel _ _
  have hdz := lower_projection B p q _ (columnDifferential B ((p : ℤ) - 1) (p + (q + 1)) hz)
  change columnProjection B p q ((total B).d (p + (q + 1)) (p + q) z) = 0 at hdz
  have he' := congrArg (fun x => columnProjection B p q
    ((total B).d (p + (q + 1)) (p + q) x)) he
  rw [← he', map_add, map_add, hdz, zero_add, columnBoundary_apply, map_add]
  rw [lower_projection B p q _ (horizontal_mem B p (q + 1) _ y), zero_add]
  rw [ιTotalOrZero_eq B down p (q + 1 - 1) (p + q) rfl, Units.smul_def, map_zsmul]
  change _ • columnProjection B p q (columnInjection B p q _) = _
  rw [injection_projection_apply]
  rfl

private theorem Z_zero {C : Complex.{u,v} R} {F : Filtration C} (hF : IsFiltration F)
    (p : ℤ) (n : ℕ) : Z F 0 p n = F p n := by
  apply inf_eq_left.mpr
  simpa only [sub_zero] using hF.differential p n

private theorem projectedCycle (p q : ℕ) (x : Z (columnFiltration B) 1 p (p + q)) :
    boundary (B.X p) q (columnProjection B p q x.val) = 0 := by
  cases q with
  | zero => exact boundary_zero _ _
  | succ q =>
    have hz := lower_projection B p q _ x.property.2
    change columnProjection B p q ((total B).d (p + (q + 1)) (p + q) x.val) = 0 at hz
    rw [signedProjection B p q x.val x.property.1] at hz
    have h := congrArg (fun y : (B.X p).X q => (((-1 : ℤˣ) ^ p)⁻¹) • y) hz
    change (B.X p).d (q + 1) q (columnProjection B p (q + 1) x.val) = 0
    simpa only [← mul_smul, inv_mul_cancel, one_smul, smul_zero] using h

private theorem columnCycle_mem (p q : ℕ) (z : (B.X p).cycles q) :
    columnInjection B p q ((B.X p).iCycles q z) ∈ Z (columnFiltration B) 1 p (p + q) := by
  apply mem_Z.mpr
  refine ⟨injection_mem B p p q le_rfl _, ?_⟩
  change (total B).d (p + q) (p + q - 1) (columnInjection B p q ((B.X p).iCycles q z)) ∈
    columnFiltration B ((p : ℤ) - 1) (p + q - 1)
  rw [columnBoundary_apply, cycle_d, map_zero, smul_zero, add_zero]
  exact horizontal_mem B p q _ _

private def columnCycleZ (p q : ℕ) :
    (B.X p).cycles q →ₗ[R] Z (columnFiltration B) 1 p (p + q) :=
  ((columnInjection B p q).hom.comp ((B.X p).iCycles q).hom).codRestrict _ (columnCycle_mem B p q)

private def columnCycleQuotient (p q : ℕ) :
    (B.X p).cycles q →ₗ[R] PageQuotient (columnFiltration B) 1 p (p + q) :=
  (Submodule.mkQ _).comp (columnCycleZ B p q)

private theorem cycle_exists {C : Complex.{u,v} R} (n : ℕ) (x : C.X n)
    (hx : boundary C n x = 0) : ∃ z : C.cycles n, C.iCycles n z = x := by
  let S := C.sc n
  have hnext (j : ℕ) (h : n - 1 = j) : C.d n j x = 0 := by subst j; exact hx
  let z : LinearMap.ker S.g.hom := ⟨x, hnext _ (chain_next n).symm⟩
  exact ⟨S.moduleCatCyclesIso.inv z, DFunLike.congr_fun
    (congrArg ModuleCat.Hom.hom (S.moduleCatCyclesIso_inv_iCycles)) z⟩

private theorem columnCycleQuotient_surj (p q : ℕ) :
    Function.Surjective (columnCycleQuotient B p q) := by
  intro y
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (relations (columnFiltration B) 1 p _) y
  obtain ⟨z, hz⟩ := cycle_exists q (columnProjection B p q x.val) (projectedCycle B p q x)
  refine ⟨z, (Submodule.Quotient.eq _).mpr ?_⟩
  apply rel_iff.mpr
  have h := column_decompose B p q x.val x.property.1
  have hz' : (columnCycleZ B p q z - x).val =
      -(x.val - columnInjection B p q (columnProjection B p q x.val)) := by
    change columnInjection B p q ((B.X p).iCycles q z) - x.val = _
    rw [hz, neg_sub]
  refine ⟨(columnCycleZ B p q z - x).val, ?_, 0, Submodule.zero_mem _, by simp⟩
  rw [show (1 : ℤ) - 1 = 0 by decide, Z_zero (columnFiltration_valid B), hz']
  exact Submodule.neg_mem _ h

private theorem columnCycleQuotient_zero (p q : ℕ) (z : (B.X p).cycles q) :
    columnCycleQuotient B p q z = 0 ↔ (B.X p).homologyπ q z = 0 := by
  change Submodule.Quotient.mk (columnCycleZ B p q z) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, chain_homology_zero_iff, rel_iff]
  have hp : (p : ℤ) + 1 - 1 = p := by omega
  rw [show (1 : ℤ) - 1 = 0 by decide, hp, Z_zero (columnFiltration_valid B),
    Z_zero (columnFiltration_valid B)]
  constructor
  · rintro ⟨a, ha, b, hb, he⟩
    have h := congrArg (fun x => columnProjection B p q x) he
    change columnProjection B p q (a + (total B).d (p + (q + 1)) (p + q) b) =
      columnProjection B p q (columnInjection B p q ((B.X p).iCycles q z)) at h
    rw [map_add, lower_projection B p q a ha, zero_add, signedProjection B p q b hb,
      injection_projection_apply] at h
    refine ⟨((-1 : ℤˣ) ^ p) • columnProjection B p (q + 1) b, ?_⟩
    rw [Units.smul_def, map_zsmul]
    exact h
  · rintro ⟨w, hw⟩
    let t := (((-1 : ℤˣ) ^ p)⁻¹) • w
    let a := ιTotalOrZero B down (p - 1) (q + 1) (p + q) ((B.d p (p - 1)).f (q + 1) t)
    refine ⟨-a, Submodule.neg_mem _ (horizontal_mem B p (q + 1) _ t),
      columnInjection B p (q + 1) t, injection_mem B p p (q + 1) le_rfl _, ?_⟩
    change -a + (total B).d (p + (q + 1)) (p + q) (columnInjection B p (q + 1) t) =
      columnInjection B p q ((B.X p).iCycles q z)
    rw [columnBoundary_apply]
    rw [ιTotalOrZero_eq B down p (q + 1 - 1) (p + q) rfl]
    change -a + (a + ((-1 : ℤˣ) ^ p) •
      columnInjection B p q ((B.X p).d (q + 1) q t)) = _
    rw [neg_add_cancel_left]
    have h (M N : ModuleCat.{v} R) (f : M ⟶ N) (s : ℤˣ) (x : M) : f (s • x) = s • f x := by
      simp only [Units.smul_def, map_zsmul]
    rw [show (B.X p).d (q + 1) q t = (((-1 : ℤˣ) ^ p)⁻¹) • (B.X p).d (q + 1) q w
      from h _ _ _ _ w,
      h, ← mul_smul, mul_inv_cancel, one_smul, hw]

private def firstColumnIso (p q : ℕ) :
    (B.X p).homology q ≃ₗ[R] PageQuotient (columnFiltration B) 1 p (p + q) :=
  compareQuotients ((B.X p).homologyπ q).hom (columnCycleQuotient B p q)
    (homology_surjective _ _) (columnCycleQuotient_surj B p q)
    (Submodule.ext fun z => (columnCycleQuotient_zero B p q z).symm)

private theorem firstColumnIso_cycle (p q : ℕ) (z : (B.X p).cycles q) :
    firstColumnIso B p q ((B.X p).homologyπ q z) =
      Submodule.Quotient.mk (columnCycleZ B p q z) :=
  compareQuotients_apply _ _ _ _ _ _

private def columnFirst (S : Construction.{u,v} R) (p q : ℕ) :
    (B.X p).homology q ≃ₗ[R] ((S.realize (filteredTotal B)).sequence.page 1 le_rfl).X (p, q) :=
  (firstColumnIso B p q).trans ((S.realize (filteredTotal B)).model 1 le_rfl (p, q)).symm

private theorem columnFirst_rep (S : Construction.{u,v} R) (p q : ℕ) (z : (B.X p).cycles q) :
    (S.realize (filteredTotal B)).model 1 le_rfl (p, q)
      (columnFirst B S p q ((B.X p).homologyπ q z)) =
        Submodule.Quotient.mk (columnCycleZ B p q z) := by
  change (S.realize (filteredTotal B)).model 1 le_rfl (p, q)
    (((S.realize (filteredTotal B)).model 1 le_rfl (p, q)).symm
      (firstColumnIso B p q ((B.X p).homologyπ q z))) = _
  rw [LinearEquiv.apply_symm_apply, firstColumnIso_cycle]

private theorem columnCycle_horizontal (p q : ℕ) (z : (B.X (p + 1)).cycles q) :
    (total B).d (p + 1 + q) (p + q) (columnCycleZ B (p + 1) q z).val =
      (columnCycleZ B p q (HomologicalComplex.cyclesMap (B.d (p + 1) p) q z)).val := by
  change (total B).d (p + 1 + q) (p + q)
    (columnInjection B (p + 1) q ((B.X (p + 1)).iCycles q z)) =
      columnInjection B p q ((B.X p).iCycles q (HomologicalComplex.cyclesMap (B.d (p + 1) p) q z))
  rw [columnBoundary_apply, cycle_d, map_zero, smul_zero, add_zero, cyclesMap_apply]
  rw [ιTotalOrZero_eq B down (p + 1 - 1) q (p + q) rfl]
  rfl

set_option maxHeartbeats 600000 in
private theorem columnFirst_horizontal (S : Construction.{u,v} R) (p q : ℕ)
    (x : (B.X (p + 1)).homology q) :
    ((S.realize (filteredTotal B)).sequence.page 1 le_rfl).d (p + 1, q) (p, q)
      (columnFirst B S (p + 1) q x) =
    columnFirst B S p q (HomologicalComplex.homologyMap (B.d (p + 1) p) q x) := by
  obtain ⟨z, rfl⟩ := homology_surjective (B.X (p + 1)) q x
  let P := S.realize (filteredTotal B)
  let w := columnCycleZ B (p + 1) q z
  have hrel : (pageShape 1).Rel (p + 1, q) (p, q) := by
    change ((p + 1 : ℕ) : ℤ) + -1 = p ∧ (q : ℤ) + (1 - 1) = q
    constructor <;> omega
  obtain ⟨y, h, hy, hdy⟩ := P.differential 1 le_rfl (p + 1, q) (p, q) hrel w
  have hv : y = columnCycleZ B p q (HomologicalComplex.cyclesMap (B.d (p + 1) p) q z) := by
    apply Subtype.ext
    have hh := cast_d (total B) (p + 1 + q) (p + 1 + q - 1) (p + q) h w.val
    exact hy.trans (hh.trans (columnCycle_horizontal B p q z))
  have h₀ : (P.model 1 le_rfl (p + 1, q)).symm (Submodule.Quotient.mk w) =
      columnFirst B S (p + 1) q ((B.X (p + 1)).homologyπ q z) :=
    (LinearEquiv.symm_apply_eq _).mpr (columnFirst_rep B S (p + 1) q z).symm
  rw [h₀, hv] at hdy
  apply (P.model 1 le_rfl (p, q)).injective
  rw [hdy, homologyMap_apply, columnFirst_rep]

private def columnComparison (S : Construction.{u,v} R) :
    ColumnComparison B (columnFiltration_valid B) (S.realize (filteredTotal B)) where
  first := columnFirst B S
  onCycles p q z := ⟨columnCycleZ B p q z, rfl, columnFirst_rep B S p q z⟩
  horizontal := columnFirst_horizontal B S

set_option maxHeartbeats 650000 in
private theorem columnFirst_natural (S : Construction.{u,v} R) {B D : Bicomplex.{u,v} R}
    (f : B ⟶ D) (p q : ℕ) (x : (B.X p).homology q) :
    ((S.map (A := filteredTotal B) (B := filteredTotal D) (HomologicalComplex₂.total.map f down)
      (columnPreserves f)).hom 1 le_rfl).f (p, q) (columnFirst B S p q x) =
        columnFirst D S p q (HomologicalComplex.homologyMap (f.f p) q x) := by
  obtain ⟨z, rfl⟩ := homology_surjective (B.X p) q x
  let w := columnCycleZ B p q z
  let fT := HomologicalComplex₂.total.map f down
  obtain ⟨y, hy, hm⟩ := S.mapOnCycles (A := filteredTotal B) (B := filteredTotal D)
    fT (columnPreserves f) 1 le_rfl (p, q) w
  have e : y = columnCycleZ D p q (HomologicalComplex.cyclesMap (f.f p) q z) := by
    apply Subtype.ext
    rw [hy]
    change fT.f (p + q) (columnInjection B p q ((B.X p).iCycles q z)) =
      columnInjection D p q ((D.X p).iCycles q (HomologicalComplex.cyclesMap (f.f p) q z))
    rw [cyclesMap_apply]
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (HomologicalComplex₂.ιTotal_map B D f down p q (p + q) rfl)) _
  have e' : ((S.realize (filteredTotal B)).model 1 le_rfl (p, q)).symm (Submodule.Quotient.mk w) =
      columnFirst B S p q ((B.X p).homologyπ q z) :=
    (LinearEquiv.symm_apply_eq _).mpr (columnFirst_rep B S p q z).symm
  rw [e, e'] at hm
  apply ((S.realize (filteredTotal D)).model 1 le_rfl (p, q)).injective
  rw [hm, homologyMap_apply, columnFirst_rep]

private theorem zeroFiltration_valid (C : Complex.{u,v} R) : IsFiltration (zeroFiltration C) where
  mono n p s hs := by
    by_cases hp : p < 0
    · simp [zeroFiltration, hp]
    · simp [zeroFiltration, hp, show ¬s < 0 by omega]
  differential p n := by
    by_cases h : p < 0
    · simp [zeroFiltration, h]
    · simp [zeroFiltration, h]
  below p n h := ite_eq_left h
  above p n h := ite_eq_right (by omega)

private abbrev filteredZero (C : Complex.{u,v} R) : FilteredComplex.{u,v} R :=
  ⟨C, zeroFiltration C, zeroFiltration_valid C⟩

private def zeroCycleZ (C : Complex.{u,v} R) (q : ℕ) :
    C.cycles q →ₗ[R] Z (zeroFiltration C) 1 0 q :=
  ((C.iCycles q).hom).codRestrict _ fun z => by
    rw [mem_Z]
    exact ⟨by simp [zeroFiltration], by
      change C.d q (q - 1) (C.iCycles q z) ∈ zeroFiltration C (0 - 1) (q - 1)
      rw [cycle_d]
      exact Submodule.zero_mem _⟩

private def zeroCycleQuotient (C : Complex.{u,v} R) (q : ℕ) :
    C.cycles q →ₗ[R] PageQuotient (zeroFiltration C) 1 0 q :=
  (Submodule.mkQ _).comp (zeroCycleZ C q)

private theorem zeroCycleQuotient_surj (C : Complex.{u,v} R) (q : ℕ) :
    Function.Surjective (zeroCycleQuotient C q) := by
  intro y
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (relations (zeroFiltration C) 1 0 q) y
  have hx : boundary C q x.val = 0 := by
    have h := (mem_Z.mp x.property).2
    simpa [zeroFiltration] using h
  obtain ⟨z, hz⟩ := cycle_exists q x.val hx
  exact ⟨z, congrArg Submodule.Quotient.mk (Subtype.ext hz)⟩

private theorem zeroCycleQuotient_zero (C : Complex.{u,v} R) (q : ℕ) (z : C.cycles q) :
    zeroCycleQuotient C q z = 0 ↔ C.homologyπ q z = 0 := by
  change Submodule.Quotient.mk (zeroCycleZ C q z) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, chain_homology_zero_iff, rel_iff]
  simp only [sub_self, zero_add, show (0 : ℤ) - 1 = -1 by decide, Z_zero (zeroFiltration_valid C),
    zeroFiltration, show (-1 : ℤ) < 0 by decide, show ¬(0 : ℤ) < 0 by decide, ite_true, ite_false,
    Submodule.mem_bot, Submodule.mem_top, true_and]
  constructor
  · rintro ⟨a, rfl, b, hb⟩
    rw [zero_add] at hb
    exact ⟨b, hb⟩
  · rintro ⟨b, hb⟩
    exact ⟨0, rfl, b, (zero_add _).trans hb⟩

private def zeroFirstIso (C : Complex.{u,v} R) (q n : ℕ) (h : q = n) :
    C.homology q ≃ₗ[R] PageQuotient (zeroFiltration C) 1 0 n := by
  subst n
  exact compareQuotients (C.homologyπ q).hom (zeroCycleQuotient C q)
    (homology_surjective C q) (zeroCycleQuotient_surj C q)
    (Submodule.ext fun z => (zeroCycleQuotient_zero C q z).symm)

private theorem zeroFirstIso_cycle (C : Complex.{u,v} R) (q n : ℕ) (h : q = n) (z : C.cycles q) :
    ∃ x : Z (zeroFiltration C) 1 0 n,
      x.val = (eqToHom (congrArg C.X h)) (C.iCycles q z) ∧
      zeroFirstIso C q n h (C.homologyπ q z) = Submodule.Quotient.mk x := by
  subst n
  exact ⟨zeroCycleZ C q z, rfl, compareQuotients_apply _ _ _ _ _ _⟩

private def zeroFirst (S : Construction.{u,v} R) (C : Complex.{u,v} R) (q : ℕ) :
    C.homology q ≃ₗ[R] ((S.realize (filteredZero C)).sequence.page 1 le_rfl).X (0, q) :=
  (zeroFirstIso C q (0 + q) (Nat.zero_add q).symm).trans
    ((S.realize (filteredZero C)).model 1 le_rfl (0, q)).symm

private theorem zeroFirst_rep (S : Construction.{u,v} R) (C : Complex.{u,v} R) (q : ℕ)
    (z : C.cycles q) :
    ∃ x : Z (zeroFiltration C) 1 0 (0 + q),
      x.val = (eqToHom (congrArg C.X (Nat.zero_add q).symm)) (C.iCycles q z) ∧
      (S.realize (filteredZero C)).model 1 le_rfl (0, q) (zeroFirst S C q (C.homologyπ q z)) =
        Submodule.Quotient.mk x := by
  obtain ⟨x, hx, he⟩ := zeroFirstIso_cycle C q (0 + q) (Nat.zero_add q).symm z
  refine ⟨x, hx, ?_⟩
  change ((S.realize (filteredZero C)).model 1 le_rfl (0, q))
    (((S.realize (filteredZero C)).model 1 le_rfl (0, q)).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  exact he

/-- The actual sum-total inclusion of column zero. -/
def zeroInclusion : B.X 0 ⟶ total B where
  f n := ιTotal B down 0 n n (Nat.zero_add n)
  comm' i j hij := by
    rw [show (total B).d i j = D₁ B down i j + D₂ B down i j by rfl, comp_add, ι_D₁, ι_D₂]
    have h₀ : ¬ (ComplexShape.down ℕ).Rel 0 ((ComplexShape.down ℕ).next 0) := by
      rw [ChainComplex.next_nat_zero]
      decide
    rw [HomologicalComplex₂.d₁_eq_zero B _ _ _ _ h₀, zero_add,
      HomologicalComplex₂.d₂_eq B _ 0 hij j (Nat.zero_add j)]
    change (1 : ℤˣ) • _ = _
    rw [one_smul]

private theorem edgePreserves {C : Complex.{u,v} R} (f : C ⟶ B.X 0) :
    Preserves (zeroFiltration C) (columnFiltration B) (f ≫ zeroInclusion B) := by
  intro p n x hx
  by_cases h : p < 0
  · have hx0 : x = 0 := by simpa [zeroFiltration, h] using hx
    subst x
    exact Submodule.zero_mem _
  · have hw := column_mem B p 0 n n (by omega : (0 : ℤ) ≤ p) (f.f n x)
    rw [ιTotalOrZero_eq B down 0 n n (Nat.zero_add n)] at hw
    exact hw

private theorem inclusionTransport {C : Complex.{u,v} R} (f : C ⟶ B.X 0)
    (q n : ℕ) (e : q = n) (hn : 0 + q = n) (x : C.X q) :
    (f ≫ zeroInclusion B).f n ((eqToHom (congrArg C.X e)) x) =
      ιTotal B down 0 q n hn (f.f q x) := by subst n; rfl

set_option maxHeartbeats 800000 in
private theorem edge (S : Construction.{u,v} R) {C : Complex.{u,v} R} (f : C ⟶ B.X 0) (q : ℕ)
    (x : C.homology q) :
    ((S.map (A := filteredZero C) (B := filteredTotal B) (f ≫ zeroInclusion B)
      (edgePreserves B f)).hom 1 le_rfl).f (0, q) (zeroFirst S C q x) =
      columnFirst B S 0 q (HomologicalComplex.homologyMap f q x) := by
  obtain ⟨z, rfl⟩ := homology_surjective C q x
  obtain ⟨w, hw, hrep⟩ := zeroFirst_rep S C q z
  obtain ⟨y, hy, hm⟩ := S.mapOnCycles (A := filteredZero C) (B := filteredTotal B)
    (f ≫ zeroInclusion B) (edgePreserves B f) 1 le_rfl (0, q) w
  have e : y = columnCycleZ B 0 q (HomologicalComplex.cyclesMap f q z) := by
    apply Subtype.ext
    rw [hy, hw, inclusionTransport B f q (0 + q) (Nat.zero_add q).symm rfl]
    change columnInjection B 0 q (f.f q (C.iCycles q z)) =
      columnInjection B 0 q ((B.X 0).iCycles q (HomologicalComplex.cyclesMap f q z))
    rw [cyclesMap_apply]
  have e' : ((S.realize (filteredZero C)).model 1 le_rfl (0, q)).symm (Submodule.Quotient.mk w) =
      zeroFirst S C q (C.homologyπ q z) :=
    (LinearEquiv.symm_apply_eq _).mpr hrep.symm
  rw [e, e'] at hm
  apply ((S.realize (filteredTotal B)).model 1 le_rfl (0, q)).injective
  rw [hm, homologyMap_apply, columnFirst_rep]

/-- The unsigned vertical homology description of the first page, with its edge map. -/
def columns (S : Construction.{u,v} R) : ColumnConstruction S where
  valid := columnFiltration_valid
  signedBoundary B p q := columnBoundary B p q (p + q - 1)
  comparison B := columnComparison B S
  totalPreserves f := columnPreserves f
  natural f := columnFirst_natural S f
  zeroValid := zeroFiltration_valid
  zeroFirst := zeroFirst S
  zeroFirstOnCycles := zeroFirst_rep S
  zeroInclusion := zeroInclusion
  zeroInclusion_f _ _ := rfl
  edgePreserves B f := edgePreserves B f
  edge B f := edge B S f

theorem columnComparisons : ColumnStatement.{u,v} :=
  fun _ _ S => ⟨columns S⟩

end Columns

end

end KTheoryFoundations.Topology.FilteredColumns
