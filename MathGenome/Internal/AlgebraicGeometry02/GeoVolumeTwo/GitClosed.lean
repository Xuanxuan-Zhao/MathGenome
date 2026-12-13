import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.GitClosed
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.GIT01
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ReducedAffineProducts
import MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Affine.SmoothnessCriteria
import Batteries.Tactic.OpenPrivate

open LinearAlgebraicGroups RepTheorySurvey.Invariants.Specs PrimeSpectrum
open GeoVolumeTwo.GIT
open scoped TensorProduct
universe u
noncomputable section
namespace GeoVolumeTwo.GitClosed
open private isReduced_of_smooth_algebra from MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Affine.SmoothnessCriteria

variable {k : Type u} [Field k] {H : HopfAlgebraCategory k}
  {A : Type u} [CommRing A] [Algebra k A] (ρ : RationalAlgebraAction H A)
  {h : H →ₗ[k] k}

private def slice (h : H →ₗ[k] k) : A ⊗[k] H →ₗ[B ρ] A :=
  (TensorProduct.AlgebraTensorModule.rid k (B ρ) A).toLinearMap.comp
    (TensorProduct.AlgebraTensorModule.lTensor (B ρ) A h)

theorem equalizerOfAverage (a : Averaging H h)
    (C : Type u) [CommRing C] [Algebra (B ρ) C] : equalizerOn ρ C := by
  obtain ⟨P, hp, he⟩ := a.reynolds ρ
  let R : A →ₗ[B ρ] B ρ :=
    { toFun := P
      map_add' := map_add _
      map_smul' := hp.2.1 }
  let T := (TensorProduct.AlgebraTensorModule.rid (B ρ) C C).toLinearMap.comp
    (R.baseChange C)
  have rt (c : C) (x : A) : T (c ⊗ₜ[B ρ] x) = P x • c := by
    simp only [T, LinearMap.comp_apply, LinearMap.baseChange_tmul]
    rfl
  have unit (c : C) : T (algebraMap C (C ⊗[B ρ] A) c) = c := by
    change T (c ⊗ₜ[B ρ] (1 : A)) = c
    rw [rt, show P 1 = 1 from hp.2.2 1, one_smul]
  refine ⟨Function.LeftInverse.injective (g := T) unit, ?_⟩
  intro s
  constructor
  · rintro ⟨c, rfl⟩
    change (actionLinear ρ).baseChange C (c ⊗ₜ[B ρ] (1 : A)) =
      (projectionLinear ρ).baseChange C (c ⊗ₜ[B ρ] (1 : A))
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
    exact congrArg (fun t : A ⊗[k] H => c ⊗ₜ[B ρ] t) ((map_one ρ.coaction).trans
      (map_one (proj (A := A) (H := H))).symm)
  · intro hs
    let L := (slice ρ h).baseChange C
    have p (z : C ⊗[B ρ] A) :
        L ((actionLinear ρ).baseChange C z) = algebraMap C _ (T z) := by
      induction z using TensorProduct.inductionOn with
      | add _ _ e f => rw [map_add, map_add, e, f, map_add, map_add]
      | tmul c x =>
        rw [rt, LinearMap.baseChange_tmul]
        dsimp only [L]
        rw [LinearMap.baseChange_tmul]
        change c ⊗ₜ[B ρ] average (rationalToRightComodule ρ) h x =
          (P x • c) ⊗ₜ[B ρ] (1 : A)
        rw [← he, TensorProduct.smul_tmul]
        change _ = c ⊗ₜ[B ρ] ((P x : A) * 1)
        rw [mul_one]
    have q (z : C ⊗[B ρ] A) : L ((projectionLinear ρ).baseChange C z) = z := by
      induction z using TensorProduct.inductionOn with
      | add _ _ e f => rw [map_add, map_add, e, f]
      | tmul c x =>
        dsimp only [L]
        rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
        change c ⊗ₜ[B ρ] (h 1 • x) = _
        rw [a.normalized, one_smul]
    exact ⟨T s, by rw [← p, hs, q]⟩

theorem universalEqualizer : Specs.GeoVolumeTwo.GitClosed.universalEqualizer.{u} := by
  intro k _ H A _ _ ρ red
  obtain ⟨_, a, _⟩ := GitAverage.reductive red
  exact fun C _ _ => equalizerOfAverage ρ a C

private lemma preserves (h : H →ₗ[k] k) (P : A →ₗ[k] B ρ)
    (he : ∀ x, (P x : A) = average (rationalToRightComodule ρ) h x)
    {I : Ideal A} (hi : stableIdeal ρ I) {x : A} (hx : x ∈ I) :
    (P x : A) ∈ I := by
  let j := Ideal.Quotient.mkₐ k I
  let F := Algebra.TensorProduct.map j (AlgHom.id k H)
  let L := (TensorProduct.rid k (A ⧸ I)).toLinearMap.comp (h.lTensor (A ⧸ I))
  have e (t : A ⊗[k] H) : j (slice ρ h t) = L (F t) := by
    induction t using TensorProduct.inductionOn with
    | add _ _ e f => simp only [map_add, e, f]
    | tmul y z => exact map_smul j (h z) y
  rw [he]
  apply (Ideal.Quotient.eq_zero_iff_mem).mp
  change j (slice ρ h (ρ.coaction x)) = 0
  rw [e, show F (ρ.coaction x) = 0 from hi x hx, map_zero]

private lemma onMap (P : A →ₗ[k] B ρ) (hp : rationalIsReynolds ρ P)
    (J : Ideal (B ρ)) {x : A} (hx : x ∈ J.map (B ρ).val) : P x ∈ J := by
  suffices ∀ y, P (x * y) ∈ J by simpa using this 1
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b,hb,rfl⟩ := hx
    intro y
    change P ((b : A) * y) ∈ J
    rw [hp.2.1]
    exact Ideal.mul_mem_right _ J hb
  | zero => simp
  | add x z _ _ i j =>
    intro y
    rw [add_mul, map_add]
    exact J.add_mem (i y) (j y)
  | smul r x _ i =>
    intro y
    rw [smul_eq_mul, mul_comm r, mul_assoc]
    exact i _

theorem imageOfAverage (a : Averaging H h) (I : Ideal A) (hi : stableIdeal ρ I) :
    quotientMap ρ '' zeroLocus I = zeroLocus (I.comap (B ρ).val : Set (B ρ)) := by
  obtain ⟨P, hp, he⟩ := a.reynolds ρ
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact fun _ hx => (mem_zeroLocus q _).mp hq hx
  · intro hI
    have hle : I.comap (B ρ).val ≤ p.asIdeal := (mem_zeroLocus p _).mp hI
    have hall : (I ⊔ p.asIdeal.map (B ρ).val).comap (B ρ).val ≤ p.asIdeal := by
      intro b hb
      obtain ⟨x, hx, y, hy, e⟩ := Submodule.mem_sup.mp hb
      rw [← hp.2.2 b, ← show x + y = (b : A) from e, map_add]
      exact p.asIdeal.add_mem (hle (preserves ρ _ P he hi hx)) (onMap ρ P hp _ hy)
    obtain ⟨Q, hQ, prime, le⟩ := Ideal.exists_ideal_comap_le_prime p.asIdeal _ hall
    obtain ⟨l,r⟩ := sup_le_iff.mp hQ
    exact ⟨⟨Q, prime⟩, l, PrimeSpectrum.ext (le.antisymm (Ideal.map_le_iff_le_comap.mp r))⟩

theorem images : Specs.GeoVolumeTwo.GitClosed.images.{u} := by
  intro k _ H A _ _ ρ red
  obtain ⟨_, a, _⟩ := GitAverage.reductive red
  refine ⟨?_, imageOfAverage ρ a⟩
  intro p
  have hb : stableIdeal ρ ⊥ := by
    intro x hx
    rw [Ideal.mem_bot.mp hx, map_zero, map_zero]
  have hpe : p ∈ quotientMap ρ '' zeroLocus (⊥ : Ideal A) := by
    rw [imageOfAverage ρ a _ hb, mem_zeroLocus]
    intro b h
    have e : (b : A) = 0 := h
    rw [show b = 0 from Subtype.ext e]
    exact p.asIdeal.zero_mem
  obtain ⟨q, _, e⟩ := hpe
  exact ⟨q, e⟩

theorem stableReduction [IsAlgClosed k] [Algebra.Smooth k H] [Algebra.FiniteType k A]
    (Z : Set (PrimeSpectrum A)) (hz : IsClosed Z) (hs : stableSet ρ Z) :
    stableIdeal ρ (vanishingIdeal Z) := by
  let I := vanishingIdeal Z
  let j := Ideal.Quotient.mkₐ k I
  let F := Algebra.TensorProduct.map j (AlgHom.id k H)
  have : IsReduced (A ⧸ I) :=
    (Ideal.isRadical_iff_quotient_reduced I).mp (isRadical_vanishingIdeal Z)
  have : IsReduced H := isReduced_of_smooth_algebra k H
  have : IsReduced ((A ⧸ I) ⊗[k] H) :=
    (SchemeFoundations.ReducedAffineProducts.tensor_reduced k (A ⧸ I) H).2.1
  intro x hx
  change F (ρ.coaction x) = 0
  suffices F (ρ.coaction x) ∈ vanishingIdeal Set.univ by
    rwa [vanishingIdeal_univ, nilradical_eq_zero, Ideal.zero_eq_bot, Ideal.mem_bot] at this
  apply (mem_vanishingIdeal _ _).mpr
  intro q _
  let p := comap F.toRingHom q
  have hq : p ∈ comap ρ.coaction.toRingHom ⁻¹' Z := by
    rw [show _ = _ from hs]
    apply Set.mem_preimage.mpr
    rw [← hz.closure_eq, ← zeroLocus_vanishingIdeal_eq_closure, mem_zeroLocus]
    intro y hy
    change F ((y : A) ⊗ₜ[k] (1 : H)) ∈ q.asIdeal
    change (j y ⊗ₜ[k] (1 : H)) ∈ q.asIdeal
    rw [show j y = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hy, TensorProduct.zero_tmul]
    exact q.asIdeal.zero_mem
  exact (mem_vanishingIdeal _ _).mp hx _ hq

theorem closedSets : Specs.GeoVolumeTwo.GitClosed.closedSets.{u} := by
  intro k _ _ H _ A _ _ _ ρ red Z hz hs
  obtain ⟨_, a, _⟩ := GitAverage.reductive red
  have eq (W : Set (PrimeSpectrum A)) (hw : IsClosed W) (ht : stableSet ρ W) :
      quotientMap ρ '' W = zeroLocus ((vanishingIdeal W).comap (B ρ).val : Set (B ρ)) := by
    have e := imageOfAverage ρ a _ (stableReduction ρ W hw ht)
    rwa [zeroLocus_vanishingIdeal_eq_closure, hw.closure_eq] at e
  refine ⟨stableReduction ρ Z hz hs, by rw [eq Z hz hs]; exact isClosed_zeroLocus _, ?_⟩
  intro W hw ht hd
  have sum : vanishingIdeal Z ⊔ vanishingIdeal W = ⊤ := by
    rw [← zeroLocus_empty_iff_eq_top, zeroLocus_sup,
      zeroLocus_vanishingIdeal_eq_closure, zeroLocus_vanishingIdeal_eq_closure,
      hz.closure_eq, hw.closure_eq]
    exact Set.disjoint_iff_inter_eq_empty.mp hd
  obtain ⟨x, hx, y, hy, e⟩ := Submodule.mem_sup.mp
    (show (1 : A) ∈ vanishingIdeal Z ⊔ vanishingIdeal W by rw [sum]; trivial)
  obtain ⟨P, hp, he⟩ := a.reynolds ρ
  rw [eq Z hz hs, eq W hw ht, Set.disjoint_iff_inter_eq_empty, ← zeroLocus_sup]
  apply zeroLocus_empty_of_one_mem
  change (1 : B ρ) ∈ (vanishingIdeal Z).comap (B ρ).val ⊔ (vanishingIdeal W).comap (B ρ).val
  rw [← show P 1 = 1 from hp.2.2 1, ← e, map_add]
  exact Submodule.mem_sup.mpr
    ⟨_, preserves ρ _ P he (stableReduction ρ Z hz hs) hx,
     _, preserves ρ _ P he (stableReduction ρ W hw ht) hy, rfl⟩
end GeoVolumeTwo.GitClosed

namespace GeoVolumeTwo.GitClosed
open Algebra.TensorProduct (includeLeft includeRight lift map)
variable {R S D : Type u} [CommRing R] [CommRing S] [CommRing D]
  [Algebra R S] [Algebra R D] {U : Set (PrimeSpectrum R)}

private lemma overTensor {C : Type u} [CommRing C] [Algebra R C]
    (hc : liesOver U C) (T : Type u) [CommRing T] [Algebra R T] :
    liesOver U (C ⊗[R] T) := by
  intro p
  exact hc (comap (includeLeft : C →ₐ[R] C ⊗[R] T).toRingHom p)

private lemma regExt {s t : Regular U R}
    (h : ∀ (C : Type u) [CommRing C] [Algebra R C] (hc : liesOver U C),
      s.val C hc (Algebra.ofId R C) = t.val C hc (Algebra.ofId R C)) : s = t := by
  cases s with
  | mk v n =>
    cases t with
    | mk w m =>
      suffices v = w by subst w; rfl
      funext C _ _ hc x
      have e : x = Algebra.ofId R C := AlgHom.ext fun r => x.commutes r
      subst x
      exact h C hc

theorem descentOfEqualizer (f g : S →ₐ[R] D)
    (eq : ∀ (C : Type u) [CommRing C] [Algebra R C],
      Function.Injective (algebraMap C (C ⊗[R] S)) ∧
      ∀ z : C ⊗[R] S, (∃ c : C, algebraMap C _ c = z) ↔
        map (AlgHom.id R C) f z = map (AlgHom.id R C) g z) :
    descent U f g := by
  intro s
  constructor
  · intro hs
    have localDesc (C : Type u) [CommRing C] [Algebra R C] (hc : liesOver U C) :
        ∃! c : C, ∀ (E : Type u) [CommRing E] [Algebra R E] (he : liesOver U E)
          (i : C →ₐ[R] E) (x : S →ₐ[R] E), i c = s.val E he x := by
      let z := s.val (C ⊗[R] S) (overTensor hc S) includeRight
      have e (a : S →ₐ[R] D) :
          map (AlgHom.id R C) a z =
            s.val (C ⊗[R] D) (overTensor hc D) (includeRight.comp a) := by
        unfold z
        rw [s.natural _ _ _ (overTensor hc D), Algebra.TensorProduct.map_comp_includeRight]
      obtain ⟨c, h⟩ := ((eq C).2 z).mpr (by rw [e, e, hs])
      change (includeLeft : C →ₐ[R] C ⊗[R] S) c = z at h
      refine ⟨c, ?_, fun y hy => (eq C).1 ((hy _ (overTensor hc S) includeLeft includeRight).trans h.symm)⟩
      intro E _ _ he i x
      let F := lift i x (fun _ _ => Commute.all _ _)
      have m := congrArg F h
      change F.comp includeLeft c = F (s.val _ _ includeRight) at m
      rw [s.natural _ _ _ he, show F.comp includeLeft = i from
        Algebra.TensorProduct.lift_comp_includeLeft _ _ _,
        show F.comp includeRight = x from Algebra.TensorProduct.lift_comp_includeRight' _ _ _] at m
      exact m
    let t (C : Type u) [CommRing C] [Algebra R C] (hc : liesOver U C) :=
      (localDesc C hc).exists.choose
    have ht (C : Type u) [CommRing C] [Algebra R C] (hc : liesOver U C) :=
      (localDesc C hc).exists.choose_spec
    have nat (C E : Type u) [CommRing C] [CommRing E] [Algebra R C] [Algebra R E]
        (hc : liesOver U C) (he : liesOver U E) (i : C →ₐ[R] E) :
        i (t C hc) = t E he := by
      apply (localDesc E he).unique _ (ht E he)
      intro L _ _ hl j x
      exact ht C hc L hl (j.comp i) x
    refine ⟨⟨fun C _ _ hc _ => t C hc, fun C E _ _ _ _ hc he _ i => nat C E hc he i⟩,
      fun C _ _ hc x => ht C hc C hc (AlgHom.id R C) x, ?_⟩
    intro w hw
    apply regExt
    intro C _ _ hc
    apply (localDesc C hc).unique _ (ht C hc)
    intro E _ _ he i x
    rw [w.natural _ _ _ he, show i.comp (Algebra.ofId R C) = Algebra.ofId R E from
      AlgHom.ext fun r => i.commutes r, hw]
  · rintro ⟨t, ht, _⟩ C _ _ hc x
    rw [← ht, ← ht]

theorem sheaf : Specs.GeoVolumeTwo.GitClosed.sheaf.{u} := by
  intro k _ H A _ _ ρ red U
  apply descentOfEqualizer
  intro C _ _
  exact universalEqualizer ρ red C

end GeoVolumeTwo.GitClosed
