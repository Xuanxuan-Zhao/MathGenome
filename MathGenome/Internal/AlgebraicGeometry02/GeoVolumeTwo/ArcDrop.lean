import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Normality.DimensionOneDVR
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ArcDrop
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.FormalArc

open GeoVolumeTwo.FormalArc IsLocalRing PowerSeries
universe u
namespace GeoVolumeTwo.ArcDrop

private theorem uniform {R : Type*} [CommRing R] (I J : Ideal R) (t : R)
    (h : I.FG) (H : ∀ x ∈ I, ∃ n : ℕ, t^n * x ∈ J) :
    ∃ n : ℕ, ∀ x ∈ I, t^n * x ∈ J := by
  classical
  obtain ⟨s, hs⟩ := h
  change Ideal.span (s : Set R) = I at hs
  subst I
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s _ ih =>
    rw [Finset.coe_insert, Ideal.span_insert] at H ⊢
    obtain ⟨m, hm⟩ := H a (Ideal.mem_sup_left (Ideal.subset_span rfl))
    obtain ⟨n, hn⟩ := ih fun x hx => H x (Ideal.mem_sup_right hx)
    refine ⟨m+n, ?_⟩
    rw [← Ideal.span_singleton_mul_le_iff, Ideal.mul_sup, sup_le_iff,
      Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem,
      Ideal.span_singleton_mul_le_iff]
    constructor
    · rw [add_comm, pow_add, mul_assoc]
      exact J.mul_mem_left _ hm
    · intro x hx
      rw [pow_add, mul_assoc]
      exact J.mul_mem_left _ (hn x hx)

theorem torsion : Specs.GeoVolumeTwo.ArcDrop.torsion.{u} := by
  intro k _ R _ _ f hf t ht P L v hv he
  have : P.IsPrime := RingHom.ker_isPrime f
  apply uniform _ _ _ (IsNoetherian.noetherian _)
  intro x hx
  have h := Ideal.mem_map_of_mem (algebraMap R L) hx
  rw [he, ← Set.image_singleton, ← Ideal.map_span] at h
  obtain ⟨s, hs, hxs⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    P.primeCompl L _ _).mp h
  have hne : f s ≠ 0 := hs
  obtain ⟨u, hu⟩ := isUnit_divided_by_X_pow_order hne
  obtain ⟨y, hy⟩ := hf (↑u⁻¹)
  let n := (f s).order.toNat
  have e : t^n - y*s ∈ P := by
    rw [RingHom.mem_ker, map_sub, map_pow, ht, map_mul, hy, sub_eq_zero]
    have h' : X^n * (u : PowerSeries k) = f s := by
      rw [hu]; exact X_pow_order_mul_divXPowOrder
    rw [← h', mul_left_comm, Units.inv_mul, mul_one]
  refine ⟨n, ?_⟩
  have h₁ : (t^n - y*s)*x ∈ P^2 := by rw [sq]; exact Ideal.mul_mem_mul e hx
  rw [sub_mul, mul_assoc] at h₁
  exact Submodule.mem_sup.mpr ⟨_, h₁, _, (Ideal.span {v}).mul_mem_left y hxs, sub_add_cancel _ _⟩

private theorem generic {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [IsIntegrallyClosed R] (P : Ideal R) [P.IsPrime] (h : P.height = 1) :
    let L := Localization.AtPrime P
    ∃ v ∈ P, P.map (algebraMap R L) = Ideal.span {algebraMap R L v} := by
  intro L
  have hd : ringKrullDim L = 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height P, h]; rfl
  have he := AdvCommAlg.Normality.dimension_one_dvr_equivalences L hd
  have : IsDiscreteValuationRing L := he.2.mp (he.1.mp
    (isIntegrallyClosed_of_isLocalization L P.primeCompl P.primeCompl_le_nonZeroDivisors))
  obtain ⟨z, hz⟩ := Submodule.IsPrincipal.principal (P.map (algebraMap R L))
  have hm : z ∈ P.map (algebraMap R L) := by rw [hz]; exact Submodule.subset_span rfl
  obtain ⟨⟨v,s⟩, e⟩ := (IsLocalization.mem_map_algebraMap_iff P.primeCompl L).mp hm
  refine ⟨v, v.property, hz.trans (Ideal.span_singleton_eq_span_singleton.mpr ?_)⟩
  exact ⟨(IsLocalization.map_units L s).unit, e⟩

/-- The coefficients occurring modulo the square form an ideal on the arc.
Lift its generator to obtain a single relation valid for the entire kernel. -/
private theorem cyclic {k R : Type*} [Field k] [CommRing R]
    (f : R →+* PowerSeries k) (hf : Function.Surjective f)
    (P : Ideal R) (hp : P = RingHom.ker f) (a v : R) (hv : v ∈ P)
    (h : ∀ x ∈ P, a*x ∈ P^2 ⊔ Ideal.span {v}) :
    ∃ w ∈ P, Ideal.span {a} * P ≤ P^2 ⊔ Ideal.span {a*w} := by
  let J := Ideal.span {a} * P ⊔ P^2
  let D : Ideal R := Submodule.comap (LinearMap.mul R R v) J
  obtain ⟨g, hg⟩ := Submodule.IsPrincipal.principal (D.map f)
  have hg' : g ∈ D.map f := by rw [hg]; exact Submodule.subset_span rfl
  obtain ⟨c, hc, rfl⟩ := (Ideal.mem_map_iff_of_surjective f hf).mp hg'
  change v*c ∈ Ideal.span {a} * P ⊔ P^2 at hc
  obtain ⟨y, hy, z, hz, he⟩ := Submodule.mem_sup.mp hc
  obtain ⟨w, hw, rfl⟩ := Ideal.mem_span_singleton_mul.mp hy
  refine ⟨w, hw, Ideal.span_singleton_mul_le_iff.mpr ?_⟩
  intro x hx
  obtain ⟨b, hb, r, hr, er⟩ := Submodule.mem_sup.mp (h x hx)
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.mp hr
  have hd : d ∈ D := by
    change v*d ∈ J
    rw [eq_sub_of_add_eq' er]
    exact J.sub_mem (Ideal.mem_sup_left (Ideal.mem_span_singleton_mul.mpr ⟨x,hx,rfl⟩))
      (Ideal.mem_sup_right hb)
  have hm := Ideal.mem_map_of_mem f hd
  rw [hg] at hm
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hm
  obtain ⟨e, rfl⟩ := hf q
  have hker : d-c*e ∈ P := by rw [hp, RingHom.mem_ker, map_sub, map_mul, hq, sub_self]
  have h₂ : v*(d-c*e) ∈ P^2 := by rw [sq]; exact Ideal.mul_mem_mul hv hker
  refine Submodule.mem_sup.mpr ⟨b + v*(d-c*e) + z*e,
    (P^2).add_mem ((P^2).add_mem hb h₂) ((P^2).mul_mem_right e hz),
    a*w*e, Ideal.mem_span_singleton.mpr (dvd_mul_right _ _), ?_⟩
  rw [← er, mul_sub, ← mul_assoc v, ← he]
  ring

private theorem drop {R S : Type*} [CommRing R] [CommRing S] [IsDomain S]
    [IsLocalRing S] [IsNoetherianRing S] (g : R →+* S)
    (P : Ideal R) (Q : Ideal S) (hq : Q ≠ ⊤) (a : R) (ha : g a ≠ 0)
    (ht : P.map g = Ideal.span {g a} * Q)
    (w : R) (hw : w ∈ P) (h : Ideal.span {a} * P ≤ P^2 ⊔ Ideal.span {a*w}) :
    Q.IsPrincipal := by
  have hm := Ideal.mem_map_of_mem g hw
  rw [ht] at hm
  obtain ⟨y, hy, ey⟩ := Ideal.mem_span_singleton_mul.mp hm
  have H := Ideal.map_mono (f := g) h
  rw [Ideal.map_mul, Ideal.map_span, Set.image_singleton, Ideal.map_sup,
    Ideal.map_pow, ht, Ideal.map_span, Set.image_singleton, map_mul, ← ey,
    mul_pow, ← mul_assoc, ← sq, ← mul_assoc, ← Ideal.span_singleton_mul_span_singleton,
    ← Ideal.span_singleton_mul_span_singleton] at H
  have H' : Q ≤ Q^2 ⊔ Ideal.span {y} := by
    apply (Ideal.span_singleton_mul_right_mono (pow_ne_zero 2 ha)).mp
    rw [← Ideal.span_singleton_pow, Ideal.mul_sup]
    simpa only [sq] using H
  refine ⟨⟨y, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr hy)⟩⟩
  apply Submodule.le_of_le_smul_of_le_jacobson_bot (I := Q) (IsNoetherian.noetherian _)
  · rw [jacobson_eq_maximalIdeal _ bot_ne_top]
    exact le_maximalIdeal hq
  · rw [sup_comm, sq] at H'
    exact H'

private theorem regular {k : Type u} [Field k] (B : Branch k)
    (φ : ∀ n, B.R n →+* PowerSeries k) (H : Compatible B φ)
    (n : ℕ) [IsNoetherianRing (B.R n)] (hd : ringKrullDim (B.R n) = 2)
    (hs : Function.Surjective (φ n)) (hp : (RingHom.ker (φ n)).IsPrincipal) :
    IsRegularLocalRing (B.R n) := by
  obtain ⟨y, hy⟩ := hp.principal
  change RingHom.ker (φ n) = Ideal.span {y} at hy
  have he : maximalIdeal (B.R n) = Ideal.span {B.t n, y} := by
    rw [← B.center, Ideal.span_insert, ← hy]
    apply le_antisymm
    · intro x hx
      have ht : X ∣ φ n x := X_dvd_iff.mpr ((H.1 n x).trans hx)
      obtain ⟨p, hp⟩ := ht
      obtain ⟨z, rfl⟩ := hs p
      refine Submodule.mem_sup.mpr ⟨B.t n*z, Ideal.mem_span_singleton.mpr (dvd_mul_right _ _),
        x-B.t n*z, ?_, add_sub_cancel _ _⟩
      rw [RingHom.mem_ker, map_sub, map_mul, H.2.2.1, hp, sub_self]
    · refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr (B.van n)) ?_
      intro x hx
      rw [RingHom.mem_ker, ← H.1, show φ n x = 0 from hx, map_zero]
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [hd, he]
  have h : (Ideal.span {B.t n, y}).spanFinrank ≤ 2 :=
    (Submodule.spanFinrank_span_le_ncard_of_finite ((Set.finite_singleton y).insert (B.t n))).trans
      ((Set.ncard_insert_le _ _).trans (by simp))
  exact_mod_cast h

theorem regularStage : Specs.GeoVolumeTwo.ArcDrop.regularStage.{u} := by
  intro k _ B hno hn hd φ H hs
  have : (RingHom.ker (φ 0)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨v, hv, he⟩ := generic _ (FormalArc.height B (hd 0) φ H hs)
  obtain ⟨n, ht⟩ := torsion k (B.R 0) (φ 0) hs (B.t 0) (H.2.2.1 0) v hv he
  obtain ⟨w, hw, h⟩ := cyclic (φ 0) hs _ rfl _ v hv ht
  have et (i) : B.toStage i (B.t 0) = B.t i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Branch.toStage, RingHom.comp_apply, ih, B.step_t]
  have hq := (RingHom.ker_isPrime (φ n)).ne_top
  have hp := drop (B.toStage n) _ _ hq (B.t 0 ^ n)
    (by rw [map_pow, et]; exact pow_ne_zero n (B.ne n))
    (by rw [map_pow, et]; exact transforms B φ H hs n) w hw h
  exact ⟨n, hp, regular B φ H n (hd n) (onto B φ H hs n) hp⟩

end GeoVolumeTwo.ArcDrop
