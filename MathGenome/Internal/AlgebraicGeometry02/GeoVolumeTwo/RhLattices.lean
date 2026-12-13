import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RhLattices
import Mathlib.RingTheory.Polynomial.Basic

noncomputable section
namespace GeoVolumeTwo.RhLattices
open GeoVolumeTwo.RH Polynomial Filter
set_option maxHeartbeats 800000

variable (e : EndPoint) (a : ℂ)

lemma nz : parameter e ≠ 0 := by
  cases e
  · exact RatFunc.X_ne_zero
  · exact inv_ne_zero RatFunc.X_ne_zero

lemma evnz {q : ℂ[X]} (h : q.eval a ≠ 0) : aeval (parameter e) q ≠ 0 := by
  have ht : Transcendental ℂ (parameter e) := by
    cases e
    · exact RatFunc.transcendental_X
    · exact fun h => RatFunc.transcendental_X (IsAlgebraic.inv_iff.mp h)
  intro he
  have := transcendental_iff_injective.mp ht (he.trans (map_zero _).symm)
  simp [this] at h

def R : Subring K where
  carrier := {f | ∃ p q : ℂ[X], q.eval a ≠ 0 ∧
    f = aeval (parameter e) p / aeval (parameter e) q}
  zero_mem' := ⟨0,1,by simp,by simp⟩
  one_mem' := ⟨1,1,by simp,by simp⟩
  neg_mem' := by
    rintro _ ⟨p,q,h,rfl⟩
    exact ⟨-p,q,h,by simp only [map_neg,div_eq_mul_inv,neg_mul]⟩
  add_mem' := by
    rintro _ _ ⟨p,q,h,rfl⟩ ⟨r,s,k,rfl⟩
    refine ⟨p*s+r*q,q*s,by simpa using mul_ne_zero h k, ?_⟩
    simp only [map_mul, map_add]
    rw [div_add_div _ _ (evnz e a h) (evnz e a k)]
    ring
  mul_mem' := by
    rintro _ _ ⟨p,q,h,rfl⟩ ⟨r,s,k,rfl⟩
    exact ⟨p*r,q*s,by simpa using mul_ne_zero h k, by simp [div_mul_div_comm]⟩

lemma polyMem (p : ℂ[X]) : aeval (parameter e) p ∈ R e a :=
  ⟨p,1,by simp,by simp⟩

lemma xMem : parameter e ∈ R e a := by simpa using polyMem e a X
lemma cMem (b : ℂ) : algebraMap ℂ K b ∈ R e a := by simpa using polyMem e a (C b)

instance noeth : IsNoetherianRing (R e a) := by
  let f : ℂ[X] →+* R e a := (aeval (parameter e) : ℂ[X] →ₐ[ℂ] K).toRingHom.codRestrict
    (R e a) (polyMem e a)
  apply (isNoetherianRing_iff_ideal_fg _).mpr
  intro I
  have eq : Ideal.map f (Ideal.comap f I) = I := by
    apply le_antisymm (Ideal.map_le_iff_le_comap.mpr le_rfl)
    intro y hy
    obtain ⟨p,q,h,he⟩ := y.property
    let u : R e a := ⟨(aeval (parameter e) q)⁻¹,1,q,h,by simp⟩
    have hp : f p = f q * y := by
      apply Subtype.ext
      change aeval (parameter e) p = aeval (parameter e) q * (y : K)
      rw [he, mul_div_cancel₀ _ (evnz e a h)]
    have hu : y = u * f p := by
      apply Subtype.ext
      change (y : K) = (aeval (parameter e) q)⁻¹ * aeval (parameter e) p
      rw [he, div_eq_mul_inv, mul_comm]
    rw [hu]
    apply Ideal.mul_mem_left
    apply Ideal.mem_map_of_mem
    change f p ∈ I
    rw [hp]
    exact Ideal.mul_mem_left _ _ hy
  obtain ⟨s,hs,h⟩ := Submodule.fg_def.mp (IsNoetherian.noetherian (Ideal.comap f I))
  refine Submodule.fg_def.mpr ⟨f '' s, hs.image _, ?_⟩
  change Ideal.span (f '' s) = I
  rw [← Ideal.map_span, show Ideal.span s = _ from h, eq]

lemma rewritePoly (p : ℂ[X]) : ∃ (n : ℕ) (q : ℂ[X]),
    parameter e ^ n * algebraMap ℂ[X] K p = aeval (parameter e) q := by
  rw [← RatFunc.aeval_X_left_eq_algebraMap]
  have z : ∃ (n : ℕ) (q : ℂ[X]), parameter e ^ n * Z = aeval (parameter e) q := by
    cases e
    · exact ⟨0,X,by simp [parameter]⟩
    · exact ⟨1,1,by simp [parameter, Z, RatFunc.X_ne_zero]⟩
  induction p using Polynomial.induction_on with
  | C c => exact ⟨0,C c,by simp⟩
  | add p q hp hq =>
    obtain ⟨m,r,hr⟩ := hp
    obtain ⟨n,s,hs⟩ := hq
    refine ⟨m+n,X^n*r+X^m*s,?_⟩
    simp only [map_add,map_mul,map_pow,aeval_X,← hr,← hs,pow_add]
    ring
  | monomial i c ih =>
    obtain ⟨m,r,hr⟩ := ih
    obtain ⟨n,s,hs⟩ := z
    refine ⟨m+n,r*s,?_⟩
    rw [pow_succ,← mul_assoc,map_mul,aeval_X,map_mul _ r s,← hr,← hs,pow_add]
    unfold Z
    ring

lemma clearScalar (t : K) : ∃ n : ℕ, parameter e ^ n * t ∈ R e 0 := by
  induction t using RatFunc.induction_on with
  | _ p q hq =>
    obtain ⟨m,r,hr⟩ := rewritePoly e p
    obtain ⟨n,s,hs⟩ := rewritePoly e q
    have sn : s ≠ 0 := by
      intro h
      rw [h,map_zero] at hs
      exact mul_ne_zero (pow_ne_zero n (nz e))
        (RatFunc.algebraMap_ne_zero hq) hs
    obtain ⟨u,hu,h⟩ := s.exists_eq_pow_rootMultiplicity_mul_and_not_dvd sn 0
    rw [dvd_iff_isRoot] at h
    rw [hu,map_zero,sub_zero,map_mul,map_pow,aeval_X] at hs
    refine ⟨m+s.rootMultiplicity 0,X^n*r,u,h,?_⟩
    rw [map_mul,map_pow,aeval_X,← hr,pow_add]
    have hn := evnz e 0 (q := u) h
    have hq' := RatFunc.algebraMap_ne_zero hq
    field_simp
    linear_combination -(parameter e ^ m * algebraMap ℂ[X] K p) * hs

variable {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {S : Subring K}

def Full (M : Submodule S V) := M.FG ∧ Submodule.span K (M : Set V) = ⊤

lemma lattice_iff (B : GenericConnection) (S : Subring K) (L : Set B.V) :
    Lattice B S L ↔ ∃ M : Submodule S B.V, Full M ∧ L = ↑M := by
  have mem {n : ℕ} (b : Fin n → B.V) (v : B.V) :
      v ∈ Submodule.span S (Set.range b) ↔ ∃ a : Fin n → K,
        (∀ i, a i ∈ S) ∧ v = ∑ i, a i • b i := by
    rw [Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c,rfl⟩
      exact ⟨fun i => c i, fun i => (c i).property,rfl⟩
    · rintro ⟨c,h,rfl⟩
      exact ⟨fun i => ⟨c i,h i⟩,rfl⟩
  constructor
  · rintro ⟨n,b,h,hb⟩
    exact ⟨_,⟨Submodule.fg_span (Set.finite_range b),
      (Submodule.span_span_of_tower S K _).trans h⟩, Set.ext fun v => (hb v).trans (mem b v).symm⟩
  · rintro ⟨M,⟨fg,h⟩,rfl⟩
    obtain ⟨n,b,rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.mp fg
    exact ⟨n,b,(Submodule.span_span_of_tower S K _).symm.trans h,mem b⟩

lemma sm {M : Submodule S V} {t : K} {v : V} (ht : t ∈ S) (hv : v ∈ M) :
    t • v ∈ M := M.smul_mem (⟨t,ht⟩ : S) hv

lemma higher {M : Submodule (R e 0) V} {n m : ℕ} {v : V}
    (h : parameter e ^ n • v ∈ M) (le : n ≤ m) : parameter e ^ m • v ∈ M := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [add_comm,pow_add,mul_smul]
  exact sm (pow_mem (xMem e 0) _) h

lemma clearVec {M : Submodule (R e 0) V} (h : Full M) (v : V) :
    ∃ n : ℕ, parameter e ^ n • v ∈ M := by
  have hv : v ∈ Submodule.span K (M : Set V) := by rw [h.2]; trivial
  induction hv using Submodule.span_induction with
  | mem u hu => exact ⟨0,by simpa using hu⟩
  | zero => exact ⟨0,by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨m,hm⟩ := hu
    obtain ⟨n,hn⟩ := hv
    exact ⟨max m n,by rw [smul_add]; exact M.add_mem (higher e hm (le_max_left _ _)) (higher e hn (le_max_right _ _))⟩
  | smul t v _ hv =>
    obtain ⟨m,hm⟩ := clearScalar e t
    obtain ⟨n,hn⟩ := hv
    refine ⟨m+n,?_⟩
    rw [pow_add,mul_smul,smul_comm (parameter e ^ n),← mul_smul]
    exact sm hm hn

lemma spans {M : Submodule (R e 0) V}
    (h : ∀ v : V, ∃ n : ℕ, parameter e ^ n • v ∈ M) :
    Submodule.span K (M : Set V) = ⊤ := by
  apply top_unique
  intro v _
  obtain ⟨n,hn⟩ := h v
  exact (Submodule.smul_mem_iff _ (pow_ne_zero n (nz e))).mp (Submodule.subset_span hn)

lemma bound {M : Submodule (R e 0) V} (h : Full M) {N : Submodule (R e 0) W}
    (fg : N.FG) (f : W →ₗ[K] V) : ∃ n : ℕ, ∀ w ∈ N, parameter e ^ n • f w ∈ M := by
  obtain ⟨s,hs,rfl⟩ := Submodule.fg_def.mp fg
  choose k hk using fun w => clearVec e h (f w)
  obtain ⟨n,hn⟩ := (hs.image k).exists_le
  refine ⟨n,fun w hw => ?_⟩
  induction hw using Submodule.span_induction with
  | mem w hw => exact higher e (hk w) (hn _ ⟨w,hw,rfl⟩)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,smul_add]; exact M.add_mem hx hy
  | smul c x _ hx =>
    change parameter e ^ n • f ((c : K) • x) ∈ M
    rw [map_smul,smul_comm]
    exact sm c.property hx

lemma fullMap {M : Submodule (R e 0) V} (h : Full M)
    (f : V →ₗ[K] W) (hf : Function.Surjective f) :
    Full (M.map (f.restrictScalars (R e 0))) := by
  refine ⟨h.1.map _,spans e ?_⟩
  intro w
  obtain ⟨v,rfl⟩ := hf w
  obtain ⟨n,hn⟩ := clearVec e h v
  exact ⟨n,_,hn,map_smul f _ _⟩

lemma small (B : GenericConnection) {M : Submodule (R e 0) B.V} (h : Full M)
    (t : K) (ht : t ≠ 0) (u : ℕ → B.V) (hu : AdicCauchy B e u) :
    ∃ v : B.V, ∀ᶠ n in atTop, ∃ w ∈ M, t • w = u n - v := by
  let f := LinearMap.lsmul K B.V t
  have hf : Function.Surjective f := fun v => ⟨t⁻¹ • v, smul_inv_smul₀ ht v⟩
  exact hu _ ((lattice_iff B (R e 0) _).mpr ⟨_,fullMap e h f hf,rfl⟩)

def Diff (D : V →+ V) (t d : K) : Prop := ∀ v : V, D (t • v) = d • v + t • D v

variable {D : V →+ V} {t d s b : K}

lemma Diff.mul (h : Diff D t d) (k : Diff D s b) : Diff D (t*s) (d*s+t*b) := by
  intro v
  rw [mul_smul,h,k,smul_add,add_smul,mul_smul,mul_smul,mul_smul,add_assoc]

lemma Diff.inv (h : Diff D t d) (ht : t ≠ 0) : Diff D t⁻¹ (-(t⁻¹*d*t⁻¹)) := by
  intro v
  have H := h (t⁻¹ • v)
  rw [smul_inv_smul₀ ht] at H
  have J := congrArg (fun w : V => t⁻¹ • w) H
  rw [smul_add,inv_smul_smul₀ ht] at J
  rw [neg_smul,mul_smul,mul_smul,J,neg_add_cancel_left]

lemma diffRing (hc : ∀ c : ℂ, Diff D (algebraMap ℂ K c) 0)
    (hx : ∃ d ∈ R e a, Diff D (parameter e) d) (t : K) (ht : t ∈ R e a) :
    ∃ d ∈ R e a, Diff D t d := by
  have poly (p : ℂ[X]) : ∃ d ∈ R e a, Diff D (aeval (parameter e) p) d := by
    induction p using Polynomial.induction_on with
    | C c => rw [aeval_C]; exact ⟨0,zero_mem _,hc c⟩
    | add p q hp hq =>
      obtain ⟨d,hd,H⟩ := hp
      obtain ⟨b,hb,J⟩ := hq
      refine ⟨d+b,add_mem hd hb,fun v => ?_⟩
      rw [map_add,add_smul,map_add,H,J,add_smul,add_smul]
      abel
    | monomial i c ih =>
      obtain ⟨d,hd,H⟩ := ih
      obtain ⟨b,hb,J⟩ := hx
      rw [pow_succ,← mul_assoc,map_mul,aeval_X]
      exact ⟨_,add_mem (mul_mem hd (xMem e a)) (mul_mem (polyMem e a _) hb),H.mul J⟩
  obtain ⟨p,q,h,rfl⟩ := ht
  obtain ⟨d,hd,H⟩ := poly p
  obtain ⟨b,hb,J⟩ := poly q
  have inv : (aeval (parameter e) q)⁻¹ ∈ R e a := ⟨1,q,h,by simp⟩
  rw [div_eq_mul_inv]
  exact ⟨_,add_mem (mul_mem hd inv) (mul_mem (polyMem e a _)
    (neg_mem (mul_mem (mul_mem inv hb) inv))),H.mul (J.inv (evnz e a h))⟩

def Eu (B : GenericConnection) : B.V →+ B.V := Z • B.nabla

lemma euX (B : GenericConnection) :
    ∃ d ∈ R e 0, Diff (Eu B) (parameter e) (parameter e * d) := by
  have h : Diff (Eu B) Z Z := by
    intro v
    change Z • B.nabla (Z • v) = Z • v + Z • Z • B.nabla v
    rw [B.coordinate,smul_add]
  cases e with
  | zero => exact ⟨1,one_mem _,by rw [mul_one]; exact h⟩
  | infinity =>
    refine ⟨-1,neg_mem (one_mem _),?_⟩
    have k := h.inv (show Z ≠ 0 from RatFunc.X_ne_zero)
    rw [inv_mul_cancel₀ (show Z ≠ 0 from RatFunc.X_ne_zero),one_mul] at k
    rw [mul_neg_one]
    exact k

lemma euReg (B : GenericConnection) (t : K) (ht : t ∈ R e 0) :
    ∃ d ∈ R e 0, Diff (Eu B) t d := by
  obtain ⟨d,hd,H⟩ := euX e B
  apply diffRing e 0 _ ⟨_,mul_mem (xMem e 0) hd,H⟩ t ht
  intro c v
  change Z • B.nabla _ = _ + _ • Z • B.nabla v
  rw [B.constant,zero_smul,zero_add,smul_comm]

lemma euPow (B : GenericConnection) (n : ℕ) :
    ∃ d ∈ R e 0, Diff (Eu B) (parameter e ^ n) (parameter e ^ n * d) := by
  induction n with
  | zero => exact ⟨0,zero_mem _,by intro v; simp⟩
  | succ n ih =>
    obtain ⟨d,hd,H⟩ := ih
    obtain ⟨b,hb,J⟩ := euX e B
    refine ⟨d+b,add_mem hd hb,?_⟩
    rw [pow_succ,show parameter e ^ n * parameter e * (d+b) =
      parameter e ^ n * d * parameter e + parameter e ^ n * (parameter e * b) by ring]
    exact H.mul J

def Stable (B : GenericConnection) (M : Submodule (R e 0) B.V) :=
  ∀ v ∈ M, Eu B v ∈ M

lemma logIff (B : GenericConnection) (M : Submodule (R e 0) B.V) :
    LogLattice B e M ↔ Full M ∧ Stable e B M := by
  have lat : Lattice B (localDVR e) M ↔ Full M := by
    rw [show localDVR e = (R e 0 : Set K) from rfl,lattice_iff]
    constructor
    · rintro ⟨N,h,he⟩
      rwa [show M = N from SetLike.coe_injective he]
    · exact fun h => ⟨_,h,rfl⟩
  unfold LogLattice
  rw [lat]
  apply and_congr_right
  intro _
  cases e with
  | zero => exact Iff.rfl
  | infinity =>
    change (∀ v ∈ M, -(Eu B v) ∈ M) ↔ _
    simp only [Submodule.neg_mem_iff,Stable]

lemma logExists (B : GenericConnection) :
    (∃ L, LogLattice B e L) ↔ ∃ M : Submodule (R e 0) B.V, Full M ∧ Stable e B M := by
  constructor
  · rintro ⟨L,h⟩
    obtain ⟨M,_,rfl⟩ := (lattice_iff B (R e 0) L).mp h.1
    exact ⟨M,(logIff e B M).mp h⟩
  · rintro ⟨M,h⟩
    exact ⟨_,(logIff e B M).mpr h⟩

lemma cSub (B : GenericConnection) {u v : ℕ → B.V}
    (hu : AdicCauchy B e u) (hv : AdicCauchy B e v) :
    AdicCauchy B e (fun n => u n - v n) := by
  intro L h
  obtain ⟨x,hx⟩ := hu L h
  obtain ⟨y,hy⟩ := hv L h
  obtain ⟨M,_,rfl⟩ := (lattice_iff B (R e 0) L).mp h
  refine ⟨x-y,?_⟩
  filter_upwards [hx,hy] with n hn hm
  rw [sub_sub_sub_comm]
  exact M.sub_mem hn hm

lemma cSmul (B : GenericConnection) {u : ℕ → B.V} {f : ℕ → K}
    (hu : AdicCauchy B e u) (hf : IntegralCauchy e f) :
    AdicCauchy B e (fun n => f n • u n) := by
  intro L h
  obtain ⟨x,hx⟩ := hu L h
  obtain ⟨M,hM,rfl⟩ := (lattice_iff B (R e 0) L).mp h
  obtain ⟨k,hk⟩ := clearVec e hM x
  obtain ⟨b,hb⟩ := hf.2 _ (pow_mem (xMem e 0) k) (pow_ne_zero k (nz e))
  refine ⟨b • x,?_⟩
  filter_upwards [hx,hb] with n hn hm
  obtain ⟨c,hc,he⟩ := hm
  rw [show f n • u n - b • x = f n • (u n - x) + (f n - b) • x by
    rw [smul_sub,sub_smul]; abel, he,mul_comm,mul_smul]
  exact M.add_mem (sm (M := M) (hf.1 n) hn) (sm hc hk)

lemma cEuler (B : GenericConnection) {M : Submodule (R e 0) B.V}
    (hM : Full M) (hs : Stable e B M) {u : ℕ → B.V} (hu : AdicCauchy B e u) :
    AdicCauchy B e (fun n => localEuler B e (u n)) := by
  intro L h
  obtain ⟨N,hN,rfl⟩ := (lattice_iff B (R e 0) L).mp h
  obtain ⟨k,hk⟩ := bound e hN hM.1 LinearMap.id
  obtain ⟨x,hx⟩ := small e B hM _ (pow_ne_zero k (nz e)) u hu
  obtain ⟨d,hd,H⟩ := euPow e B k
  refine ⟨localEuler B e x,?_⟩
  filter_upwards [hx] with n hn
  obtain ⟨w,hw,he⟩ := hn
  have hm : Eu B (u n) - Eu B x ∈ N := by
    rw [← map_sub,← he,H,mul_smul,← smul_add]
    exact hk _ (M.add_mem (sm hd hw) (hs _ hw))
  cases e with
  | zero => exact hm
  | infinity =>
    change -(Eu B (u n)) - -(Eu B x) ∈ N
    rw [neg_sub_neg]; simpa only [neg_sub] using N.neg_mem hm


lemma cConst (B : GenericConnection) (v : B.V) : AdicCauchy B e (fun _ => v) := by
  intro L h
  obtain ⟨M,_,rfl⟩ := (lattice_iff B (R e 0) L).mp h
  exact ⟨v,Eventually.of_forall fun _ => by rw [sub_self]; exact M.zero_mem⟩

theorem approximation : Specs.GeoVolumeTwo.RhLattices.approximation := by
  rintro B e F ⟨hc,⟨L,hL,lo⟩,⟨U,hU,up⟩,sub,smul,eu⟩
  obtain ⟨N,hN,rfl⟩ := (lattice_iff B (R e 0) L).mp hL
  obtain ⟨P,hP,rfl⟩ := (lattice_iff B (R e 0) U).mp hU
  have low (v : B.V) (hv : v ∈ N) : (fun _ => v) ∈ F :=
    lo _ (cConst e B v) (Eventually.of_forall fun _ => hv)
  have zero : (fun _ => (0 : B.V)) ∈ F := low _ N.zero_mem
  have neg (u) (hu : u ∈ F) : (fun n => -u n) ∈ F := by
    simpa only [zero_sub] using sub _ zero _ hu
  let M : Submodule (R e 0) B.V := {
    carrier := {v | (fun _ => v) ∈ F}
    zero_mem' := zero
    add_mem' := by
      intro x y hx hy
      change (fun _ => x + y) ∈ F
      simpa only [sub_neg_eq_add] using sub (fun _ => x) hx _ (neg (fun _ => y) hy)
    smul_mem' := by
      intro c x hx
      apply smul (fun _ => (c : K)) _ (fun _ => x) hx
      refine ⟨fun _ => c.property,fun r _ _ => ⟨c,Eventually.of_forall fun _ =>
        ⟨0,(R e 0).zero_mem,by simp⟩⟩⟩ }
  have lower : N ≤ M := fun v hv => low v hv
  have upper : M ≤ P := by
    intro v hv
    exact (up (fun _ => v) hv).exists.choose_spec
  have full : Full M := ⟨hP.1.of_le upper, top_unique (hN.2 ▸
    Submodule.span_mono (show (N : Set B.V) ⊆ M from lower) : (⊤ : Submodule K B.V) ≤ _)⟩
  refine ⟨M,⟨(lattice_iff B (R e 0) _).mpr ⟨M,full,rfl⟩,fun v hv => eu (fun _ => v) hv⟩,?_⟩
  intro u hu
  obtain ⟨v,hv⟩ := hu _ hL
  have diff := lo _ (cSub e B hu (cConst e B v)) hv
  constructor
  · intro h
    have vm : v ∈ M := by
      change (fun _ => v) ∈ F
      simpa only [sub_sub_cancel] using sub u h _ diff
    filter_upwards [hv] with n hn
    simpa using M.add_mem (lower hn) vm
  · intro h
    obtain ⟨n,hn,hm⟩ := (hv.and h).exists
    have vm : v ∈ M := by simpa using M.sub_mem hm (lower hn)
    simpa only [sub_neg_eq_add,sub_add_cancel] using sub _ diff _ (neg (fun _ => v) vm)

theorem completion : Specs.GeoVolumeTwo.RhLattices.completion := by
  intro B e
  constructor
  · intro h
    obtain ⟨M,hM,hs⟩ := (logExists e B).mp h
    have hl := (logIff e B M).mpr ⟨hM,hs⟩
    refine ⟨{u | AdicCauchy B e u ∧ ∀ᶠ n in atTop, u n ∈ M},fun _ h => h.1,
      ⟨M,hl.1,fun _ h k => ⟨h,k⟩⟩,⟨M,hl.1,fun _ h => h.2⟩,?_,?_,?_⟩
    · rintro u ⟨hu,h⟩ v ⟨hv,k⟩
      exact ⟨cSub e B hu hv,(h.and k).mono fun _ hn => M.sub_mem hn.1 hn.2⟩
    · rintro f hf u ⟨hu,h⟩
      exact ⟨cSmul e B hu hf,h.mono fun n hn => sm (hf.1 n) hn⟩
    · rintro u ⟨hu,h⟩
      exact ⟨cEuler e B hM hs hu,h.mono fun _ hn => hl.2 _ hn⟩
  · rintro ⟨F,h⟩
    obtain ⟨L,hL,_⟩ := approximation B e F h
    exact ⟨L,hL⟩

lemma stableSpan (D : V →+ V) (M : Submodule S V) (s : Set V)
    (hd : ∀ t ∈ S, ∃ d ∈ S, Diff D t d) (hs : s ⊆ M)
    (h : ∀ v ∈ s, D v ∈ M) (v : V) (hv : v ∈ Submodule.span S s) : D v ∈ M := by
  induction hv using Submodule.span_induction with
  | mem v hv => exact h v hv
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact M.add_mem hx hy
  | smul c x hx ih =>
    obtain ⟨d,hd,H⟩ := hd _ c.property
    change D ((c : K) • x) ∈ M
    rw [H]
    exact M.add_mem (sm hd (Submodule.span_le.mpr hs hx)) (sm c.property ih)

theorem shrinking : Specs.GeoVolumeTwo.RhLattices.shrinking := by
  intro T a ha
  let S := R .zero a
  let A := (Algebra.adjoin ℂ ({Z,Z⁻¹} : Set K)).toSubring
  have le : A ≤ S := by
    intro t ht
    change t ∈ Algebra.adjoin ℂ ({Z,Z⁻¹} : Set K) at ht
    induction ht using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | h
      · exact xMem .zero a
      · have he : x = Z⁻¹ := h
        exact ⟨1,X,by simpa using ha,by simp [he,parameter]⟩
    | algebraMap c => exact cMem .zero a c
    | add _ _ _ _ h k => exact add_mem h k
    | mul _ _ _ _ h k => exact mul_mem h k
  let M := Submodule.span S T.sections
  obtain ⟨N,hN,eq⟩ := (lattice_iff T.toGenericConnection A T.sections).mp T.bundle
  have full : Full M := by
    constructor
    · obtain ⟨s,hs,h⟩ := Submodule.fg_def.mp hN.1
      have H : M = Submodule.span S s := by
        unfold M
        rw [eq,← h]
        apply le_antisymm
        · apply Submodule.span_le.mpr
          intro v hv
          change v ∈ Submodule.span A s at hv
          induction hv using Submodule.span_induction with
          | mem _ h => exact Submodule.subset_span h
          | zero => exact Submodule.zero_mem _
          | add _ _ _ _ h k => exact Submodule.add_mem _ h k
          | smul c _ _ ih => exact sm (le c.property) ih
        · exact Submodule.span_mono Submodule.subset_span
      rw [H]
      exact Submodule.fg_span hs
    · unfold M
      rw [Submodule.span_span_of_tower,eq,hN.2]
  refine ⟨M,(lattice_iff _ S _).mpr ⟨M,full,rfl⟩,Submodule.subset_span,?_⟩
  intro v hv
  apply sm (M := M) (sub_mem (xMem .zero a) (cMem .zero a a))
  refine stableSpan T.nabla M T.sections ?_ Submodule.subset_span
    (fun w hw => Submodule.subset_span (T.stable w hw)) v hv
  apply diffRing .zero a
  · intro c w
    rw [T.constant,zero_smul,zero_add]
  · exact ⟨1,one_mem _,by intro w; rw [one_smul]; exact T.coordinate w⟩

lemma euMap (A B : GenericConnection) (i : A.V →ₗ[K] B.V)
    (hi : ∀ v, B.nabla (i v) = i (A.nabla v)) (v : A.V) :
    Eu B (i v) = i (Eu A v) := by
  change Z • B.nabla (i v) = i (Z • A.nabla v)
  rw [hi,map_smul]

lemma liftStable (A B D : GenericConnection) (i : A.V →ₗ[K] B.V) (p : B.V →ₗ[K] D.V)
    (hp : Function.Surjective p) (hex : LinearMap.range i = LinearMap.ker p)
    (hi : ∀ v, B.nabla (i v) = i (A.nabla v))
    (hd : ∀ v, D.nabla (p v) = p (B.nabla v))
    (L : Submodule (R e 0) A.V) (Q : Submodule (R e 0) D.V)
    (hL : Full L) (sL : Stable e A L) (hQ : Full Q) (sQ : Stable e D Q) :
    ∃ M : Submodule (R e 0) B.V, Full M ∧ Stable e B M := by
  obtain ⟨j,hj⟩ := LinearMap.exists_rightInverse_of_surjective p
    (LinearMap.range_eq_top.mpr hp)
  have pj (v : D.V) : p (j v) = v := DFunLike.congr_fun hj v
  have lift (v : D.V) : ∃ w : A.V, i w = Eu B (j v) - j (Eu D v) := by
    change _ ∈ LinearMap.range i
    rw [hex,LinearMap.mem_ker,map_sub,← euMap B D p hd,pj,pj,sub_self]
  choose err he using lift
  obtain ⟨s,hs,eq⟩ := Submodule.fg_def.mp hQ.1
  choose k hk using fun v => clearVec e hL (err v)
  obtain ⟨n,hn⟩ := (hs.image k).exists_le
  let t := parameter e ^ n
  have ht : t ≠ 0 := pow_ne_zero n (nz e)
  let f : D.V →ₗ[K] B.V := t • j
  let U := L.map (i.restrictScalars (R e 0))
  let W := Q.map (f.restrictScalars (R e 0))
  let M := U ⊔ W
  have left (x) (hx : x ∈ L) : i x ∈ M :=
    (show U ≤ M from le_sup_left) (show i x ∈ U from ⟨x,hx,rfl⟩)
  have right (x) (hx : x ∈ Q) : f x ∈ M :=
    (show W ≤ M from le_sup_right) (show f x ∈ W from ⟨x,hx,rfl⟩)
  have gen (x) (hx : x ∈ s) : x ∈ Q := eq ▸ Submodule.subset_span hx
  have span : Submodule.span K (M : Set B.V) = ⊤ := by
    let P := Submodule.span K (M : Set B.V)
    have il (x : A.V) : i x ∈ P := by
      obtain ⟨m,hm⟩ := clearVec e hL x
      apply (P.smul_mem_iff (pow_ne_zero m (nz e))).mp
      rw [← map_smul]
      exact Submodule.subset_span (left _ hm)
    have jr (x : D.V) : j x ∈ P := by
      obtain ⟨m,hm⟩ := clearVec e hQ x
      apply (P.smul_mem_iff (pow_ne_zero m (nz e))).mp
      rw [← map_smul]
      apply (P.smul_mem_iff ht).mp
      exact Submodule.subset_span (right _ hm)
    apply top_unique
    intro v _
    have hv : v - j (p v) ∈ LinearMap.range i := by
      rw [hex,LinearMap.mem_ker,map_sub,pj,sub_self]
    obtain ⟨x,hx⟩ := hv
    have H := il x
    rw [hx] at H
    simpa using P.add_mem H (jr (p v))
  refine ⟨M,⟨(hL.1.map _).sup (hQ.1.map _),span⟩,?_⟩
  intro v hv
  obtain ⟨u,⟨x,hx,rfl⟩,w,hw,rfl⟩ := Submodule.mem_sup.mp hv
  rw [map_add]
  apply M.add_mem
  · change Eu B (i x) ∈ M
    rw [euMap A B i hi]
    exact left _ (sL _ hx)
  · have weq : W = Submodule.span (R e 0) (f '' s) := by
      unfold W
      rw [← eq,Submodule.map_span]
      rfl
    change w ∈ W at hw
    rw [weq] at hw
    refine stableSpan (Eu B) M _ (euReg e B) ?_ ?_ w hw
    · rintro _ ⟨x,hx,rfl⟩
      exact right _ (gen x hx)
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨d,hd',H⟩ := euPow e B n
      have h := left _ (higher e (hk x) (hn _ ⟨x,hx,rfl⟩))
      rw [map_smul,he,smul_sub] at h
      have h' : t • Eu B (j x) ∈ M := by
        simpa only [t,sub_add_cancel] using M.add_mem h
          (show t • j (Eu D x) ∈ M from right _ (sQ _ (gen x hx)))
      change Eu B (parameter e ^ n • j x) ∈ M
      rw [H,mul_comm,mul_smul]
      exact M.add_mem (sm hd' (right x (gen x hx))) h'

theorem extension : Specs.GeoVolumeTwo.RhLattices.extension := by
  intro A B D i p inj sur hex hi hd e
  rw [logExists,logExists,logExists]
  constructor
  · rintro ⟨M,hM,hs⟩
    obtain ⟨r,hr⟩ := LinearMap.exists_leftInverse_of_injective i
      (LinearMap.ker_eq_bot.mpr inj)
    let L := M.comap (i.restrictScalars (R e 0))
    have le : L ≤ M.map (r.restrictScalars (R e 0)) := by
      intro x hx
      exact ⟨i x,hx,DFunLike.congr_fun hr x⟩
    refine ⟨⟨L,⟨(hM.1.map _).of_le le,spans e ?_⟩,?_⟩,⟨_,fullMap e hM p sur,?_⟩⟩
    · intro v
      obtain ⟨n,hn⟩ := clearVec e hM (i v)
      exact ⟨n,show i (parameter e ^ n • v) ∈ M by rwa [map_smul]⟩
    · intro v hv
      change i (Eu A v) ∈ M
      rw [← euMap A B i hi]
      exact hs _ hv
    · rintro _ ⟨v,hv,rfl⟩
      exact ⟨_,hs v hv,(euMap B D p hd v).symm⟩
  · rintro ⟨⟨L,hL,sL⟩,⟨Q,hQ,sQ⟩⟩
    exact liftStable e A B D i p sur hex hi hd L Q hL sL hQ sQ

end GeoVolumeTwo.RhLattices
