import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Holo
import Mathlib.Topology.Germ
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.Subring.Basic
noncomputable section
open Filter Topology
namespace FourVolumes.AN05

variable {n : ℕ} {a : Cn n} {f g : Cn n → ℂ}

private def Expands (f : Cn n → ℂ) (a : Cn n) :=
  ∃ r c, HasPolydiscSeries f c a r

private lemma regroup {ι : Type} (p : ι → MultiIndex n) (b : ι → ℂ)
    (z : Cn n) {v : ℂ} (h : HasSum (fun i => b i * multiPow z (p i)) v) :
    HasSum (fun α => (∑' i : {i // p i = α}, b i.val) * multiPow z α) v := by
  have H := (Equiv.sigmaFiberEquiv p).hasSum_iff.mpr h
  apply H.sigma
  intro α
  convert (H.summable.sigma_factor α).hasSum using 1
  rw [← tsum_mul_right]
  apply tsum_congr
  intro i
  change _ = b i.val * multiPow z (p i.val)
  rw [i.property]

private lemma expandOf {ι : Type} (p : ι → MultiIndex n) (b : ι → ℂ)
    (r : Polyradius n)
    (hn : ∀ s : Polyradius n, (∀ j, s.val j < r.val j) →
      Summable (fun i => ‖b i‖ * radiusPow s (p i)))
    (hs : ∀ z ∈ polydisc a r, HasSum (fun i => b i * multiPow (z-a) (p i)) (f z)) :
    Expands f a := by
  refine ⟨r, fun α => ∑' i : {i // p i = α}, b i.val, ?_, fun z hz => regroup p b _ (hs z hz)⟩
  intro s h
  let z : Cn n := fun j => s.val j
  have he (α : MultiIndex n) : ‖multiPow z α‖ = radiusPow s α := by
    simp [multiPow, radiusPow, norm_prod, z, Real.norm_eq_abs, abs_of_pos (s.property _)]
  have H : Summable (fun i => b i * multiPow z (p i)) := by
    apply Summable.of_norm_bounded (hn s h)
    intro i
    simp [he]
  simpa only [norm_mul, he] using (regroup p b z H.hasSum).summable.norm

private lemma expandMono (a : Cn n) (c : ℂ) (α : MultiIndex n) :
    Expands (fun z => c * multiPow (z-a) α) a := by
  apply expandOf (fun _ : Unit => α) (fun _ => c) ⟨fun _ => 1, fun _ => one_pos⟩
  · exact fun _ _ => (hasSum_unique _).summable
  · exact fun z _ => hasSum_unique _

private lemma expandConst (a : Cn n) (c : ℂ) : Expands (fun _ => c) a := by
  simpa [multiPow] using expandMono a c 0

private lemma expandPair (hf : Expands f a) (hg : Expands g a) :
    Expands (fun z => f z + g z) a ∧ Expands (fun z => f z * g z) a := by
  obtain ⟨r,c,hc,H⟩ := hf
  obtain ⟨t,d,hd,K⟩ := hg
  let u : Polyradius n := ⟨fun j => min (r.val j) (t.val j),
    fun j => lt_min (r.property j) (t.property j)⟩
  have L (z) (hz : z ∈ polydisc a u) := H z (fun j => (lt_min_iff.mp (hz j)).1)
  have R (z) (hz : z ∈ polydisc a u) := K z (fun j => (lt_min_iff.mp (hz j)).2)
  have C (s : Polyradius n) (hs : ∀ j, s.val j < u.val j) :=
    hc s (fun j => (lt_min_iff.mp (hs j)).1)
  have D (s : Polyradius n) (hs : ∀ j, s.val j < u.val j) :=
    hd s (fun j => (lt_min_iff.mp (hs j)).2)
  constructor
  · apply expandOf (Sum.elim id id) (Sum.elim c d) u
    · exact fun s hs => Summable.sum _ (C s hs) (D s hs)
    · exact fun z hz => HasSum.sum (L z hz) (R z hz)
  · apply expandOf (fun i : MultiIndex n × MultiIndex n => i.1 + i.2)
      (fun i => c i.1 * d i.2) u
    · intro s hs
      have hp (α : MultiIndex n) : 0 ≤ radiusPow s α :=
        Finset.prod_nonneg fun j _ => pow_nonneg (s.property j).le _
      apply ((C s hs).mul_of_nonneg (D s hs)
        (fun i => mul_nonneg (norm_nonneg _) (hp i))
        (fun i => mul_nonneg (norm_nonneg _) (hp i))).congr
      intro i
      simp only [radiusPow, Pi.add_apply, pow_add, Finset.prod_mul_distrib, norm_mul]
      ac_rfl
    · intro z hz
      apply ((L z hz).mul (R z hz)
        ((L z hz).summable.norm.mul_norm (R z hz).summable.norm).of_norm).congr_fun
      intro i
      simp only [multiPow, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
      ac_rfl

private lemma holoIff {U : Set (Cn n)} (ho : IsOpen U) :
    HolomorphicOn f U ↔ ∀ x ∈ U, Expands f x := by
  constructor
  · intro h x hx
    obtain ⟨r,_,c,hc⟩ := h x hx
    exact ⟨r,c,hc⟩
  intro h x hx
  obtain ⟨r,c,hc,H⟩ := h x hx
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp ho x hx
  refine ⟨⟨fun j => min (r.val j) ε, fun j => lt_min (r.property j) hε⟩, ?_, c,
    fun s hs => hc s (fun j => (lt_min_iff.mp (hs j)).1),
    fun z hz => H z (fun j => (lt_min_iff.mp (hz j)).1)⟩
  intro z hz
  apply he
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  intro j
  rw [dist_eq_norm]
  exact (lt_min_iff.mp (hz j)).2

private lemma expandCoord (a : Cn n) (j : Fin n) : Expands (fun z => z j) a := by
  have H := (expandPair (expandMono a 1 (fun i => if i = j then 1 else 0))
    (expandConst a (a j))).1
  simpa [multiPow, apply_ite (fun k : ℕ => _ ^ k)] using H

/-- Holomorphic representatives in the ambient quotient by eventual equality. -/
def germRing (a : Cn n) : Subring (Germ (𝓝 a) ℂ) where
  carrier := {u | ∃ f : Cn n → ℂ, (∃ U, IsOpen U ∧ a ∈ U ∧ HolomorphicOn f U) ∧
    (f : Germ (𝓝 a) ℂ) = u}
  one_mem' := ⟨fun _ => 1, ⟨Set.univ, isOpen_univ, Set.mem_univ _,
    (holoIff isOpen_univ).2 (fun x _ => expandConst x _)⟩, rfl⟩
  zero_mem' := ⟨fun _ => 0, ⟨Set.univ, isOpen_univ, Set.mem_univ _,
    (holoIff isOpen_univ).2 (fun x _ => expandConst x _)⟩, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f,⟨U,o,h,F⟩,rfl⟩ ⟨g,⟨V,p,k,G⟩,rfl⟩
    exact ⟨fun z => f z + g z, ⟨U ∩ V,o.inter p,⟨h,k⟩,(holoIff (o.inter p)).2
      fun x hx => (expandPair ((holoIff o).1 F x hx.1) ((holoIff p).1 G x hx.2)).1⟩,rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f,⟨U,o,h,F⟩,rfl⟩ ⟨g,⟨V,p,k,G⟩,rfl⟩
    exact ⟨fun z => f z * g z, ⟨U ∩ V,o.inter p,⟨h,k⟩,(holoIff (o.inter p)).2
      fun x hx => (expandPair ((holoIff o).1 F x hx.1) ((holoIff p).1 G x hx.2)).2⟩,rfl⟩
  neg_mem' := by
    rintro _ ⟨f,⟨U,o,h,F⟩,rfl⟩
    refine ⟨fun z => -f z, ⟨U,o,h,(holoIff o).2 fun x hx => ?_⟩,rfl⟩
    simpa using (expandPair (expandConst x (-1)) ((holoIff o).1 F x hx)).2

abbrev Rn (n : ℕ) := ↥(germRing (0 : Cn n))

def germValue (a : Cn n) : germRing a →+* ℂ :=
  Germ.valueRingHom.comp (germRing a).subtype

def coordinateGerm (j : Fin n) : Rn n :=
  ⟨(fun z : Cn n => z j : Germ (𝓝 (0 : Cn n)) ℂ),
    _, ⟨Set.univ,isOpen_univ,Set.mem_univ _,(holoIff isOpen_univ).2
      fun x _ => expandCoord x j⟩, rfl⟩

private def pullGerm {m : ℕ} {b : Cn m} (p : Cn m → Cn n) (hp : Continuous p)
    (e : p b = a) (H : ∀ (x : Cn m) (f : Cn n → ℂ), Expands f (p x) → Expands (f ∘ p) x) :
    germRing a →+* germRing b where
  toFun u := ⟨u.val.compTendsto p (e ▸ hp.tendsto b), by
    obtain ⟨f,⟨U,o,h,F⟩,hu⟩ := u.property
    rw [← hu]
    exact ⟨f ∘ p, ⟨p ⁻¹' U,o.preimage hp,show p b ∈ U from e.symm ▸ h,
      (holoIff (o.preimage hp)).2 fun x hx => H x f ((holoIff o).1 F _ hx)⟩,rfl⟩⟩
  map_zero' := Subtype.ext rfl
  map_one' := Subtype.ext rfl
  map_add' := by
    rintro ⟨_,f,_,rfl⟩ ⟨_,g,_,rfl⟩
    exact Subtype.ext rfl
  map_mul' := by
    rintro ⟨_,f,_,rfl⟩ ⟨_,g,_,rfl⟩
    exact Subtype.ext rfl

/-- Transport from a to b by precomposition with z ↦ z - b + a. -/
def translateGerm (a b : Cn n) : germRing a →+* germRing b :=
  pullGerm (fun z => z - b + a) (by fun_prop) (by simp) (by
    rintro x f ⟨r,c,h,H⟩
    refine ⟨r,c,h,fun z hz => ?_⟩
    have e : z - b + a - (x - b + a) = z - x := by simp
    have k : z - b + a ∈ polydisc (x - b + a) r := by
      intro j
      change ‖(z - b + a - (x - b + a)) j‖ < _
      rw [e]
      exact hz j
    simpa only [e, Function.comp_apply] using H _ k)

/-- Extend a germ independently of the new last variable. -/
def adjoinLast (n : ℕ) : Rn n →+* Rn (n+1) :=
  pullGerm (fun z j => z j.castSucc) (by fun_prop) rfl (by
    rintro x f ⟨r,c,h,H⟩
    let p : MultiIndex n → MultiIndex (n+1) := fun α => Fin.snoc α 0
    let t : Polyradius (n+1) := ⟨Fin.snoc r.val 1, by
      intro i
      induction i using Fin.lastCases with
      | last => simp
      | cast j => simpa using r.property j⟩
    apply expandOf p c t
    · intro s hs
      let u : Polyradius n := ⟨fun j => s.val j.castSucc, fun j => s.property _⟩
      have hu (j : Fin n) : u.val j < r.val j := by
        simpa [u,t] using hs j.castSucc
      apply (h u hu).congr
      intro α
      simp [radiusPow, p, Fin.prod_univ_castSucc, u]
    · intro z hz
      have hz' : (fun j : Fin n => z j.castSucc) ∈
          polydisc (fun j : Fin n => x j.castSucc) r := by
        intro j
        simpa [t] using hz j.castSucc
      apply (H _ hz').congr_fun
      intro α
      simp [multiPow, p, Fin.prod_univ_castSucc])

def evalLast (n : ℕ) : Polynomial (Rn n) →+* Rn (n+1) :=
  Polynomial.eval₂RingHom (adjoinLast n) (coordinateGerm (Fin.last n))

/-- Equality along the last axis is equality of one-variable germs. -/
def RegularInLast (f : Rn (n+1)) (d : ℕ) : Prop :=
  ∃ h : Rn 1, germValue 0 h ≠ 0 ∧
    f.val.compTendsto (fun z : Cn 1 => Fin.snoc (0 : Cn n) (z 0) : Cn 1 → Cn (n+1))
      (by
        have hc : Continuous (fun z : Cn 1 => (Fin.snoc (0 : Cn n) (z 0) : Cn (n+1))) := by
          apply continuous_pi
          intro i
          induction i using Fin.lastCases with
          | last => simp; fun_prop
          | cast j => simp; exact continuous_const
        have he : (Fin.snoc (0 : Cn n) ((0 : Cn 1) 0) : Cn (n+1)) = 0 := by
          ext i
          induction i using Fin.lastCases <;> simp
        simpa only [he] using hc.tendsto 0) =
      (coordinateGerm (0 : Fin 1) ^ d * h : Rn 1).val

def Distinguished (P : Polynomial (Rn n)) (d : ℕ) : Prop :=
  P.Monic ∧ P.natDegree = d ∧ ∀ j < d, germValue 0 (P.coeff j) = 0

namespace Expected

def germRingType := {n : ℕ} → (a : Cn n) → Subring (Germ (𝓝 a) ℂ)
def RnType := ℕ → Type
def germValueType := {n : ℕ} → (a : Cn n) → (germRing a →+* ℂ)
def coordinateGermType := {n : ℕ} → Fin n → Rn n
def translateGermType := {n : ℕ} → (a b : Cn n) → (germRing a →+* germRing b)
def adjoinLastType := (n : ℕ) → (Rn n →+* Rn (n+1))
def evalLastType := (n : ℕ) → (Polynomial (Rn n) →+* Rn (n+1))
def RegularInLastType := {n : ℕ} → Rn (n+1) → ℕ → Prop
def DistinguishedType := {n : ℕ} → Polynomial (Rn n) → ℕ → Prop

end Expected
end FourVolumes.AN05
