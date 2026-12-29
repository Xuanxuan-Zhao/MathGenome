import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.NormalCone
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C02_FINITE_QUOTIENT
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section
open Filter Topology Set
namespace FourVolumes.AN05
namespace Cone

lemma analytic : IsAnalyticSubset univ quadricCone := by
  refine ⟨isOpen_univ, subset_univ _, fun _ _ =>
    ⟨univ,isOpen_univ,mem_univ _,subset_univ _,1,fun _ z => z 0 * z 1 - z 2 ^ 2,
      fun _ => (holomorphicIff isOpen_univ).2 (by fun_prop), ?_⟩⟩
  intro z _
  simp [quadricCone, sub_eq_zero]

lemma smul_mem {v : Cn 3} (hv : v ∈ quadricCone) (t : ℂ) : t • v ∈ quadricCone := by
  change v 0 * v 1 = v 2 ^ 2 at hv
  simp only [quadricCone, mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, mul_pow, ← hv]
  ring

lemma singular : ¬ ∃ k, ReducedRegularAt quadricCone 0 k := by
  rintro ⟨k,h0,U,V,f,g,hU,F,G,m,n,l,_⟩
  have hf := (holomorphicMapIff F.1).mp F |>.differentiableAt (F.1.mem_nhds hU)
  have hV := m (show (0 : Cn 3) ∈ U ∩ quadricCone from ⟨hU,h0⟩)
  have hg := (holomorphicMapIff G.1).mp G |>.differentiableAt (G.1.mem_nhds hV)
  let r := g ∘ f
  let L := fderiv ℂ r 0
  have dr : HasFDerivAt r L 0 := (hg.comp 0 hf).hasFDerivAt
  have dz : r 0 = 0 := l ⟨hU,h0⟩
  have line (v : Cn 3) : HasDerivAt (fun t : ℂ => t • v) v 0 := by
    simpa using (hasDerivAt_id' (0 : ℂ)).smul_const v
  have d (v : Cn 3) : HasDerivAt (fun t : ℂ => r (t • v)) (L v) 0 :=
    (show HasFDerivAt r L ((0 : ℂ) • v) by simpa using dr).comp_hasDerivAt 0 (line v)
  have fix (v : Cn 3) (hv : v ∈ quadricCone) : L v = v := by
    apply (d v).unique
    apply (line v).congr_of_eventuallyEq
    have ht := (line v).continuousAt.tendsto
    simp only [zero_smul] at ht
    exact (ht.eventually (F.1.eventually_mem hU)).mono fun t ht => l ⟨ht,smul_mem hv t⟩
  have into (v : Cn 3) : L v ∈ quadricCone := by
    have cl : IsClosed quadricCone := isClosed_eq (by fun_prop) (by fun_prop)
    apply cl.mem_of_tendsto (d v).tendsto_slope
    have ht := hf.continuousAt.tendsto.comp
      (show Tendsto (fun t : ℂ => t • v) (𝓝[≠] 0) (𝓝 0) by
        simpa using (line v).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [ht.eventually (G.1.eventually_mem hV)] with t ht'
    simp only [slope_def_module,zero_smul,dz,sub_zero]
    exact smul_mem (n ht').2 _
  let a : Cn 3 := ![1,0,0]
  let b : Cn 3 := ![0,1,0]
  have h := into (a+b)
  rw [map_add,fix a (by simp [a,quadricCone]),fix b (by simp [b,quadricCone])] at h
  simp [a,b,quadricCone] at h


lemma regular (p : Cn 3) (hp : p ∈ quadricCone) (hn : p ≠ 0) :
    ReducedRegularAt quadricCone p 2 := by
  change p 0 * p 1 = p 2 ^ 2 at hp
  have h : p 0 ≠ 0 ∨ p 1 ≠ 0 := by
    by_contra! h
    have h2 : p 2 = 0 := by simpa [h.1] using hp.symm
    exact hn (by ext i; fin_cases i <;> simp [h.1,h.2,h2])
  let V : Set (Cn 2) := {w | w 0 ≠ 0}
  have o : IsOpen V := isOpen_ne.preimage (continuous_apply _)
  have D : DifferentiableOn ℂ (fun w : Cn 2 => w 1 ^ 2 / w 0) V :=
    by
      simp only [div_eq_mul_inv]
      have E : DifferentiableOn ℂ (fun w : Cn 2 => w 0) V := by fun_prop
      exact (show DifferentiableOn ℂ (fun w : Cn 2 => w 1 ^ 2) V by fun_prop).mul
        (E.inv (fun w hw => show w 0 ≠ 0 from hw))
  refine ⟨hp,?_⟩
  rcases h with h|h
  · refine ⟨{z | z 0 ≠ 0},V,fun z => ![z 0,z 2],fun w => ![w 0,w 1 ^ 2 / w 0,w 1],
      h,?_,?_,fun _ hz => hz.1,fun w hw => ⟨hw,?_⟩,?_,?_⟩
    · apply (holomorphicMapIff (isOpen_ne.preimage (continuous_apply _))).2
      apply differentiableOn_pi.mpr
      intro i
      fin_cases i <;> simp <;> fun_prop
    · apply (holomorphicMapIff o).2
      apply differentiableOn_pi.mpr
      intro i
      fin_cases i <;> simp <;> first | exact D | fun_prop
    · exact mul_div_cancel₀ _ (show w 0 ≠ 0 from hw)
    · intro z hz
      have e : z 2 ^ 2 / z 0 = z 1 := (div_eq_iff (show z 0 ≠ 0 from hz.1)).mpr
        (by rw [mul_comm]; exact Eq.symm hz.2)
      ext i
      fin_cases i <;> simp [e]
    · intro w _
      ext i
      fin_cases i <;> rfl
  · refine ⟨{z | z 1 ≠ 0},V,fun z => ![z 1,z 2],fun w => ![w 1 ^ 2 / w 0,w 0,w 1],
      h,?_,?_,fun _ hz => hz.1,fun w hw => ⟨hw,?_⟩,?_,?_⟩
    · apply (holomorphicMapIff (isOpen_ne.preimage (continuous_apply _))).2
      apply differentiableOn_pi.mpr
      intro i
      fin_cases i <;> simp <;> fun_prop
    · apply (holomorphicMapIff o).2
      apply differentiableOn_pi.mpr
      intro i
      fin_cases i <;> simp <;> first | exact D | fun_prop
    · exact div_mul_cancel₀ _ (show w 0 ≠ 0 from hw)
    · intro z hz
      have e : z 2 ^ 2 / z 1 = z 0 := (div_eq_iff (show z 1 ≠ 0 from hz.1)).mpr
        (Eq.symm hz.2)
      ext i
      fin_cases i <;> simp [e]
    · intro w _
      ext i
      fin_cases i <;> rfl

def germ (p : Cn 3) : AnalyticSetGerm p :=
  ⟨_,univ,quadricCone,mem_univ _,analytic,rfl⟩

def pull {m n : ℕ} {a : Cn m} {b : Cn n} (g : Cn m → Cn n)
    {V : Set (Cn m)} (G : HolomorphicMapOn g V) (hv : a ∈ V) (e : g a = b) :
    germRing b →+* germRing a :=
  let D := (holomorphicMapIff G.1).mp G
  let t : Tendsto g (𝓝 a) (𝓝 b) := e ▸ (D.continuousOn.continuousAt (G.1.mem_nhds hv)).tendsto
  { toFun := fun u => ⟨u.val.compTendsto g t, by
      obtain ⟨f,⟨W,o,k,F⟩,hu⟩ := u.property
      rw [← hu]
      obtain ⟨A,s,o',h⟩ := mem_nhds_iff.mp
        (inter_mem (G.1.mem_nhds hv) (t (o.mem_nhds k)))
      exact ⟨f ∘ g,⟨A,o',h,(holomorphicIff o').2
        ((powerDifferentiable F).comp (D.mono fun _ hz => (s hz).1) fun _ hz => (s hz).2)⟩,rfl⟩⟩
    map_zero' := Subtype.ext rfl
    map_one' := Subtype.ext rfl
    map_add' := by
      rintro ⟨_,f,_,rfl⟩ ⟨_,h,_,rfl⟩
      exact Subtype.ext rfl
    map_mul' := by
      rintro ⟨_,f,_,rfl⟩ ⟨_,h,_,rfl⟩
      exact Subtype.ext rfl }

lemma chartEquiv {p : Cn 3} (h : ReducedRegularAt quadricCone p 2) :
    Nonempty ((↥(germRing p) ⧸ germVanishingIdeal (germ p)) ≃+* Rn 2) := by
  obtain ⟨hp,U,V,f,g,hU,F,G,m,n,l,r⟩ := h
  have hv := m (show p ∈ U ∩ quadricCone from ⟨hU,hp⟩)
  let φ := pull g G hv (l ⟨hU,hp⟩)
  have ker : germVanishingIdeal (germ p) = RingHom.ker φ := by
    ext u
    rcases u with ⟨_,u,_,rfl⟩
    rw [RingHom.mem_ker,Subtype.ext_iff]
    change (∀ᶠ z in 𝓝 p, z ∈ quadricCone → u z = 0) ↔
      ((u ∘ g : Germ (𝓝 (f p)) ℂ) = ((fun _ : Cn 2 => (0 : ℂ)) : Germ (𝓝 (f p)) ℂ))
    rw [Germ.coe_eq]
    constructor
    · intro hu
      have t := ((holomorphicMapIff G.1).mp G).continuousOn.continuousAt (G.1.mem_nhds hv)
      have e : g (f p) = p := l ⟨hU,hp⟩
      have T : Tendsto g (𝓝 (f p)) (𝓝 p) := by simpa only [e] using t.tendsto
      filter_upwards [T.eventually hu,G.1.eventually_mem hv] with z hz h
      exact hz (n h).2
    · intro hu
      have t := ((holomorphicMapIff F.1).mp F).continuousOn.continuousAt (F.1.mem_nhds hU)
      filter_upwards [t.tendsto.eventually hu,F.1.eventually_mem hU] with z hz h hz'
      change u (g (f z)) = 0 at hz
      rwa [l ⟨h,hz'⟩] at hz
  have sur : Function.Surjective φ := by
    rintro ⟨_,u,hu,rfl⟩
    refine ⟨pull f F hU rfl ⟨_,u,hu,rfl⟩,Subtype.ext ?_⟩
    exact Germ.coe_eq.mpr (show (u ∘ f) ∘ g =ᶠ[𝓝 (f p)] u from
      (G.1.eventually_mem hv).mono fun z hz => congrArg u (r hz))
  let a := f p
  have bij : Function.Bijective (translateGerm a 0) := by
    have inv (x y : Cn 2) : Function.LeftInverse (translateGerm y x) (translateGerm x y) := by
      rintro ⟨_,u,_,rfl⟩
      apply Subtype.ext
      exact Germ.coe_eq.mpr (show (fun z => u (z-x+y-y+x)) =ᶠ[𝓝 x] u from
        Eventually.of_forall fun z => by simp)
    exact ⟨(inv a 0).injective,(inv 0 a).surjective⟩
  rw [ker]
  exact ⟨(RingHom.quotientKerEquivOfSurjective sur).trans (RingEquiv.ofBijective _ bij)⟩

lemma paramHolo : HolomorphicMapOn coneParam univ := by
  apply (holomorphicMapIff isOpen_univ).2
  apply differentiableOn_pi.mpr
  intro i
  fin_cases i <;> simp [coneParam] <;> fun_prop

lemma paramZero : coneParam 0 = 0 := by
  ext i
  fin_cases i <;> simp [coneParam]

lemma paramSurj {z : Cn 3} (hz : z ∈ quadricCone) : ∃ w, coneParam w = z := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (z 0) zero_lt_two
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (z 1) zero_lt_two
  have e : (x*y)^2 = z 2 ^ 2 := by rw [mul_pow,hx,hy]; exact hz
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ e with h|h
  · refine ⟨![x,y],?_⟩
    ext i
    fin_cases i <;> simp [coneParam,hx,hy,h]
  · refine ⟨![-x,y],?_⟩
    ext i
    fin_cases i <;> simp [coneParam,hx,hy,h]

def π₀ := pull coneParam paramHolo (mem_univ _) paramZero

lemma ker : germVanishingIdeal (germ 0) = RingHom.ker π₀ := by
  ext u
  rcases u with ⟨_,u,_,rfl⟩
  rw [RingHom.mem_ker,Subtype.ext_iff]
  change (∀ᶠ z in 𝓝 (0 : Cn 3), z ∈ quadricCone → u z = 0) ↔
      ((u ∘ coneParam : Germ (𝓝 (0 : Cn 2)) ℂ) = ((fun _ : Cn 2 => (0 : ℂ)) : Germ (𝓝 (0 : Cn 2)) ℂ))
  rw [Germ.coe_eq]
  constructor
  · intro hu
    have t : Tendsto coneParam (𝓝 0) (𝓝 0) := by
      simpa only [paramZero] using (((holomorphicMapIff isOpen_univ).mp paramHolo).continuousOn.continuousAt
        (isOpen_univ.mem_nhds (mem_univ (0 : Cn 2)))).tendsto
    filter_upwards [t.eventually hu] with w hw
    exact hw (by simp [quadricCone,coneParam,mul_pow])
  · intro hu
    obtain ⟨ε,he,hs⟩ := Metric.mem_nhds_iff.mp hu
    filter_upwards [Metric.ball_mem_nhds (0 : Cn 3) (pow_pos he 2)] with z hz h
    obtain ⟨w,rfl⟩ := paramSurj h
    apply hs
    rw [Metric.mem_ball,dist_pi_lt_iff he]
    rw [Metric.mem_ball,dist_pi_lt_iff (pow_pos he 2)] at hz
    intro i
    simp only [Pi.zero_apply,dist_zero_right]
    apply lt_of_pow_lt_pow_left₀ 2 he.le
    rw [← norm_pow]
    fin_cases i
    · simpa [coneParam] using hz 0
    · simpa [coneParam] using hz 1

open private regroup from MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Germs

def exponent (α : MultiIndex 2) : MultiIndex 3 :=
  ![α 0 / 2, α 1 / 2, α 0 % 2]

def part (c : MultiIndex 2 → ℂ) (α : MultiIndex 2) : ℂ :=
  if α 0 % 2 = α 1 % 2 then c α else 0

lemma splitPow (a : ℕ) (x : ℂ) : x ^ a = (x ^ 2) ^ (a / 2) * x ^ (a % 2) := by
  rw [← pow_mul,← pow_add,Nat.div_add_mod]

lemma average (c : MultiIndex 2 → ℂ) (w : Cn 2) (α : MultiIndex 2) :
    (c α * multiPow w α + c α * multiPow (-w) α) / 2 =
    part c α * multiPow (coneParam w) (exponent α) := by
  simp only [multiPow,Fin.prod_univ_two,Fin.prod_univ_three,Pi.neg_apply]
  rw [splitPow (α 0) (w 0),splitPow (α 1) (w 1),splitPow (α 0) (-w 0),
    splitPow (α 1) (-w 1)]
  have dich (a : ℕ) : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases dich (α 0) with h|h <;> rcases dich (α 1) with k|k <;>
    simp [h,k,part,coneParam,exponent]
  ring_nf
  simp

def radii (s : Polyradius 2) : Polyradius 3 :=
  ⟨![s.val 0 ^ 2,s.val 1 ^ 2,s.val 0 * s.val 1],by
    have a := s.property 0
    have b := s.property 1
    intro i
    fin_cases i <;> simp <;> positivity⟩

lemma majorant (c : MultiIndex 2 → ℂ) (s : Polyradius 2) (α : MultiIndex 2) :
    ‖part c α‖ * radiusPow (radii s) (exponent α) ≤ ‖c α‖ * radiusPow s α := by
  by_cases h : α 0 % 2 = α 1 % 2
  · simp [radiusPow,radii,exponent,Fin.prod_univ_three,Fin.prod_univ_two,part,h,mul_pow,
      ← pow_mul]
    have eq (x : ℝ) (n : ℕ) : x ^ n = x ^ (2 * (n / 2)) * x ^ (n % 2) := by
      rw [← pow_add,Nat.div_add_mod]
    rw [eq (s.val 0) (α 0),eq (s.val 1) (α 1),h]
    exact le_of_eq (by ring)
  · simp only [part,ite_eq_right h,norm_zero,zero_mul]
    exact mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun j _ => pow_nonneg (s.property j).le _)

lemma descent (u : Rn 2) (hu : coneInvariant u) : ∃ v, π₀ v = u := by
  rcases u with ⟨_,f,⟨U,o,h,F⟩,rfl⟩
  have inv : (fun w => f (-w)) =ᶠ[𝓝 0] f := Germ.coe_eq.mp hu
  obtain ⟨r,_,c,hc,H⟩ := F 0 h
  let s : Polyradius 2 := ⟨fun j => r.val j / 2,fun j => half_pos (r.property j)⟩
  have hs := hc s (fun j => half_lt_self (r.property j))
  let b := part c
  let g := fun z : Cn 3 => ∑' α, b α * multiPow z (exponent α)
  have hg : HasPolydiscSeries g
      (fun β => ∑' i : {i // exponent i = β}, b i.val) 0 (radii s) := by
    apply powerOfSum
    intro z hz
    rw [sub_zero]
    apply regroup exponent b
    apply Summable.hasSum
    apply Summable.of_norm_bounded hs
    intro α
    rw [norm_mul,multiPow,norm_prod]
    apply le_trans _ (majorant c s α)
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro j _
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (by simpa using (hz j).le) _
  refine ⟨⟨_,g,⟨_,GermSeries.discOpen _,GermSeries.discZero _,powerReexpand hg⟩,rfl⟩,
    Subtype.ext (Germ.coe_eq.mpr (show g ∘ coneParam =ᶠ[𝓝 0] f from ?_))⟩
  filter_upwards [inv,(GermSeries.discOpen r).eventually_mem (GermSeries.discZero r)]
    with w hw hr
  have hn : -w ∈ polydisc 0 r := fun j => by simpa using hr j
  have K := ((H w hr).add (H (-w) hn)).div_const 2
  simp only [sub_zero,hw,add_self_div_two] at K
  exact (K.congr_fun (fun α => (average c w α).symm)).tsum_eq

def negation : Rn 2 →+* Rn 2 :=
  pull (fun w : Cn 2 => -w) ((holomorphicMapIff isOpen_univ).2 (by fun_prop))
    (mem_univ _) (neg_zero)

lemma invariant (v : Rn 3) : coneInvariant (π₀ v) := by
  rcases v with ⟨_,f,_,rfl⟩
  refine Germ.coe_eq.mpr (show (fun w => f (coneParam (-w))) =ᶠ[𝓝 0] f ∘ coneParam from ?_)
  exact Eventually.of_forall fun w => congrArg f (show coneParam (-w) = coneParam w by
    ext i
    fin_cases i <;> simp [coneParam])

lemma normalFixed {A B : Type} [CommRing A] [CommRing B] [_root_.IsDomain B]
    [IsIntegrallyClosed B] (φ : A →+* B) (hi : Function.Injective φ)
    (σ : B →+* B) (h : ∀ b, (∃ a, φ a = b) ↔ σ b = b) : IsIntegrallyClosed A := by
  have : _root_.IsDomain A := hi.isDomain φ
  let i := algebraMap B (FractionRing B)
  have ii : Function.Injective i := IsFractionRing.injective _ _
  have j : Function.Injective (i.comp φ) := ii.comp hi
  let ψ : FractionRing A →+* FractionRing B := IsFractionRing.lift j
  have eq (a : A) : ψ (algebraMap A (FractionRing A) a) = i (φ a) :=
    IsFractionRing.lift_algebraMap j a
  apply (isIntegrallyClosed_iff (FractionRing A)).mpr
  intro x hx
  obtain ⟨b,hb⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (IsIntegral.map_of_comp_eq φ ψ (RingHom.ext fun a => (eq a).symm) hx)
  change i b = ψ x at hb
  have fixed (a : A) : σ (φ a) = φ a := (h _).mp ⟨a,rfl⟩
  have sb : σ b = b := by
    obtain ⟨a,d,hd,rfl⟩ := IsFractionRing.div_surjective A x
    have dn : φ d ≠ 0 := (map_ne_zero_iff φ hi).mpr (nonZeroDivisors.ne_zero hd)
    rw [map_div₀,eq,eq] at hb
    have mul : b * φ d = φ a := ii (by
      rw [map_mul]
      exact (eq_div_iff ((map_ne_zero_iff i ii).mpr dn)).mp hb)
    apply mul_right_cancel₀ dn
    rw [mul,← fixed d,← map_mul,mul,fixed]
  obtain ⟨a,ha⟩ := (h b).mpr sb
  exact ⟨a,ψ.injective (by rw [eq,ha,hb])⟩

end Cone

open Cone

theorem coneRegularity_conditional : Expected.coneRegularity :=
  ⟨analytic,singular,regular⟩

theorem coneInvariants_conditional : Expected.coneInvariants := by
  refine ⟨germ 0,rfl,?_⟩
  let φ := Ideal.Quotient.lift (germVanishingIdeal (germ 0)) π₀
    (fun _ h => RingHom.mem_ker.mp (ker.le h))
  refine ⟨φ,RingHom.lift_injective_of_ker_le_ideal _ _ ker.ge,fun _ => rfl,?_⟩
  ext u
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact invariant v
  · intro hu
    obtain ⟨v,rfl⟩ := descent u hu
    exact ⟨Ideal.Quotient.mk _ v,rfl⟩

theorem coneNormal_conditional : Expected.coneNormal := by
  intro p hp
  have := germIntegrallyClosed 2
  by_cases hn : p = 0
  · subst p
    obtain ⟨S,hS,φ,hi,_,hr⟩ := coneInvariants_conditional
    refine ⟨S,hS,hi.isDomain φ,normalFixed φ hi negation ?_⟩
    intro b
    change b ∈ Set.range φ ↔ _
    rw [hr,Subtype.ext_iff]
    rfl
  · obtain ⟨e⟩ := chartEquiv (regular p hp hn)
    exact ⟨germ p,rfl,e.injective.isDomain e,IsIntegrallyClosed.of_equiv e.symm⟩

end FourVolumes.AN05

theorem _root_.«FourVolumes».«AN05».«coneInvariants» : _root_.«FourVolumes».«AN05».«Expected».«coneInvariants» :=
  @_root_.«FourVolumes».«AN05».«coneInvariants_conditional»
theorem _root_.«FourVolumes».«AN05».«coneNormal» : _root_.«FourVolumes».«AN05».«Expected».«coneNormal» :=
  @_root_.«FourVolumes».«AN05».«coneNormal_conditional»
theorem _root_.«FourVolumes».«AN05».«coneRegularity» : _root_.«FourVolumes».«AN05».«Expected».«coneRegularity» :=
  @_root_.«FourVolumes».«AN05».«coneRegularity_conditional»
