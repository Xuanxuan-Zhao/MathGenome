import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BolkerShellLimit
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MatchingPhase
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.KernelLimit
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_04
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MixedCoordinates
import Batteries.Tactic.OpenPrivate

noncomputable section
open Module Topology Filter TopologicalSpace
namespace JointExpansions.AN19.Bolker.DiagonalPsi
open Mixed
open private dimCoord from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MixedCoordinates

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable {n : ℕ}
variable (D : (E (n+n)) ≃L[ℝ] (E n × E n))
  {I J : Submodule ℝ (E (n+n))} (A : (E (n+n)) →L[ℝ] I) (B : (E (n+n)) →L[ℝ] J)

def baseMap : E n →ₗ[ℝ] I where
  toFun x := A (D.symm (x,x))
  map_add' x y := by rw [← Prod.mk_add_mk, map_add, map_add]
  map_smul' c x := by simp [← Prod.smul_mk]

def freqMap (J : Submodule ℝ (E (n+n))) : (E n →L[ℝ] ℝ) →ₗ[ℝ] (J →L[ℝ] ℝ) where
  toFun ξ := (ξ.coprod (-ξ)).comp (D.toContinuousLinearMap.comp J.subtypeL)
  map_add' ξ η := by ext y; simp; ring
  map_smul' c ξ := by ext y; simp; ring


variable {O : Set (Coord I J)} {g : Coord I J → Cot (E (n+n))}

theorem frame (hIJ : IsCompl I J) (ho : IsOpen O) (hne : O.Nonempty)
    (hg : ∀ p ∈ O, g p ∈ diagonal D ∧ project I J A (g p) = p) :
    Function.Bijective (baseMap D A) ∧ Function.Bijective (freqMap D J) := by
  let T := (baseMap D A).prodMap (freqMap D J)
  have hs : O ⊆ (LinearMap.range T : Set (Coord I J)) := by
    intro p hp
    obtain ⟨⟨x,ξ,h⟩,he⟩ := hg p hp
    rw [h] at he
    exact ⟨(x,ξ),he⟩
  have ht : Function.Surjective T := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_nonempty_interior'
    exact hne.mono (ho.interior_eq ▸ interior_mono hs : O ⊆ interior _)
  have hd : finrank ℝ (Cot (E n)) = finrank ℝ (Coord I J) := by
    have e : (E n →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E n →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
    rw [dimCoord hIJ, finrank_prod, ← e.finrank_eq, finrank_linearMap ℝ ℝ]
    simp [E]
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr ht
  refine ⟨⟨fun x y h => congrArg Prod.fst (hi (a₁ := (x,0)) (a₂ := (y,0))
    (Prod.ext h rfl)), ?_⟩, ⟨fun x y h => congrArg Prod.snd
      (hi (a₁ := (0,x)) (a₂ := (0,y)) (Prod.ext rfl h)), ?_⟩⟩
  · intro x
    obtain ⟨u,hu⟩ := ht (x,0)
    exact ⟨u.1, congrArg Prod.fst hu⟩
  · intro ξ
    obtain ⟨u,hu⟩ := ht (0,ξ)
    exact ⟨u.2, congrArg Prod.snd hu⟩


theorem phase_identity (hsum : ∀ z, (A z : (E (n+n))) + (B z : (E (n+n))) = z)
    {s : Coord I J → ℝ} (hs : Set.EqOn s (generating I J B g) O)
    (hg : ∀ p ∈ O, g p ∈ diagonal D ∧ project I J A (g p) = p ∧
      ∀ r : ℝ, 0 < r → s (Reduction.scale p r) = r * s p)
    (p : Coord I J) (hp : p ∈ Reduction.rays O) :
    ∃ ξ : E n →L[ℝ] ℝ, freqMap D J ξ = p.2 ∧
      ∀ z, A z = p.1 → p.2 (B z) + s p = ξ ((D z).1 - (D z).2) := by
  obtain ⟨q,hq,r,hr,rfl⟩ := hp
  obtain ⟨⟨x,ξ,hx⟩,he,hray⟩ := hg q hq
  rw [hx] at he
  have ha : A (D.symm (x,x)) = q.1 := congrArg Prod.fst he
  have hf : freqMap D J ξ = q.2 := congrArg Prod.snd he
  refine ⟨r • ξ, by rw [map_smul, hf]; rfl, ?_⟩
  intro z hz
  change A z = q.1 at hz
  rw [hray r hr, hs hq]
  unfold generating
  rw [hx]
  let f := (ξ.coprod (-ξ)).comp D.toContinuousLinearMap
  have H (w : (E (n+n))) : f (A w) + q.2 (B w) = f w := by
    rw [← hf]
    change f (A w) + f (B w) = f w
    rw [← map_add, hsum]
  have h0 : f (D.symm (x,x)) = 0 := by simp [f]
  have h1 : f z = ξ ((D z).1 - (D z).2) := by simp [f, sub_eq_add_neg]
  have h2 := H (D.symm (x,x))
  have h3 := H z
  rw [ha,h0] at h2
  rw [hz,h1] at h3
  change r * q.2 (B z) + r * -q.2 (B (D.symm (x,x))) = r * ξ ((D z).1 - (D z).2)
  rw [← mul_add]
  congr 1
  linarith

variable {N l : ℕ} {Ω : Set (E (n+n) × E N)} {φ : E (n+n) × E N → ℝ}
  {a : E (n+n) × E N → ℂ} {Γ : Set (Cot (E (n+n)))} {m : ℝ}

/-- On every piece with supported critical points the inverse transform
has exactly the pseudodifferential phase and the required symbol order. -/
theorem reduce_chart (hn : n ≤ l) (hd : Γ ⊆ diagonal D)
    (hf : Composition.NormalForm Ω φ Γ (l-n) a (m+m))
    (hcrit : (criticalSet Ω φ ∩ tsupport a).Nonempty) :
    ∃ (I J : Submodule ℝ (E (n+n))) (A : E (n+n) →L[ℝ] I) (B : E (n+n) →L[ℝ] J)
      (O : Set (Coord I J)) (s : Coord I J → ℝ) (c : Coord I J → ℂ)
      (h : ℕ → Coord I J → ℂ),
      IsCompl I J ∧ (∀ z, (A z : E (n+n)) + (B z : E (n+n)) = z) ∧
      IsOpen O ∧ Function.Bijective (baseMap D A) ∧ Function.Bijective (freqMap D J) ∧
      finrank ℝ J = n ∧
      (∀ u ∈ criticalSet Ω φ ∩ tsupport a,
        project I J A (phaseLift φ u) ∈ Reduction.rays O) ∧
      Reduction.Expansion O (2*m + ((l : ℝ)-n)/2) c h ∧
      Reduction.Inversion φ a O s c ∧
      ∀ z ξ, (A z, freqMap D J ξ) ∈ Reduction.rays O →
        freqMap D J ξ (B z) + s (A z, freqMap D J ξ) = ξ ((D z).1 - (D z).2) := by
  obtain ⟨hl,I,J,A,B,g,O,V,s,c,h,hIJ,hsum,ho,_,hs,_,_,hv,hg,hcov,hex,hinv,_⟩ := hf
  have cover (u) (hu : u ∈ criticalSet Ω φ ∩ tsupport a) :
      ∃ p ∈ O, ∃ r : ℝ, 0 < r ∧ project I J A (phaseLift φ u) = Reduction.scale p r := by
    obtain ⟨r,hr,hrv⟩ := hcov u hu
    have hΓ : phaseLift φ u ∈ Γ := hl.2.1.2.2.1 ▸ Set.mem_image_of_mem _ hu.1
    have hΓr := (hl.2.1.2.2.2.1 _ hΓ).2.1 r hr
    refine ⟨_, (hv _ ⟨hrv,hΓr⟩).1, r⁻¹, inv_pos.mpr hr, Prod.ext rfl ?_⟩
    ext y
    change (phaseLift φ u).2 y = r⁻¹ * (r * (phaseLift φ u).2 y)
    rw [inv_mul_cancel_left₀ hr.ne']
  obtain ⟨u,hu⟩ := hcrit
  obtain ⟨p,hp,_⟩ := cover u hu
  have hdiag := fun q hq => hd (hg q hq).1.2
  obtain ⟨hb,hf⟩ := frame D A hIJ ho ⟨p,hp⟩ (g := g) fun q hq =>
    ⟨hdiag q hq,(hg q hq).2.1⟩
  have hi := (LinearEquiv.ofBijective _ hb).finrank_eq
  have hj : finrank ℝ J = n := by
    have ht := Submodule.finrank_add_eq_of_isCompl hIJ
    rw [← hi, show finrank ℝ (E n) = n by simp [E],
      show finrank ℝ (E (n+n)) = n+n by simp [E]] at ht
    exact Nat.add_left_cancel ht
  have he : phaseOrder (n+n) (finrank ℝ J) (m+m + ↑(l-n)/2) =
      2*m + ((l : ℝ)-n)/2 := by
    rw [hj, phaseOrder, Nat.cast_sub hn, Nat.cast_add]
    ring
  rw [he] at hex
  refine ⟨I,J,A,B,O,s,c,h,hIJ,hsum,ho,hb,hf,hj,cover,hex,hinv,?_⟩
  intro z ξ hz
  obtain ⟨η,hη,hid⟩ := phase_identity D A B hsum hs (fun q hq =>
    ⟨hdiag q hq,(hg q hq).2.1,(hg q hq).2.2.2.1⟩) _ hz
  have : η = ξ := hf.1 hη
  subst η
  exact hid z rfl


open scoped ContDiff

/-- The linear substitution from object coordinates and object frequency
into the mixed chart. -/
def substitution (J : Submodule ℝ (E (n+n))) :
    (E n × E n × E n) →L[ℝ] Coord I J :=
  let X := ContinuousLinearMap.fst ℝ (E n) (E n × E n)
  let Y := ContinuousLinearMap.snd ℝ (E n) (E n × E n)
  let z := X.prod ((ContinuousLinearMap.fst ℝ (E n) (E n)).comp Y)
  let ξ := (ContinuousLinearMap.snd ℝ (E n) (E n)).comp Y
  (A.comp (D.symm.toContinuousLinearMap.comp z)).prod
    ((freqMap D J).toContinuousLinearMap.comp
      ((InnerProductSpace.toDual ℝ (E n)).toContinuousLinearEquiv.toContinuousLinearMap.comp ξ))

theorem substitution_scale (w : E n × E n × E n) (r : ℝ) :
    substitution D A J (w.1,w.2.1,r • w.2.2) =
      Reduction.scale (substitution D A J w) r := by
  refine Prod.ext rfl ?_
  change freqMap D J (InnerProductSpace.toDual ℝ (E n) (r • w.2.2)) =
    r • freqMap D J (InnerProductSpace.toDual ℝ (E n) w.2.2)
  rw [map_smul,map_smul]

private theorem jet_linear {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {U : Set Y}, IsOpen U → ∀ {f : Y → ℂ}, ContDiffOn ℝ ∞ f U →
      ∀ x, T x ∈ U → Localization.jetNorm j (f ∘ T) x ≤ Localization.jetNorm j f (T x) * B := by
  refine ⟨‖T‖ ^ j, by positivity, ?_⟩
  intro U ho f hf w hw
  have ht := ho.preimage T.continuous
  have eq := T.iteratedFDerivWithin_comp_right hf ho.uniqueDiffOn ht.uniqueDiffOn
    hw (i := j) (by simp)
  rw [iteratedFDerivWithin_of_isOpen j ht (show w ∈ T ⁻¹' U from hw),
      iteratedFDerivWithin_of_isOpen j ho hw] at eq
  unfold Localization.jetNorm
  rw [eq]
  apply le_trans (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _)
  simp

/-- Rescaled derivative estimates of all orders on compact subsets of
the pulled back chart, before multiplying by any angular partition. -/
theorem expansion_pullback {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : X →L[ℝ] Coord I J) {c : Coord I J → ℂ} {h : ℕ → Coord I J → ℂ}
    (ho : IsOpen O) (he : Reduction.Expansion O m c h)
    {K : Set X} (hk : IsCompact K) (hs : Set.MapsTo T K O) (k j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ w ∈ K,
      Localization.jetNorm j (fun x => c (Reduction.scale (T x) R) -
        ∑ i ∈ Finset.range k, (R ^ (m - i) : ℝ) • h i (T x)) w ≤ C * R ^ (m - k) := by
  obtain ⟨C,hC,hb⟩ := he.2.2 (T '' K) (Set.mapsTo_iff_image_subset.mp hs)
    (hk.image T.continuous) k j
  obtain ⟨b,hb₀,hjet⟩ := jet_linear (X := X) (Y := Coord I J) T j
  refine ⟨C * b, by positivity, ?_⟩
  intro R hR w hw
  let f := fun x => c (Reduction.scale x R) -
    ∑ i ∈ Finset.range k, (R ^ (m - i) : ℝ) • h i x
  have hf : ContDiffOn ℝ ∞ f O := by
    refine ContDiffOn.sub (he.1.comp (g := c) (f := fun x => Reduction.scale x R)
      (by unfold Reduction.scale; fun_prop) (fun x hx => ⟨x,hx,R,by linarith,rfl⟩)) ?_
    refine ContDiffOn.sum fun i _ => (contDiffOn_const (c := (R ^ (m - i) : ℝ))).smul ((he.2.1 i).1.mono ?_)
    intro x hx
    exact ⟨x,hx,1,one_pos,by simp [Reduction.scale]⟩
  refine (hjet ho hf w (hs hw)).trans ?_
  rw [mul_right_comm C]
  exact mul_le_mul_of_nonneg_right (hb R hR (T w) ⟨w,hw,rfl⟩) hb₀

section FourierAssembly
open MeasureTheory KernelLimit CompactSymbolTransform AmplitudeReduction
open private add_symbol from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.AmplitudeClassical
open private cutTest cutTest_pairing cutTest_int from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_04

variable {U : Opens (E n)} {p q : Amplitude n} {K L : Kernel U}

theorem amp_add (hp : IsAmplitude U m p) (hq : IsAmplitude U m q) :
    IsAmplitude U m (p+q) := by
  refine ⟨U.isOpen,hp.2.1.add hq.2.1,?_⟩
  intro X hx cx Y hy cy α γ β
  obtain ⟨C,hC,hp'⟩ := hp.2.2 X hx cx Y hy cy α γ β
  obtain ⟨B,hB,hq'⟩ := hq.2.2 X hx cx Y hy cy α γ β
  refine ⟨C+B,add_nonneg hC hB,fun x h y k ξ => ?_⟩
  rw [add_partials U.isOpen hp.2.1 hq.2.1 _ (show (x,y,ξ) ∈ _ from
    ⟨hx h,hy k,trivial⟩),Pi.add_apply,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hp' x h y k ξ) (hq' x h y k ξ))

theorem kernel_add (hp : IsAmplitude U m p) (hq : IsAmplitude U m q)
    (hK : IsAmplitudeKernel p K) (hL : IsAmplitudeKernel q L) :
    IsAmplitudeKernel (p+q) (K+L) := by
  intro χ hχ v
  apply ((hK χ hχ v).add (hL χ hχ v)).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have a := cutTest_int hp v hχ (ne_of_gt hε)
  have b := cutTest_int hq v hχ (ne_of_gt hε)
  have e : cutTest (p+q) v χ ε = cutTest p v χ ε + cutTest q v χ ε := by
    funext w
    simp only [cutTest,tested,Pi.add_apply,add_mul,mul_add]
  rw [cutTest_pairing v a, cutTest_pairing v b, cutTest_pairing v
    (cutTest_int (amp_add hp hq) v hχ (ne_of_gt hε)), e]
  simp only [Pi.add_apply, integral_add a b, mul_add]

theorem compact_frequency (U : Opens (E n)) (m : ℝ) (hp : ContDiff ℝ ∞ p)
    {S : Set (E n)} (hc : IsCompact S) (hs : ∀ z, z.2.2 ∉ S → p z = 0) :
    IsAmplitude U m p := by
  refine ⟨U.isOpen,hp.contDiffOn,?_⟩
  intro X _ hX Y _ hY α γ β
  let s := m - (∑ i, β i : ℕ)
  have bound (ds : List (E n × E n × E n)) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ X, ∀ y ∈ Y, ∀ ξ,
        ‖partials ds p (x,y,ξ)‖ ≤ C * rho ξ ^ s := by
    have hpart := contDiffOn_univ.mp (smooth_partials isOpen_univ hp.contDiffOn ds)
    have weight : Continuous (fun z : E n × E n × E n => rho z.2.2 ^ s) := by
      apply Continuous.rpow_const _ (fun z => Or.inl (rho_pos _).ne')
      unfold rho
      fun_prop
    obtain ⟨C,hC⟩ := (hX.prod (hY.prod hc)).exists_bound_of_continuousOn
      (hpart.continuous.norm.div weight (fun _ => (Real.rpow_pos_of_pos (rho_pos _) s).ne')).continuousOn
    refine ⟨max 0 C,le_max_left _ _,?_⟩
    intro x hx y hy ξ
    have pos := Real.rpow_pos_of_pos (rho_pos ξ) s
    by_cases hξ : ξ ∈ S
    · exact (div_le_iff₀ pos).mp ((le_abs_self _).trans
        ((hC (x,y,ξ) ⟨hx,hy,hξ⟩).trans (le_max_right _ _)))
    have he : p =ᶠ[𝓝 (x,y,ξ)] 0 := by
      have ht : Continuous (fun z : E n × E n × E n => z.2.2) := by fun_prop
      filter_upwards [(hc.isClosed.isOpen_compl.preimage ht).mem_nhds
        (show (x,y,ξ) ∈ _ from hξ)] with w hw
      exact hs w hw
    rw [zero_partials he,norm_zero]
    exact mul_nonneg (le_max_left _ _) pos.le
  exact bound _

/-- Absorb a smooth remainder into the exact amplitude by cancelling the
oscillatory factor against its inverse on a fixed compact frequency ball. -/
theorem smooth_amplitude (m : ℝ) {k : E n × E n → ℂ} (hk : ContDiff ℝ ∞ k)
    (hK : ∀ v, K v = kernelPairing k v) :
    ∃ p, IsAmplitude U m p ∧ IsAmplitudeKernel p K := by
  let b : ContDiffBump (0 : E n) := ⟨1,2,one_pos,one_lt_two⟩
  let f : E n → ℂ := fun ξ => ↑(b.normed volume ξ)
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp b.contDiff_normed
  have hc : HasCompactSupport f :=
    b.hasCompactSupport_normed.comp_left (g := Complex.ofReal) (by simp)
  have hi : (∫ ξ, f ξ) = 1 := by
    unfold f
    rw [integral_complex_ofReal,b.integral_normed,Complex.ofReal_one]
  let p : Amplitude n := fun z => Complex.exp (-(Complex.I * (dot (z.1-z.2.1) z.2.2 : ℂ))) *
    (coeff n)⁻¹ * f z.2.2 * k (z.1,z.2.1)
  have hp : IsAmplitude U m p := by
    apply compact_frequency U m _ (show IsCompact (tsupport f) from hc)
    · intro z hz
      simp [p,image_eq_zero_of_notMem_tsupport hz]
    · have hd : ContDiff ℝ ∞ (fun z : E n × E n × E n =>
          (dot (z.1-z.2.1) z.2.2 : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (f := fun z : E n × E n × E n =>
          inner ℝ (z.1-z.2.1) z.2.2) (by apply ContDiff.inner ℝ <;> fun_prop)
      unfold p
      fun_prop
  refine ⟨p,hp,?_⟩
  intro χ hχ v
  have eq : (fun ξ => ∫ z, tested p v ξ z) =
      fun ξ => (coeff n)⁻¹ * f ξ * kernelPairing k v := by
    funext ξ
    unfold kernelPairing euclideanVolume
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    simp only [tested,p,wave,Complex.exp_neg]
    field_simp
  have ht : Integrable (fun ξ => ∫ z, tested p v ξ z) := by
    rw [eq]
    exact ((hf.continuous.integrable_of_hasCompactSupport hc).const_mul _).mul_const _
  have hl := convergence_of_tested hp v hχ ht
  have hn : coeff n ≠ 0 := by
    unfold coeff
    exact inv_ne_zero (pow_ne_zero _ (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)))
  rw [eq, integral_mul_const,integral_const_mul,hi,mul_one,
    mul_inv_cancel_left₀ hn,← hK] at hl
  exact hl

theorem classical_add {a b : Sym n} (ha : ClassicalSymbol Set.univ m a)
    (hb : ClassicalSymbol Set.univ m b) : ClassicalSymbol Set.univ m (a+b) := by
  obtain ⟨χ,f,hf⟩ := ha
  obtain ⟨ψ,g,hg⟩ := hb
  have hg' := C01_01.change_cutoff hg hf.2.1
  refine ⟨χ,f+g,add_symbol hf.1 hg'.1,hf.2.1,?_,?_⟩
  · intro j
    refine ⟨?_, (hf.2.2.1 j).2.add (hg'.2.2.1 j).2⟩
    intro x hx ξ hξ r hr
    simp only [Pi.add_apply,(hf.2.2.1 j).1 x hx ξ hξ r hr,
      (hg'.2.2.1 j).1 x hx ξ hξ r hr,smul_add]
  · intro k hk
    have eq : remainderSym (a+b) χ (f+g) k = remainderSym a χ f k + remainderSym b χ g k := by
      funext z
      simp only [remainderSym, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      ring
    rw [eq]
    exact add_symbol (hf.2.2.2 k hk) (hg'.2.2.2 k hk)

theorem classical_zero (n : ℕ) (m : ℝ) : ClassicalSymbol Set.univ m (0 : Sym n) := by
  obtain ⟨χ,hχ⟩ := exists_cutoff n
  have hc : SymbolCutoff (fun ξ => 1 - χ ξ) := by
    refine ⟨contDiff_const.sub hχ.1, hχ.2.2.mono (fun ξ h => by simp [h]),?_⟩
    obtain ⟨R,hR⟩ := hχ.2.1.isCompact.isBounded.exists_norm_le
    refine ⟨R,fun ξ hξ => ?_⟩
    have h : ξ ∉ tsupport χ := fun h => (hR ξ h).not_gt hξ
    simp [image_eq_zero_of_notMem_tsupport h]
  have hz : Smoothing Set.univ (0 : Sym n) := by
    change Smoothing Set.univ (fun _ : E n × E n => (0 : ℂ))
    simpa using (C01_01.cutoff_smoothing (a := (0 : Sym n)) isOpen_univ
      contDiffOn_const hc hc)
  refine ⟨_,fun _ => 0,hz m,hc,?_,?_⟩
  · intro j
    exact ⟨fun _ _ _ _ _ _ => by simp,contDiffOn_const⟩
  · intro k _
    have he : remainderSym (0 : Sym n) (fun ξ => 1 - χ ξ) (fun _ => 0) k = 0 := by
      funext z
      simp [remainderSym]
    rw [he]
    exact hz _

theorem classical_restrict {a : Sym n} (ha : ClassicalSymbol Set.univ m a)
    (U : Opens (E n)) : ClassicalSymbol U m a := by
  have restrict {s : ℝ} {b : Sym n} (hb : IsSymbol Set.univ s b) : IsSymbol U s b :=
    ⟨U.isOpen,hb.2.1.mono (Set.prod_mono (Set.subset_univ _) (Set.Subset.refl _)),
      fun X _ => hb.2.2 X (Set.subset_univ _)⟩
  obtain ⟨χ,f,hf⟩ := ha
  exact ⟨χ,f,restrict hf.1,hf.2.1,fun j => ⟨fun x _ => (hf.2.2.1 j).1 x trivial,
    (hf.2.2.1 j).2.mono (Set.prod_mono (Set.subset_univ _) (Set.Subset.refl _))⟩,
    fun j hj => restrict (hf.2.2.2 j hj)⟩

/-- A left quantization plus a smooth term, stated on tests so individual
oscillatory summands need no separately constructed continuity witness. -/
def Represented (U : Opens (E n)) (m : ℝ) (F : KernelTest U → ℂ) : Prop :=
  ∃ (a : Sym n) (A : Kernel U) (k : E n × E n → ℂ), ClassicalSymbol Set.univ m a ∧
    IsAmplitudeKernel (KernelLimit.left a) A ∧ ContDiff ℝ ∞ k ∧
    ∀ v, F v = A v + kernelPairing k v

theorem Represented.smooth {k : E n × E n → ℂ} (hk : ContDiff ℝ ∞ k) :
    Represented U m (kernelPairing k) := by
  refine ⟨0,0,k,classical_zero n m,?_,hk,by simp⟩
  intro χ _ v
  simp [kernelPairing, cutoffKernel, inverseFourier, KernelLimit.left]

theorem left_amp {a : Sym n} (ha : ClassicalSymbol Set.univ m a) (U : Opens (E n)) :
    IsAmplitude U m (KernelLimit.left a) := by
  obtain ⟨_,_,h⟩ := classical_restrict ha U
  exact leftAmplitude (U := U) h.1

theorem Represented.add {F G : KernelTest U → ℂ} (hf : Represented U m F)
    (hg : Represented U m G) : Represented U m (F+G) := by
  obtain ⟨a,A,k,ha,hA,hk,ef⟩ := hf
  obtain ⟨b,B,t,hb,hB,ht,eg⟩ := hg
  refine ⟨a+b,A+B,k+t,classical_add ha hb,
    kernel_add (left_amp ha U) (left_amp hb U) hA hB,hk.add ht,?_⟩
  intro v
  have hi (f : E n × E n → ℂ) (h : ContDiff ℝ ∞ f) :
      Integrable (fun z => f z * v z) :=
    (h.continuous.mul v.contDiff.continuous).integrable_of_hasCompactSupport
      v.hasCompactSupport.mul_left
  simp only [Pi.add_apply,ef,eg,add_apply,kernelPairing,add_mul]
  erw [integral_add (hi k hk) (hi t ht)]
  exact add_add_add_comm _ _ _ _

theorem Represented.sum {ι : Type} (s : Finset ι) (F : ι → KernelTest U → ℂ)
    (h : ∀ i ∈ s, Represented U m (F i)) : Represented U m (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : kernelPairing (U := U) 0 = 0 := by ext; simp [kernelPairing]
    rw [Finset.sum_empty, ← e]
    exact .smooth contDiff_const
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Represented.classicalPsi (h : Represented U m K) : IsClassicalPsi m K := by
  obtain ⟨a,A,k,ha,hA,hk,e⟩ := h
  have hs : ∀ v, (K-A) v = kernelPairing k v := by
    intro v
    rw [sub_apply,e]
    abel
  obtain ⟨q,hq,hq'⟩ := smooth_amplitude m hk hs
  have hp := left_amp ha U
  have he := kernel_add hp hq hA hq'
  rw [add_sub_cancel] at he
  obtain ⟨r,hr,hr',_⟩ := regular (amp_add hp hq) he
  have self : KernelRestriction K K := ⟨le_rfl,fun _ => rfl⟩
  refine ⟨⟨⟨r,hr,hr'⟩,fun x hx => ⟨U,hx,K,self,_,amp_add hp hq,he⟩⟩,?_⟩
  intro x hx
  have hu := classical_restrict ha U
  refine ⟨U,hx,a,⟨K,self,?_,A,hA,k,hk.contDiffOn,hs⟩,hu⟩
  obtain ⟨_,_,hc⟩ := hu
  exact hc.1

/-- Fourier transform of a kernel test in the displacement from its first argument. -/
def displacement (v : KernelTest U) (x ξ : E n) :=
  fourier (fun z => v (x,x+z)) ξ

def footprint (v : KernelTest U) : Set (E n) := Prod.fst '' tsupport v

theorem footprint_compact (v : KernelTest U) : IsCompact (footprint v) :=
  v.hasCompactSupport.isCompact.image continuous_fst

theorem displacement_out (v : KernelTest U) {x : E n} (h : x ∉ footprint v) (ξ) :
    displacement v x ξ = 0 := by
  have e (y : E n) : v (x,y) = 0 := by
    by_contra hv
    exact h ⟨(x,y),subset_tsupport v hv,rfl⟩
  simp [displacement,fourier,e]

/-- Uniform rapid decay in the displacement frequency, including at
base points on the boundary of the test support. -/
theorem displacement_bounds (v : KernelTest U) (d : ℝ) :
    Continuous (Function.uncurry (displacement v)) ∧
    ∃ B : E n → ℝ, Integrable B ∧ ∀ x ξ,
      rho ξ ^ d * ‖displacement v x ξ‖ ≤ B ξ := by
  obtain ⟨χ,hχ⟩ := exists_cutoff n
  let p : Amplitude n := fun z => v (z.1,z.2.1) * χ z.2.2
  let Y := Prod.snd '' tsupport v
  have cy : IsCompact Y := v.hasCompactSupport.isCompact.image continuous_snd
  have cx := footprint_compact v
  have hp : Supported (footprint v) Y 0 p := by
    refine ⟨compact_frequency ⊤ 0 ?_ (show IsCompact (tsupport χ) from hχ.2.1) ?_,?_⟩
    · have hv := v.contDiff
      have hh := hχ.1
      unfold p
      fun_prop
    · intro z hz
      simp [p,image_eq_zero_of_notMem_tsupport hz]
    · intro x y ξ h
      have hm := subset_tsupport v (show v (x,y) ≠ 0 from left_ne_zero_of_mul h)
      exact ⟨⟨(x,y),hm,rfl⟩,⟨(x,y),hm,rfl⟩⟩
  have he (x ξ) : transform p ξ (x,0) = displacement v x ξ := by
    simp [transform,displacement,p,hχ.2.2.self_of_nhds]
  constructor
  · have ht := (transform_cont cx cy hp).comp (show Continuous
        (fun z : E n × E n => (z.2,z.1,(0 : E n))) by fun_prop)
    exact ht.congr fun z => he _ _
  obtain ⟨k,hk⟩ := exists_nat_gt (d + (finrank ℝ (E n) : ℝ))
  obtain ⟨N,C,hC,h⟩ := decay (m := 0) cx cy 0 0 k
  obtain ⟨M,hM,hp'⟩ := finite_control cx cy hp N
  refine ⟨fun ξ => C * M * rho ξ ^ (d + -(k : ℝ)),
    (rho_int (n := n) (s := d + -(k : ℝ)) (by linarith)).const_mul _,?_⟩
  intro x ξ
  have hb := h hp hM hp' x ξ 0
  have hc : coords (0 : MI n) = [] := by simp [coords]
  have hu : ‖displacement v x ξ‖ ≤ C * M * rho ξ ^ (-(k : ℝ)) := by
    simpa [mixed,hc,partials,Bookkeeping.degree,he] using hb
  dsimp only
  rw [Real.rpow_add (rho_pos ξ)]
  exact (mul_le_mul_of_nonneg_left hu (Real.rpow_pos_of_pos (rho_pos ξ) d).le).trans_eq (by ring)

theorem displacement_integrable (v : KernelTest U) (x : E n) :
    Integrable (displacement v x) := by
  obtain ⟨hc,B,hi,h⟩ := displacement_bounds v 0
  have ht : Continuous (displacement v x) :=
    hc.comp (show Continuous (fun ξ : E n => (x,ξ)) by fun_prop)
  exact hi.mono' ht.aestronglyMeasurable (.of_forall fun ξ => by simpa using h x ξ)

theorem displacement_inv (v : KernelTest U) (x y : E n) :
    v (x,y) = coeff n * ∫ ξ, wave (y-x) ξ * displacement v x ξ := by
  let f : E n → ℂ := fun z => v (x,x+z)
  have hc : Continuous f := v.contDiff.continuous.comp (by fun_prop :
    Continuous (fun z : E n => (x,x+z)))
  have hs : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact
      (v.hasCompactSupport.isCompact.image (show Continuous
        (fun z : E n × E n => z.2 - z.1) by fun_prop))
    intro z hz
    exact ⟨(x,x+z),subset_tsupport v (show v (x,x+z) ≠ 0 from hz),by simp⟩
  have h := ((FourierScale.l1 f (hc.integrable_of_hasCompactSupport hs)).2.2.2
    (displacement_integrable v x)).2 (y-x) hc.continuousAt
  rw [show f (y-x) = v (x,y) by simp [f]] at h
  exact h


def spectralTest (a : Sym n) (v : KernelTest U) (w : E n × E n) :=
  a w * displacement v w.1 w.2

theorem spectral_majorant (v : KernelTest U) (d C : ℝ) (hc : 0 ≤ C) :
    ∃ B : E n × E n → ℝ, Integrable B ∧ ∀ a : Sym n,
      (∀ x ∈ footprint v, ∀ ξ, ‖a (x,ξ)‖ ≤ C * rho ξ ^ d) →
      ∀ w, ‖spectralTest a v w‖ ≤ B w := by
  obtain ⟨_,b,hi,hb⟩ := displacement_bounds v d
  have hs := footprint_compact v
  have ht : Integrable ((footprint v).indicator (fun _ => C)) :=
    (integrable_indicator_iff hs.measurableSet).mpr (integrableOn_const hs.measure_ne_top)
  refine ⟨_,ht.mul_prod hi,?_⟩
  rintro a ha ⟨x,ξ⟩
  change ‖a (x,ξ) * displacement v x ξ‖ ≤ (footprint v).indicator (fun _ => C) x * b ξ
  by_cases hx : x ∈ footprint v
  · rw [Set.indicator_of_mem hx,norm_mul]
    refine (mul_le_mul_of_nonneg_right (ha x hx ξ) (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb x ξ) hc
  · simp [Set.indicator_of_notMem hx,displacement_out v hx]

theorem spectral_continuous (v : KernelTest U) {a : Sym n} (ha : Continuous a) :
    Continuous (spectralTest a v) :=
  ha.mul (displacement_bounds v 0).1

theorem spectral_left {a : Sym n} (ha : ClassicalSymbol Set.univ m a)
    (hK : IsAmplitudeKernel (KernelLimit.left a) K) (v : KernelTest U) :
    K v = coeff n * ∫ w, spectralTest a v w := by
  have hp := left_amp ha U
  have he (ξ : E n) :
      (∫ z, tested (KernelLimit.left a) v ξ z) = ∫ x, spectralTest a v (x,ξ) := by
    erw [integral_prod _ (tested_int hp.2.1 v ξ)]
    apply integral_congr_ae
    filter_upwards with x
    rw [← integral_add_left_eq_self (fun y => tested (KernelLimit.left a) v ξ (x,y)) x]
    unfold spectralTest displacement fourier euclideanVolume
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    simp only [tested,KernelLimit.left,wave,dot,show x-(x+z) = -z by abel,
      inner_neg_left,Complex.ofReal_neg,mul_neg,neg_mul]
    ring
  obtain ⟨χ,hχ⟩ := exists_cutoff n
  obtain ⟨_,_,hs,_,_⟩ := ha
  obtain ⟨C,hC,hb⟩ := hs.2.2 (footprint v) (Set.subset_univ _) (footprint_compact v) 0 0
  obtain ⟨B,hi,hm⟩ := spectral_majorant v m C hC
  have hcont : Continuous a := by simpa using hs.2.1.continuousOn
  have ht : Integrable (spectralTest a v) := by
    refine hi.mono' (spectral_continuous v hcont).aestronglyMeasurable
      (.of_forall (hm a ?_))
    intro x hx ξ
    have hc : coords (0 : MI n) = [] := by simp [coords]
    simpa [mixed,hc,partials] using hb x hx ξ
  have htest : Integrable (fun ξ => ∫ z, tested (KernelLimit.left a) v ξ z) := by
    simp_rw [he]
    exact ht.integral_prod_right
  have hl := tendsto_nhds_unique (hK χ hχ v) (convergence_of_tested hp v hχ htest)
  simp_rw [he] at hl
  erw [integral_prod_symm _ ht]
  exact hl

theorem spectral_regular {k : E n × E n → ℂ} (hk : Continuous k) (hs : HasCompactSupport k)
    (v : KernelTest U) (hi : Integrable (spectralTest (partialTransform k) v)) :
    kernelPairing k v = coeff n * ∫ w, spectralTest (partialTransform k) v w := by
  have hv : Integrable (fun z => k z * v z) :=
    (hk.mul v.contDiff.continuous).integrable_of_hasCompactSupport v.hasCompactSupport.mul_left
  unfold kernelPairing euclideanVolume
  erw [integral_prod _ hv,integral_prod _ hi,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  let g := fun y : E n => k (x,y)
  have hg : Continuous g := hk.comp (show Continuous (fun y : E n => (x,y)) by fun_prop)
  have hg' : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact (hs.isCompact.image continuous_snd)
    intro y hy
    exact ⟨(x,y),subset_tsupport k hy,rfl⟩
  let f := fun (y ξ : E n) => g y * (wave (y-x) ξ * displacement v x ξ)
  have hw : Continuous (fun z : E n × E n => wave (z.1-x) z.2) :=
    wave_cont.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)
  have hd : Continuous (displacement v x) :=
    (displacement_bounds v 0).1.comp (show Continuous (fun ξ : E n => (x,ξ)) by fun_prop)
  have hf : Integrable (Function.uncurry f) := by
    refine ((hg.integrable_of_hasCompactSupport hg').norm.mul_prod
      (displacement_integrable v x).norm).mono'
      ((hg.comp continuous_fst).mul (hw.mul (hd.comp continuous_snd))).aestronglyMeasurable ?_
    filter_upwards with z
    simp [Function.uncurry,f,norm_wave]
  calc
    _ = coeff n * ∫ y, ∫ ξ, f y ξ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      unfold f g
      rw [integral_const_mul,displacement_inv v x y]
      ring
    _ = _ := by
      rw [integral_integral_swap hf]
      congr 1
      apply integral_congr_ae
      filter_upwards with ξ
      unfold spectralTest partialTransform
      rw [← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with y
      unfold f g
      unfold wave
      ring

theorem partial_continuous {k : E n × E n → ℂ} (hk : Continuous k) (hs : HasCompactSupport k) :
    Continuous (partialTransform k) := by
  let f (w : E n × E n) (y : E n) := wave (y-w.1) w.2 * k (w.1,y)
  have hf : Continuous f.uncurry := by
    apply Continuous.mul
    · apply wave_cont.comp (f := fun t : (E n × E n) × E n => (t.2-t.1.1,t.1.2))
      fun_prop
    · apply hk.comp (f := fun t : (E n × E n) × E n => (t.1.1,t.2))
      fun_prop
  apply continuousOn_univ.mp
  apply continuousOn_integral_of_compact_support (μ := volume) (f := f)
    (hs.isCompact.image continuous_snd) hf.continuousOn
  intro w y _ hy
  exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport
    (fun h => hy ⟨(w.1,y),h,rfl⟩))

/-- A polynomial growth bound for the regularized transforms suffices for
the distributional limit. No uniform bounds on their derivatives are needed. -/
theorem transform_limit {k : ℝ → E n × E n → ℂ} {a : Sym n}
    (hk : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Continuous (k ε) ∧ HasCompactSupport (k ε))
    (hb : ∀ X : Set (E n), IsCompact X → ∃ C d : ℝ, 0 ≤ C ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ X, ∀ ξ, ‖partialTransform (k ε) (x,ξ)‖ ≤ C * rho ξ ^ d)
    (hl : ∀ w, Tendsto (fun ε => partialTransform (k ε) w) (𝓝[>] 0) (𝓝 (a w)))
    (ha : ClassicalSymbol Set.univ m a) (hK : IsAmplitudeKernel (KernelLimit.left a) K)
    (v : KernelTest U) :
    Tendsto (fun ε => kernelPairing (k ε) v) (𝓝[>] 0) (𝓝 (K v)) := by
  obtain ⟨C,d,hC,h⟩ := hb _ (footprint_compact v)
  obtain ⟨B,hi,hm⟩ := spectral_majorant v d C hC
  have hc := hk.mono fun ε he => spectral_continuous v (partial_continuous he.1 he.2)
  have ht : Tendsto (fun ε => ∫ w, spectralTest (partialTransform (k ε)) v w)
      (𝓝[>] 0) (𝓝 (∫ w, spectralTest a v w)) := by
    apply tendsto_integral_filter_of_dominated_convergence B
      (hc.mono fun ε he => he.aestronglyMeasurable)
      (h.mono fun ε he => .of_forall (hm _ he)) hi
    exact .of_forall fun w => (hl w).mul_const _
  rw [spectral_left ha hK v]
  apply (ht.const_mul _).congr'
  filter_upwards [hk,hc,h] with ε he he' hε
  exact (spectral_regular he.1 he.2 v
    (hi.mono' he'.aestronglyMeasurable (.of_forall (hm _ hε)))).symm

section Assembly
variable {N l : ℕ}
  {S : Set ((E n × E n) × E N)} {φ : (E n × E n) × E N → ℝ}
  {a : (E n × E n) × E N → ℂ}
  {Γ : Set (Cot (E (n+n)))} {D : E (n+n) ≃L[ℝ] (E n × E n)}


theorem finite_cutoff
    (hf : Composition.NormalForm (liftBase D ⁻¹' S) (φ ∘ liftBase D) Γ (l-n)
      (a ∘ liftBase D) (m+m))
    (hz : ∀ᶠ t in 𝓝 (0 : E N), ∀ z, a (z,t) = 0)
    {τ : E N → ℂ} (hτ : FrequencyCutoff τ) {ε : ℝ} (hε : ε ≠ 0) :
    Continuous (phaseCutoffKernel φ a τ ε) ∧ HasCompactSupport (phaseCutoffKernel φ a τ ε) := by
  have hp := hf.1.2.1.1
  obtain ⟨T,ht,hts,ha⟩ := hf.1.2.2.2.1
  let G := fun q : (E n × E n) × E N => (D.symm q.1,q.2)
  have hg : Continuous G := by unfold G; fun_prop
  have e (q) : liftBase D (G q) = q := by simp [liftBase,G]
  have hc : Continuous (a ∘ liftBase D) := by
    simpa using hf.1.2.2.1.1.1.continuousOn
  have hmem (q : (E n × E n) × E N) (h : q ∈ tsupport a) :
      G q ∈ liftBase D ⁻¹' S ∧ D.symm q.1 ∈ Prod.fst '' T := by
    have hq : q.2 ≠ 0 := by
      intro h0
      refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) h
      have hu : Tendsto Prod.snd (𝓝 q) (𝓝 (0 : E N)) := h0 ▸ continuousAt_snd
      filter_upwards [hu.eventually hz] with w hw
      exact hw w.1
    have hG : G q ∈ tsupport (a ∘ liftBase D) := by
      apply image_closure_subset_closure_image hg |>.trans
        (closure_mono (show G '' Function.support a ⊆ Function.support (a ∘ liftBase D) from ?_))
        (Set.mem_image_of_mem _ h)
      rintro _ ⟨w,hw,rfl⟩
      simpa [Function.mem_support,e] using hw
    have hr := ha (G q) hG hq
    refine ⟨?_,_,hr,rfl⟩
    have hh := (hp.1.2 _ (hts hr)).2 ‖q.2‖ (norm_pos_iff.mpr hq)
    change ((G q).1,‖q.2‖ • ‖q.2‖⁻¹ • q.2) ∈ _ at hh
    rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr hq)] at hh
    exact hh
  let f := fun (z : E n × E n) (t : E N) =>
    Complex.exp (Complex.I * (φ (z,t) : ℂ)) * (a (z,t) * τ (ε • t))
  have hcont : Continuous f.uncurry := by
    apply continuous_iff_continuousAt.mpr
    intro q
    by_cases h : q ∈ tsupport a
    · have hh : ContinuousAt φ q := by
        have hi := (hp.2.1.continuousOn.continuousAt
          (hp.1.1.mem_nhds (hmem q h).1)).comp (x := q) hg.continuousAt
        simpa only [Function.comp_def,e] using hi
      have hA : Continuous a := by simpa only [Function.comp_def,e] using hc.comp hg
      have ht' := hτ.1.continuous
      unfold Function.uncurry f
      fun_prop
    · apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport a).isOpen_compl.mem_nhds h] with w hw
      simp [Function.uncurry,f,image_eq_zero_of_notMem_tsupport hw]
  constructor
  · apply continuous_const.mul
    apply continuousOn_univ.mp
    have hsup : HasCompactSupport (fun t : E N => τ (ε • t)) :=
      hτ.2.1.comp_homeomorph (Homeomorph.smulOfNeZero ε hε)
    apply continuousOn_integral_of_compact_support (μ := volume) (f := f)
      hsup.isCompact hcont.continuousOn
    intro z t _ h
    have h0 : τ (ε • t) = 0 := image_eq_zero_of_notMem_tsupport (f := fun t => τ (ε • t)) h
    simp [f,h0]
  · apply HasCompactSupport.of_support_subset_isCompact ((ht.image continuous_fst).image D.continuous)
    intro z hz'
    by_contra h
    have he (t : E N) : a (z,t) = 0 := by
      by_contra ne
      exact h ⟨D.symm z,(hmem _ (subset_tsupport a ne)).2,D.apply_symm_apply _⟩
    exact hz' (by simp [phaseCutoffKernel,he])


theorem represented_limit {r : ℕ} {k : Fin r → ℝ → E n × E n → ℂ}
    {f : E n × E n → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : ∀ i, ∀ᶠ ε in 𝓝[>] (0 : ℝ), Continuous (k i ε) ∧ HasCompactSupport (k i ε))
    (h : ∀ i, PartialExpansion m (k i))
    (hl : ∀ v : KernelTest U, Tendsto (fun ε => ∫ z, (f z + ∑ i, k i ε z) * v z)
      (𝓝[>] 0) (𝓝 (K v))) : Represented U m K := by
  have piece (i : Fin r) : ∃ F : KernelTest U → ℂ, Represented U m F ∧
      ∀ v, Tendsto (fun ε => kernelPairing (k i ε) v) (𝓝[>] 0) (𝓝 (F v)) := by
    obtain ⟨hb,a,ha,ht⟩ := h i
    obtain ⟨A,hA,_⟩ := distributionLimit (U := U) (left_amp ha U)
    exact ⟨A,⟨a,A,0,ha,hA,contDiff_const,by simp [kernelPairing]⟩,
      transform_limit (hc i) hb ht ha hA⟩
  choose F hF hlim using piece
  have eq : ⇑K = kernelPairing f + ∑ i, F i := by
    funext v
    simp only [Pi.add_apply,Finset.sum_apply]
    apply tendsto_nhds_unique (hl v)
    have hs := tendsto_finsetSum Finset.univ (fun i _ => hlim i v)
    apply (hs.const_add (kernelPairing f v)).congr'
    filter_upwards [eventually_all.mpr hc] with ε hε
    have hi (g : E n × E n → ℂ) (hg : Continuous g) :
        Integrable (fun z => g z * v z) :=
      (hg.mul v.contDiff.continuous).integrable_of_hasCompactSupport v.hasCompactSupport.mul_left
    have ht := fun i (_ : i ∈ Finset.univ) => hi (k i ε) (hε i).1
    simp only [add_mul,Finset.sum_mul]
    rw [integral_add (hi _ hf.continuous) (integrable_finsetSum _ ht),integral_finsetSum _ ht]
    rfl
  rw [eq]
  exact (Represented.smooth hf).add (Represented.sum _ _ fun i _ => hF i)

open Matching in
theorem represented_split (red : SinglePhase) {M : ℕ} {Y : Opens (E l)}
    {P : FioLimits.Patch U Y N} {Q : FioLimits.Patch Y U M}
    {L : Coordinates N M l} {b : E l} {W : Set (Point n n N M l)}
    {Λ : Set (Cot (E n × E n))} (hn : n ≤ l) (hp : P.order = m) (hq : Q.order = m)
    (hs : Composition.Split P Q L b W (l-n) Λ K)
    (hd : Λ ⊆ {q | ∃ (x : E n) (ξ : E n →L[ℝ] ℝ), q = ((x,x),ξ.coprod (-ξ))}) :
    Represented U (2*m + ((l : ℝ)-n)/2) K := by
  obtain ⟨D,hD,r,ψ,χ,f,hχ,hf,_,hpieces,hl⟩ := hs
  let R := (fun p : Cot (E n × E n) => (D.symm p.1,p.2.comp D.toContinuousLinearMap)) '' Λ
  have hR : R ⊆ diagonal D := by
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨x,ξ,rfl⟩ := hd hp
    exact ⟨x,ξ,rfl⟩
  let g := combined L b P.φ Q.φ
  let a := fun i => Composition.product P Q L b χ (ψ i)
  have hform (i : Fin r) : Composition.NormalForm (liftBase D ⁻¹' W) (g ∘ liftBase D)
      R (l-n) (a i ∘ liftBase D) (m+m) := by
    have ht := (hpieces i).2
    rw [hp,hq] at ht
    exact ht
  have hz (i : Fin r) : ∀ᶠ t in 𝓝 (0 : E (N+M+l)), ∀ z, a i (z,t) = 0 := by
    filter_upwards [hχ.2.1] with t ht
    intro z
    simp [a,Composition.product,ht]
  obtain ⟨τ,hτ⟩ := exists_cutoff (N+M+l)
  apply represented_limit (k := fun i => phaseCutoffKernel g (a i) τ) hf _ _ (hl τ hτ)
  · intro i
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact finite_cutoff (φ := g) (a := a i) (S := W) (hform i) (hz i) hτ (ne_of_gt hε)
  · exact fun i => red (φ := g) (a := a i) (S := W) hn hD hR (hform i) (hz i) τ hτ

theorem assemble (red : SinglePhase) : Expected.of_splits := by
  intro n l r X Y N M P Q m L b S Λ A hn hp hq _ hs hd
  apply Represented.classicalPsi
  have e : ⇑(∑ i, ∑ j, A i j) = ∑ i, ∑ j, ⇑(A i j) := by
    funext v
    simp only [sum_apply,Finset.sum_apply]
  rw [e]
  exact Represented.sum _ _ fun i _ => Represented.sum _ _ fun j _ =>
    represented_split red hn (hp i) (hq j) (hs i j) (hd i j)
end Assembly
end FourierAssembly

section Stationary
open private euler liftDiff fiberDim tangent_retract mappedDim from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MixedCoordinates

variable {e : ℕ}

def secondLeg (D : E (n+n) ≃L[ℝ] E n × E n) : E n →L[ℝ] E (n+n) :=
  D.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ _ _)

def stationaryParam (D : E (n+n) ≃L[ℝ] E n × E n) : Cot (E (n+n)) →L[ℝ] Cot (E n) :=
  let u := ContinuousLinearMap.fst ℝ (E (n+n)) (E (n+n) →L[ℝ] ℝ)
  let v := ContinuousLinearMap.snd ℝ (E (n+n)) (E (n+n) →L[ℝ] ℝ)
  ((ContinuousLinearMap.fst ℝ _ _).comp (D.toContinuousLinearMap.comp u)).prod
    (-(((secondLeg D).precomp ℝ).comp v))

def diagonalLift (D : E (n+n) ≃L[ℝ] E n × E n) : Cot (E n) →L[ℝ] Cot (E (n+n)) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => (D.symm (p.1,p.1),(p.2.coprod (-p.2)).comp D.toContinuousLinearMap)
    map_add' := by
      intro p q
      refine Prod.ext ?_ ?_
      · exact map_add D.symm (p.1,p.1) (q.1,q.1)
      · ext x
        simp
        ring
    map_smul' := by
      intro r p
      refine Prod.ext ?_ ?_
      · exact map_smul D.symm r (p.1,p.1)
      · ext x
        simp
        ring }

theorem stationary_inverse {q : Cot (E (n+n))} (hq : q ∈ diagonal D) :
    diagonalLift D (stationaryParam D q) = q := by
  obtain ⟨x,ξ,rfl⟩ := hq
  have h : stationaryParam D (D.symm (x,x),(ξ.coprod (-ξ)).comp D.toContinuousLinearMap) =
      (x,ξ) := by
    refine Prod.ext ?_ ?_
    · change (D (D.symm (x,x))).1 = x
      simp
    · ext y
      change -(ξ.coprod (-ξ)) (D (D.symm (0,y))) = ξ y
      simp
  rw [h]
  rfl

/-- The equation for the second base variable and the original frequency
equations, differentiated with the first base variable fixed. -/
def stationaryHessian (D : E (n+n) ≃L[ℝ] E n × E n)
    (φ : E (n+n) × E N → ℝ) (q : E (n+n) × E N) :=
  let v := (secondLeg D).toLinearMap.prodMap (LinearMap.id : E N →ₗ[ℝ] E N)
  let L := (fderiv ℝ (phaseLift φ) q).toLinearMap
  let P := (stationaryParam D).toLinearMap.comp L
  (((LinearMap.snd ℝ (E n) (E n →L[ℝ] ℝ)).comp P).prod (phaseThetaDifferential φ q)).comp v

theorem stationary_kernel (hd : Γ ⊆ diagonal D) (h : IsCleanPhase Ω φ e Γ)
    {q} (hq : q ∈ criticalSet Ω φ) :
    (LinearMap.ker (stationaryHessian D φ q)).map
      ((secondLeg D).toLinearMap.prodMap (LinearMap.id : E N →ₗ[ℝ] E N)) =
      fiberTangent φ q := by
  let L := fderiv ℝ (phaseLift φ) q
  let v := (secondLeg D).toLinearMap.prodMap (LinearMap.id : E N →ₗ[ℝ] E N)
  have dl := (liftDiff h.1 hq.1).1
  have base (w : E (n+n) × E N) : (L w).1 = w.1 :=
    DFunLike.congr_fun (dl.hasFDerivAt.fst.unique hasFDerivAt_fst) w
  ext w
  constructor
  · rintro ⟨u,hu,rfl⟩
    change ((stationaryParam D (L (v u))).2,phaseThetaDifferential φ q (v u)) = 0 at hu
    have ht : phaseThetaDifferential φ q (v u) = 0 := congrArg Prod.snd hu
    refine ⟨ht,?_⟩
    have he : stationaryParam D (L (v u)) = 0 := by
      refine Prod.ext ?_ (congrArg Prod.fst hu)
      change (D (L (v u)).1).1 = 0
      rw [base]
      change (D (D.symm (0,u.1))).1 = 0
      simp
    have hr := tangent_retract (Z := Cot (E (n+n))) (Y := Cot (E n))
      (m := stationaryParam D) (g := diagonalLift D) (h.2.2.2.2 q hq).2.2.1
      (diagonalLift D).differentiableAt (.of_forall fun y hy => stationary_inverse D (hd hy))
      (L (v u)) ⟨⟨v u,ht⟩,rfl⟩
    rw [he,map_zero] at hr
    exact hr.symm
  · intro hw
    have hl : L w = 0 := hw.2
    have hb : w.1 = 0 := (base w).symm.trans (congrArg Prod.fst hl)
    have hv : v (0,w.2) = w := Prod.ext ((map_zero (secondLeg D)).trans hb.symm) rfl
    refine ⟨(0,w.2),?_,hv⟩
    change ((stationaryParam D (L (v (0,w.2)))).2,phaseThetaDifferential φ q (v (0,w.2))) = 0
    rw [hv,hl,map_zero,show phaseThetaDifferential φ q w = 0 from hw.1]
    rfl

theorem stationary_rank (hd : Γ ⊆ diagonal D) (h : IsCleanPhase Ω φ e Γ)
    {q} (hq : q ∈ criticalSet Ω φ) :
    finrank ℝ (LinearMap.range (stationaryHessian D φ q)) = N+n-e := by
  have hi : Function.Injective ((secondLeg D).toLinearMap.prodMap
      (LinearMap.id : E N →ₗ[ℝ] E N)) := by
    intro x y he
    have hh : D.symm (0,x.1) = D.symm (0,y.1) := congrArg Prod.fst he
    exact Prod.ext (congrArg Prod.snd (D.symm.injective hh)) (congrArg (fun t : E (n+n) × E N => t.2) he)
  have hk := fiberDim h hq
  rw [← stationary_kernel D hd h hq, mappedDim _ _ hi] at hk
  have he := (stationaryHessian D φ q).finrank_range_add_finrank_ker
  rw [hk,finrank_prod,show finrank ℝ (E n) = n by simp [E],
    show finrank ℝ (E N) = N by simp [E]] at he
  omega


def pack (n N : ℕ) :
    ((E n × E N) →L[ℝ] ℝ) →L[ℝ] ((E n →L[ℝ] ℝ) × (Fin N → ℝ)) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun f => (-f.comp (ContinuousLinearMap.inl ℝ _ _),
      fun j => f (0,EuclideanSpace.single j 1))
    map_add' := by
      intro f g
      refine Prod.ext ?_ rfl
      ext y
      simp [add_comm]
    map_smul' := by
      intro r f
      refine Prod.ext ?_ rfl
      ext y
      simp }

theorem pack_injective : Function.Injective (pack n N) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  have h1 (y : E n) : f (y,0) = 0 := by
    have h : -f (y,0) = 0 := DFunLike.congr_fun (congrArg Prod.fst hf) y
    exact neg_eq_zero.mp h
  have h2 (i : Fin N) : f (0,EuclideanSpace.single i 1) = 0 :=
    congrFun (congrArg Prod.snd hf) i
  apply ContinuousLinearMap.ext
  rintro ⟨y,t⟩
  have hs : (y,t) = ((y,0) : E n × E N) +
      ∑ i, t i • ((0 : E n), EuclideanSpace.single i 1) := by
    ext i <;> simp [Prod.fst_sum,Prod.snd_sum,Pi.single_apply]
  rw [hs,map_add,map_sum,h1]
  simp only [map_smul,h2,smul_zero,Finset.sum_const_zero,add_zero,zero_apply]


def varyY (D : E (n+n) ≃L[ℝ] E n × E n) (N : ℕ) :=
  (secondLeg D).prodMap (ContinuousLinearMap.id ℝ (E N))

theorem embedY_deriv (x : E n) (w : E n × E N) :
    HasFDerivAt (embedY D x) (varyY D N) w := by
  exact (D.symm.hasFDerivAt.comp w
    ((hasFDerivAt_const x w).prodMk hasFDerivAt_fst)).prodMk hasFDerivAt_snd


variable {x : E n} {ξ : E n →L[ℝ] ℝ} {w : E n × E N}

theorem joint_deriv (h : IsPhase Ω φ) (hw : embedY D x w ∈ Ω) (ξ : E n →L[ℝ] ℝ) :
    pack n N (fderiv ℝ (jointPhase D φ x ξ) w) =
      ((stationaryParam D (phaseLift φ (embedY D x w))).2 - ξ,
        fun j => phasePartial φ j (embedY D x w)) := by
  let q := embedY D x w
  have df := ((h.2.1.contDiffAt (h.1.1.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
  have dz := (hasFDerivAt_id (𝕜 := ℝ) q.1).prodMk (hasFDerivAt_const q.2 q.1)
  have hz : (phaseLift φ q).2 = (fderiv ℝ φ q).comp (ContinuousLinearMap.inl ℝ _ _) :=
    (df.comp q.1 dz).fderiv
  have ht := (df.comp w (embedY_deriv D x w)).add
    (ξ.hasFDerivAt.comp w ((hasFDerivAt_fst (𝕜 := ℝ) (p := w)).sub_const x))
  unfold jointPhase
  erw [ht.fderiv]
  refine Prod.ext ?_ ?_
  · ext y
    change -(fderiv ℝ φ q (secondLeg D y,0) + ξ y) =
      -(phaseLift φ q).2 (secondLeg D y) - ξ y
    rw [hz]
    simp [sub_eq_add_neg,add_comm]
  · funext j
    change fderiv ℝ φ q (secondLeg D 0,EuclideanSpace.single j 1) + ξ 0 =
      fderiv ℝ φ q (0,EuclideanSpace.single j 1)
    simp


theorem joint_critical (hd : Γ ⊆ diagonal D) (h : IsCleanPhase Ω φ e Γ)
    (hw : embedY D x w ∈ Ω) (hstat : fderiv ℝ (jointPhase D φ x ξ) w = 0) :
    embedY D x w ∈ criticalSet Ω φ ∧ w.1 = x ∧
    phaseLift φ (embedY D x w) = diagonalLift D (x,ξ) ∧
    ξ ≠ 0 ∧ jointPhase D φ x ξ w = 0 := by
  let q := embedY D x w
  have hp := joint_deriv D h.1 hw ξ
  rw [hstat,map_zero] at hp
  have hc : q ∈ criticalSet Ω φ := ⟨hw,fun j => (congrFun (congrArg Prod.snd hp) j).symm⟩
  have hq : phaseLift φ q ∈ Γ := h.2.2.1 ▸ Set.mem_image_of_mem _ hc
  have he := stationary_inverse D (hd hq)
  have ht : stationaryParam D (phaseLift φ q) = (x,ξ) := by
    refine Prod.ext ?_ (sub_eq_zero.mp (congrArg Prod.fst hp.symm))
    change (D (D.symm (x,w.1))).1 = x
    simp
  rw [ht] at he
  have hy : w.1 = x := congrArg Prod.snd (D.symm.injective
    (show D.symm (x,w.1) = D.symm (x,x) from congrArg Prod.fst he.symm))
  refine ⟨hc,hy,he.symm,?_,?_⟩
  · intro hξ
    apply (h.2.2.2.1 _ hq).1
    rw [← he,hξ]
    ext z
    change ((0 : E n →L[ℝ] ℝ).coprod (-0)) (D z) = 0
    simp
  · change φ q + ξ (w.1-x) = 0
    rw [euler h.1 hc,hy,sub_self,map_zero,add_zero]

theorem joint_hessian (h : IsPhase Ω φ) (hw : embedY D x w ∈ Ω) (ξ : E n →L[ℝ] ℝ) :
    (pack n N).toLinearMap.comp
      (fderiv ℝ (fderiv ℝ (jointPhase D φ x ξ)) w).toLinearMap =
      stationaryHessian D φ (embedY D x w) := by
  let Q := embedY (N := N) D x
  let f := jointPhase D φ x ξ
  have dQ := embedY_deriv D x w
  obtain ⟨dl,dt⟩ := liftDiff h hw
  have dg := ((stationaryParam D).hasFDerivAt.comp w
    (dl.hasFDerivAt.comp w dQ)).snd.sub_const ξ
  have dh := dg.prodMk (dt.hasFDerivAt.comp w dQ)
  have dc : ContDiffAt ℝ ∞ f w := by
    have d : ContDiffAt ℝ ∞ Q w := by unfold Q embedY; fun_prop
    have dφ : ContDiffAt ℝ ∞ φ (Q w) := h.2.1.contDiffAt (h.1.1.mem_nhds hw)
    exact (dφ.comp w d).add (ξ.contDiff.contDiffAt.comp w (contDiffAt_fst.sub contDiffAt_const))
  have df := (dc.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have eq := (pack n N).hasFDerivAt.comp w df.hasFDerivAt
  have hm : pack n N ∘ fderiv ℝ f =ᶠ[𝓝 w] fun t =>
      ((stationaryParam D (phaseLift φ (Q t))).2 - ξ,fun j => phasePartial φ j (Q t)) := by
    filter_upwards [dQ.continuousAt.eventually (h.1.1.eventually_mem hw)] with t ht
    exact joint_deriv D h ht ξ
  exact congrArg ContinuousLinearMap.toLinearMap (eq.unique (dh.congr_of_eventuallyEq hm))

theorem joint_rank (hd : Γ ⊆ diagonal D) (h : IsCleanPhase Ω φ e Γ)
    (hw : embedY D x w ∈ Ω) (hstat : fderiv ℝ (jointPhase D φ x ξ) w = 0) :
    finrank ℝ (LinearMap.range
      (fderiv ℝ (fderiv ℝ (jointPhase D φ x ξ)) w).toLinearMap) = N+n-e := by
  have ht := stationary_rank D hd h (joint_critical D hd h hw hstat).1
  rw [← joint_hessian D h.1 hw ξ,LinearMap.range_comp,
    mappedDim _ _ (show Function.Injective (pack n N).toLinearMap from pack_injective)] at ht
  exact ht

open MeasureTheory in
theorem partial_formula (ψ : (E n × E n) × E N → ℝ) (b : (E n × E n) × E N → ℂ)
    (τ : E N → ℂ) (ε : ℝ) (x η : E n) :
    partialTransform (phaseCutoffKernel ψ b τ ε) (x,η) =
      phaseFactor (n+n) N * ∫ y, ∫ t, Complex.exp (Complex.I *
        (jointPhase D (ψ ∘ liftBase D) x (InnerProductSpace.toDual ℝ (E n) η) (y,t) : ℂ)) *
          (b ((x,y),t) * τ (ε • t)) := by
  unfold partialTransform phaseCutoffKernel
  rw [finrank_prod, show finrank ℝ (E n) = n by simp [E], ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  unfold euclideanVolume
  rw [mul_left_comm, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  simp only [jointPhase, Function.comp_apply,liftBase,embedY,D.apply_symm_apply,
    InnerProductSpace.toDual_apply_apply,dot,real_inner_comm η (y-x),
    Complex.ofReal_add,mul_add,Complex.exp_add]
  ring

/-- Uniform nonstationarity in the two regions where the original
frequency scale and the object frequency are not comparable. -/
theorem noncomparable (hd : Γ ⊆ diagonal D) (h : IsCleanPhase Ω φ e Γ)
    {T : Set (E (n+n) × E N)} (ht : IsCompact T) (hs : T ⊆ Ω) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ x w, embedY D x w ∈ T →
      ∀ ξ : E n →L[ℝ] ℝ,
      (‖ξ‖ ≤ δ → δ ≤ ‖fderiv ℝ (jointPhase D φ x ξ) w‖) ∧
      (C ≤ ‖ξ‖ → ‖ξ‖ / 2 ≤ ‖fderiv ℝ (jointPhase D φ x ξ) w‖) := by
  let G := fun q => (fderiv ℝ φ q).comp (varyY D N)
  have hg : ContinuousOn G T := by
    intro q hq
    have hf := (h.1.2.1.contDiffAt (h.1.1.1.mem_nhds (hs hq))).fderiv_right
      (m := 1) (by simp)
    exact (hf.continuousAt.clm_comp continuousAt_const).continuousWithinAt
  have he (x w) (hw : embedY D x w ∈ T) (ξ : E n →L[ℝ] ℝ) :
      fderiv ℝ (jointPhase D φ x ξ) w = G (embedY D x w) +
        ξ.comp (ContinuousLinearMap.fst ℝ (E n) (E N)) := by
    have df := ((h.1.2.1.contDiffAt (h.1.1.1.mem_nhds (hs hw))).differentiableAt
      (by simp)).hasFDerivAt
    exact ((df.comp w (embedY_deriv D x w)).add
      (ξ.hasFDerivAt.comp w ((hasFDerivAt_fst (𝕜 := ℝ) (p := w)).sub_const x))).fderiv
  rcases T.eq_empty_or_nonempty with rfl|hne
  · exact ⟨1,1,one_pos,one_pos,fun _ _ h => False.elim h⟩
  obtain ⟨q,hq,hmin⟩ := ht.exists_isMinOn hne hg.norm
  obtain ⟨M,hM⟩ := ht.exists_bound_of_continuousOn hg
  have hp : 0 < ‖G q‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have hh : embedY D (D q.1).1 ((D q.1).2,q.2) = q := by simp [embedY]
    have ht' := he _ _ (show embedY D (D q.1).1 ((D q.1).2,q.2) ∈ T by rwa [hh]) 0
    rw [hh,hz,ContinuousLinearMap.zero_comp,add_zero] at ht'
    exact (joint_critical D hd h (by rw [hh]; exact hs hq) ht').2.2.2.1 rfl
  refine ⟨‖G q‖/2,2*M,by positivity,by linarith [hM q hq],?_⟩
  intro x w hw ξ
  rw [he x w hw]
  let L := ξ.comp (ContinuousLinearMap.fst ℝ (E n) (E N))
  have hn : ‖L‖ = ‖ξ‖ := by
    apply le_antisymm
    · apply L.opNorm_le_bound (norm_nonneg _)
      intro y
      exact (ξ.le_opNorm y.1).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le y) (norm_nonneg _))
    · apply ξ.opNorm_le_bound (norm_nonneg _)
      intro y
      have hh : ‖ξ y‖ ≤ ‖L‖ * ‖(y,(0 : E N))‖ := L.le_opNorm (y,0)
      simpa using hh
  have ht₁ := norm_sub_norm_le (G (embedY D x w)) (-L)
  have ht₂ := norm_sub_norm_le L (-G (embedY D x w))
  rw [norm_neg,sub_neg_eq_add,hn] at ht₁
  rw [norm_neg,sub_neg_eq_add,add_comm,hn] at ht₂
  have low : ‖G q‖ ≤ ‖G (embedY D x w)‖ := hmin hw
  change (‖ξ‖ ≤ _ → _ ≤ ‖G (embedY D x w) + L‖) ∧ (_ ≤ ‖ξ‖ → _ ≤ ‖G (embedY D x w) + L‖)
  constructor <;> intro hξ <;> linarith [hM _ hw]

end Stationary

section FiberCharts

open private post chart liftDiff fiberDim tangent_retract from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MixedCoordinates

/-- Local coordinates on an embedded patch from a submersive map of
equal dimension. Apply the linear projection theorem to its graph. -/
private theorem nonlinear_chart {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    {S O : Set X} {q : X} {d : ℕ} {T : Submodule ℝ X} (he : EmbeddedPatchAt S q d T)
    {F : X → Y} (ho : IsOpen O) (hq : q ∈ O) (hf : ContDiffOn ℝ ∞ F O)
    (hd : finrank ℝ Y = d) (hi : ∀ v ∈ T, fderiv ℝ F q v = 0 → v = 0) :
    ∃ g : Y → X, (∀ᶠ y in 𝓝 (F q), ContDiffAt ℝ ∞ g y ∧ g y ∈ S ∧ F (g y) = y) ∧
      ∀ᶠ u in 𝓝 q, u ∈ S → g (F u) = u := by
  let graph := {u : X × Y | u.1 ∈ S ∧ F u.1 = u.2}
  let A := (LinearMap.id : X →ₗ[ℝ] X).prod (fderiv ℝ F q).toLinearMap
  have hg : EmbeddedPatchAt graph (q,F q) d (T.map A) := by
    obtain ⟨U,V,f,c,hU,hV,hVq,hS,hs,hc,him,hl,ht⟩ := he
    let W := U ∩ f ⁻¹' O
    have hw : IsOpen W := isOpen_iff_mem_nhds.mpr fun t ht => inter_mem (hU.mem_nhds ht.1)
      ((hs.contDiffAt (hU.mem_nhds ht.1)).continuousAt (ho.mem_nhds ht.2))
    refine ⟨W,(V ∩ O) ×ˢ Set.univ,fun t => (f t,F (f t)),c ∘ Prod.fst,
      hw,(hV.inter ho).prod isOpen_univ,⟨⟨hVq,hq⟩,trivial⟩,⟨hS,rfl⟩,
      (hs.mono Set.inter_subset_left).prodMk
        (hf.comp (hs.mono Set.inter_subset_left) fun z hz => hz.2),
      hc.comp contDiffOn_fst (fun z hz => hz.1.1),?_,fun z hz => hl hz.1,?_⟩
    · ext ⟨x,y⟩
      constructor
      · rintro ⟨t,ht,he⟩
        rw [← he]
        have hm : f t ∈ V ∩ S := him ▸ Set.mem_image_of_mem _ ht.1
        exact ⟨⟨⟨hm.1,ht.2⟩,trivial⟩,hm.2,rfl⟩
      · rintro ⟨⟨⟨hx,hx'⟩,_⟩,hy,eq⟩
        obtain ⟨t,ht,rfl⟩ := (show x ∈ f '' U by rw [him]; exact ⟨hx,hy⟩)
        exact ⟨t,⟨ht,hx'⟩,Prod.ext rfl eq⟩
    · obtain ⟨t,ht',rfl⟩ := (show q ∈ f '' U by rw [him]; exact ⟨hVq,hS⟩)
      have df := ((hs.contDiffAt (hU.mem_nhds ht')).differentiableAt (by simp)).hasFDerivAt
      have dg := ((hf.contDiffAt (ho.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
      have dp := df.prodMk (dg.comp t df)
      simp only [Function.comp_apply,hl ht'] at ht ⊢
      erw [dp.fderiv,← ht,← LinearMap.range_comp]
      rfl
  obtain ⟨g,hg₁,hg₂⟩ := chart (Z := X × Y) (Y := Y) hg
    (ContinuousLinearMap.snd ℝ X Y) hd (by
      rintro _ ⟨v,hv,rfl⟩ hz
      exact Prod.ext (hi v hv hz) hz)
  refine ⟨Prod.fst ∘ g,?_,?_⟩
  · exact hg₁.mono fun y hy => ⟨hy.1.fst,hy.2.1.1,hy.2.1.2.trans hy.2.2⟩
  · have hcont := (hf.contDiffAt (ho.mem_nhds hq)).continuousAt
    filter_upwards [(continuousAt_id.prodMk hcont).eventually hg₂] with x hx
    intro h
    exact congrArg Prod.fst (hx ⟨h,rfl⟩)


theorem smooth_lift (h : IsPhase Ω φ) : ContDiffOn ℝ ∞ (phaseLift φ) Ω := by
  let i := ContinuousLinearMap.inl ℝ (E (n+n)) (E N)
  have hf := h.2.1.fderiv_of_isOpen (m := ∞) h.1.1 (by simp)
  apply (contDiffOn_fst.prodMk (hf.clm_comp (contDiffOn_const (c := i)))).congr
  intro p hp
  have df := ((h.2.1.contDiffAt (h.1.1.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have dz := (hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk (hasFDerivAt_const p.2 p.1)
  exact Prod.ext rfl (df.comp p.1 dz).fderiv

/-- Along the critical manifold one can use object position, object
covector, and e linear fiber coordinates as a smooth local chart. -/
theorem fiber_coordinates {e : ℕ} (hd : Γ ⊆ diagonal D) (h : IsCleanPhase Ω φ e Γ)
    {q} (hq : q ∈ criticalSet Ω φ) :
    ∃ (R : E (n+n) × E N →L[ℝ] E e) (g : Cot (E n) × E e → E (n+n) × E N),
      let F := fun z => (stationaryParam D (phaseLift φ z), R z)
      (∀ v ∈ fiberTangent φ q, R v = 0 → v = 0) ∧
      (∀ᶠ y in 𝓝 (F q), ContDiffAt ℝ ∞ g y ∧ g y ∈ criticalSet Ω φ ∧ F (g y) = y) ∧
      ∀ᶠ u in 𝓝 q, u ∈ criticalSet Ω φ → g (F u) = u := by
  let T := fiberTangent φ q
  obtain ⟨r,hr⟩ := T.subtype.exists_leftInverse_of_injective T.ker_subtype
  have he : finrank ℝ T = finrank ℝ (E e) := by
    rw [show finrank ℝ T = e from fiberDim h hq]
    simp [E]
  let b := LinearEquiv.ofFinrankEq T (E e) he
  let R := (b.toLinearMap.comp r).toContinuousLinearMap
  let F := fun z => (stationaryParam D (phaseLift φ z),R z)
  have hinj : ∀ v ∈ T, R v = 0 → v = 0 := by
    intro v hv hR
    let u : T := ⟨v,hv⟩
    have hu : b u = 0 := by
      change b (r (T.subtype u)) = 0 at hR
      rw [show r (T.subtype u) = u from DFunLike.congr_fun hr u] at hR
      exact hR
    exact congrArg Subtype.val (b.map_eq_zero_iff.mp hu)
  
  refine ⟨R,?_⟩
  suffices ∃ g : Cot (E n) × E e → E (n+n) × E N,
      (∀ᶠ y in 𝓝 (F q), ContDiffAt ℝ ∞ g y ∧ g y ∈ criticalSet Ω φ ∧ F (g y) = y) ∧
      ∀ᶠ u in 𝓝 q, u ∈ criticalSet Ω φ → g (F u) = u by
    obtain ⟨g,hg⟩ := this
    exact ⟨g,hinj,hg⟩
  have hf : ContDiffOn ℝ ∞ F Ω :=
    ((stationaryParam D).contDiff.comp_contDiffOn (smooth_lift h.1)).prodMk R.contDiff.contDiffOn
  have hdim : finrank ℝ (Cot (E n) × E e) = finrank ℝ (E (n+n)) + e := by
    have hd' : (E n →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E n →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
    rw [finrank_prod,finrank_prod,← hd'.finrank_eq,finrank_linearMap ℝ ℝ]
    simp [E]
  apply nonlinear_chart (h.2.2.2.2 q hq).2.1 h.1.1.1 hq.1 hf hdim
  intro v hv hz
  have df := ((stationaryParam D).hasFDerivAt.comp q
    (liftDiff h.1 hq.1).1.hasFDerivAt).prodMk R.hasFDerivAt
  erw [df.fderiv] at hz
  have hp : stationaryParam D (fderiv ℝ (phaseLift φ) q v) = 0 := congrArg Prod.fst hz
  have hR : R v = 0 := congrArg Prod.snd hz
  have ht := tangent_retract (Z := Cot (E (n+n))) (Y := Cot (E n))
    (m := stationaryParam D) (g := diagonalLift D) (h.2.2.2.2 q hq).2.2.1
    (diagonalLift D).differentiableAt (.of_forall fun y hy => stationary_inverse D (hd hy))
    (fderiv ℝ (phaseLift φ) q v) ⟨⟨v,hv⟩,rfl⟩
  rw [hp,map_zero] at ht
  exact hinj v ⟨hv,ht.symm⟩ hR

theorem joint_chart {e : ℕ} (hd : Γ ⊆ diagonal D) (h : IsCleanPhase Ω φ e Γ)
    {x : E n} {ξ : E n →L[ℝ] ℝ} {w : E n × E N}
    (hw : embedY D x w ∈ Ω) (hstat : fderiv ℝ (jointPhase D φ x ξ) w = 0) :
    ∃ (L : E n × E N →L[ℝ] E e) (c : Cot (E n) × E e → E n × E N),
      let H := (fderiv ℝ (fderiv ℝ (jointPhase D φ x ξ)) w).toLinearMap
      IsCompl (LinearMap.ker H) (LinearMap.ker L.toLinearMap) ∧
      finrank ℝ (LinearMap.ker L.toLinearMap) = N+n-e ∧
      c ((x,ξ),L w) = w ∧
      ∀ᶠ p in 𝓝 ((x,ξ),L w), ContDiffAt ℝ ∞ c p ∧ L (c p) = p.2 ∧
        embedY D p.1.1 (c p) ∈ Ω ∧ jointPhase D φ p.1.1 p.1.2 (c p) = 0 ∧
        fderiv ℝ (jointPhase D φ p.1.1 p.1.2) (c p) = 0 := by
  let q := embedY D x w
  let H := (fderiv ℝ (fderiv ℝ (jointPhase D φ x ξ)) w).toLinearMap
  have hc := (joint_critical D hd h hw hstat).1
  obtain ⟨R,g,hinj,hg,hi⟩ := fiber_coordinates D hd h hc
  let L := R.comp (varyY D N)
  let P := fun p : Cot (E n) × E e => (p.1,p.2 + R (embedY D p.1.1 (0,0)))
  let c := fun p => ((D (g (P p)).1).2,(g (P p)).2)
  have hk : finrank ℝ (LinearMap.ker H) = e := by
    have hr : finrank ℝ (LinearMap.range H) = N+n-e := joint_rank D hd h hw hstat
    have ht := H.finrank_range_add_finrank_ker
    rw [hr,finrank_prod,show finrank ℝ (E n) = n by simp [E],
      show finrank ℝ (E N) = N by simp [E]] at ht
    have := h.2.1
    omega
  have hcpl : IsCompl (LinearMap.ker H) (LinearMap.ker L.toLinearMap) := by
    apply (Submodule.isCompl_iff_disjoint _ _ ?_).mpr
    · apply Submodule.disjoint_def.mpr
      intro u hu hv
      have hr : u ∈ LinearMap.ker (stationaryHessian D φ q) := by
        unfold q
        rw [← joint_hessian D h.1 hw ξ]
        change pack n N (H u) = 0
        rw [show H u = 0 from hu,map_zero]
      have hm : varyY D N u ∈ fiberTangent φ q := by
        rw [← stationary_kernel D hd h hc]
        exact ⟨u,hr,rfl⟩
      have hz := hinj _ hm hv
      have ht : D.symm (0,u.1) = 0 := congrArg Prod.fst hz
      rw [← map_zero D.symm] at ht
      exact Prod.ext (congrArg Prod.snd (D.symm.injective ht))
        (congrArg (fun t : E (n+n) × E N => t.2) hz)
    · have hr := L.toLinearMap.finrank_range_add_finrank_ker
      have hb := Submodule.finrank_le (LinearMap.range L.toLinearMap)
      rw [show finrank ℝ (E e) = e by simp [E]] at hb
      omega
  have hrank := Submodule.finrank_add_eq_of_isCompl hcpl
  rw [hk,finrank_prod,show finrank ℝ (E n) = n by simp [E],
    show finrank ℝ (E N) = N by simp [E]] at hrank
  let F := fun z => (stationaryParam D (phaseLift φ z),R z)
  have hP (x : E n) (ξ : E n →L[ℝ] ℝ) (u : E n × E N) :
      P ((x,ξ),L u) = ((x,ξ), R (embedY D x u)) := by
    refine Prod.ext rfl ?_
    change R (varyY D N u) + R (embedY D x (0,0)) = _
    rw [← map_add]
    congr 1
    change (D.symm (0,u.1),u.2) + (D.symm (x,0),0) = (D.symm (x,u.1),u.2)
    rw [Prod.mk_add_mk,← map_add]
    simp
  have hparam : stationaryParam D (phaseLift φ q) = (x,ξ) := by
    have ht := joint_deriv D h.1 hw ξ
    rw [hstat,map_zero] at ht
    refine Prod.ext ?_ (sub_eq_zero.mp (congrArg Prod.fst ht.symm))
    change (D (D.symm (x,w.1))).1 = x
    simp
  have h0 : P ((x,ξ),L w) = F q := by rw [hP]; unfold F; rw [hparam]
  refine ⟨L,c,hcpl,by omega,?_,?_⟩
  · have ht : g (F q) = q := hi.self_of_nhds hc
    unfold c
    rw [h0,ht]
    simp [q,embedY]
  · have hpc : ContDiff ℝ ∞ P := by unfold P embedY; fun_prop
    have hpt : Tendsto P (𝓝 ((x,ξ),L w)) (𝓝 (F q)) := h0 ▸ hpc.continuous.continuousAt
    filter_upwards [hpt.eventually hg] with p hp
    obtain ⟨hs,ht,he⟩ := hp
    have hpar : stationaryParam D (phaseLift φ (g (P p))) = p.1 := congrArg Prod.fst he
    have hR : R (g (P p)) = p.2 + R (embedY D p.1.1 (0,0)) := congrArg Prod.snd he
    have hx : (D (g (P p)).1).1 = p.1.1 := congrArg Prod.fst hpar
    have hem : embedY D p.1.1 (c p) = g (P p) := by
      refine Prod.ext ?_ rfl
      change D.symm (p.1.1,(D (g (P p)).1).2) = _
      rw [← hx,Prod.mk.eta,D.symm_apply_apply]
    have hL : L (c p) = p.2 := by
      apply add_right_cancel (b := R (embedY D p.1.1 (0,0)))
      have heq := congrArg Prod.snd (hP p.1.1 p.1.2 (c p))
      rw [hem] at heq
      exact heq.trans hR
    have hm : embedY D p.1.1 (c p) ∈ Ω := hem.symm ▸ ht.1
    have hd' : fderiv ℝ (jointPhase D φ p.1.1 p.1.2) (c p) = 0 := by
      apply pack_injective
      rw [joint_deriv D h.1 hm,hem,hpar,map_zero,sub_self]
      exact Prod.ext rfl (funext ht.2)
    have hu := hs.comp p hpc.contDiffAt
    exact ⟨(D.contDiff.contDiffAt.comp p hu.fst).snd.prodMk hu.snd,hL,hm,
      (joint_critical D hd h hm hd').2.2.2.2,hd'⟩


/-- Restricting the phase to an affine complement of its Hessian
kernel gives an ordinary nondegenerate stationary point. -/
theorem normal_slice {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ} {w : X} (hf : ContDiffAt ℝ ∞ f w) (hd : fderiv ℝ f w = 0)
    {W : Submodule ℝ X}
    (hc : IsCompl (LinearMap.ker (fderiv ℝ (fderiv ℝ f) w).toLinearMap) W) :
    let g := fun u : W => f (w + u.val)
    fderiv ℝ g 0 = 0 ∧ Function.Injective (fderiv ℝ (fderiv ℝ g) 0) := by
  let a := fun u : W => w + u.val
  have h0 : a 0 = w := by simp [a]
  have da (u : W) : HasFDerivAt a W.subtypeL u :=
    W.subtypeL.hasFDerivAt.const_add w
  have eq : fderiv ℝ (f ∘ a) =ᶠ[𝓝 (0 : W)] fun u => (fderiv ℝ f (a u)).comp W.subtypeL := by
    have ht : Tendsto a (𝓝 0) (𝓝 w) := h0 ▸ (da 0).continuousAt
    filter_upwards [ht.eventually ((hf.of_le (show (1 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞)) by simp)).eventually
      (by simp))] with u hu
    exact ((hu.differentiableAt one_ne_zero).hasFDerivAt.comp u (da u)).fderiv
  change fderiv ℝ (f ∘ a) 0 = 0 ∧ _
  refine ⟨by rw [eq.self_of_nhds]; simp [h0,hd],?_⟩
  have df := ((hf.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  let P : (X →L[ℝ] ℝ) →L[ℝ] (W →L[ℝ] ℝ) := W.subtypeL.precomp ℝ
  have db := post (X := W) (Y := X →L[ℝ] ℝ) (Z := W →L[ℝ] ℝ)
    ((show HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) w) (a 0) by rw [h0]; exact df).comp 0 (da 0)) P
  change Function.Injective (fderiv ℝ (fderiv ℝ (f ∘ a)) 0)
  rw [eq.fderiv_eq]
  erw [db.fderiv]
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  have hz (v : W) : fderiv ℝ (fderiv ℝ f) w u v = 0 := DFunLike.congr_fun hu v
  apply Subtype.ext
  apply (Submodule.disjoint_def.mp hc.1) _ _ u.property
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨p,hp,q,hq,rfl⟩ := Submodule.mem_sup.mp
    (show v ∈ LinearMap.ker (fderiv ℝ (fderiv ℝ f) w).toLinearMap ⊔ W by rw [hc.sup_eq_top]; trivial)
  change fderiv ℝ (fderiv ℝ f) w u (p+q) = 0
  rw [map_add,hz ⟨q,hq⟩,add_zero,hf.isSymmSndFDerivAt (by simp) u p,
    show fderiv ℝ (fderiv ℝ f) w p = 0 from hp]
  rfl
end FiberCharts
end JointExpansions.AN19.Bolker.DiagonalPsi

namespace JointExpansions.AN19.Bolker.DiagonalPsi.Nonstationary
open Matching MeasureTheory Measure Module Topology Filter
open scoped ContDiff
noncomputable section
variable {P W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {K : Set (P × W)} {B : Set P} {φ : P × W → ℝ}
  {s : ℝ} {A : ℝ → P × W → ℂ}

def Localized (B : Set P) (K : Set (P × W)) (A : ℝ → P × W → ℂ) :=
  ∀ r : ℝ, 1 ≤ r → ∀ p ∈ B, ∀ w : W, (p,w) ∉ K → A r =ᶠ[𝓝 (p,w)] 0

variable {ι : Type} [Fintype ι] (v : ι → W) (b : ι → P × W → ℂ)

def step (A : ℝ → P × W → ℂ) (r : ℝ) (q : P × W) : ℂ :=
  ∑ i, dir (0,v i) (fun z => A r z * b i z) q

lemma step_loc (ha : Localized B K A) : Localized B K (step v b A) := by
  intro r hr p hp w hw
  filter_upwards [(ha r hr p hp w hw).eventually_nhds] with q hq
  apply Finset.sum_eq_zero
  intro i _
  have h : (fun z => A r z * b i z) =ᶠ[𝓝 q] 0 := by
    filter_upwards [hq] with z hz
    simp [show A r z = 0 from hz]
  simp [dir,h.fderiv_eq (𝕜 := ℝ)]

lemma step_jet (hk : IsCompact K) (hb : ∀ i, ∀ q ∈ K, ContDiffAt ℝ ∞ (b i) q)
    (ha : ∀ d, Jet K s A d) (d : ℕ) : Jet K s (step v b A) d := by
  apply Jet.sum (A := fun i r => dir (0,v i) (fun z => A r z * b i z))
  intro i _
  have h := (ha (d+1)).mul (Jet.fixed hk _ (hb i))
  rw [add_zero, Jet] at h
  exact h.2 _


lemma osc_smooth {q} (hf : ContDiffAt ℝ ∞ φ q) (r : ℝ) :
    ContDiffAt ℝ ∞ (osc φ r) q :=
  (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp q hf)).cexp

lemma osc_dir {q} (hf : ContDiffAt ℝ ∞ φ q) (r : ℝ) (x : P × W) :
    dir x (osc φ r) q = osc φ r q * (Complex.I * r * fderiv ℝ φ q x) := by
  have h := ((Complex.ofRealCLM.hasFDerivAt.comp q
    (hf.differentiableAt (by simp)).hasFDerivAt).const_mul (Complex.I * r)).cexp
  exact DFunLike.congr_fun h.fderiv x

lemma fiber {g : P × W → ℂ} (hk : IsCompact K) {p : P}
    (hg : ∀ q ∈ K, ContDiffAt ℝ ∞ g q)
    (hl : ∀ w : W, (p,w) ∉ K → g =ᶠ[𝓝 (p,w)] 0) :
    ContDiff ℝ ∞ (fun w : W => g (p,w)) ∧ HasCompactSupport (fun w : W => g (p,w)) ∧
    ∀ w : W, ∀ u : W, fderiv ℝ (fun y : W => g (p,y)) w u = dir (0,u) g (p,w) := by
  have sm (w : W) : ContDiffAt ℝ ∞ g (p,w) := by
    by_cases h : (p,w) ∈ K
    · exact hg _ h
    · exact contDiffAt_const.congr_of_eventuallyEq (hl w h)
  refine ⟨contDiff_iff_contDiffAt.mpr (fun w => (sm w).comp w
    (contDiffAt_const.prodMk contDiffAt_id)),?_,?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (hk.image continuous_snd)
    intro w hw
    refine ⟨(p,w),?_,rfl⟩
    by_contra h
    exact hw (hl w h).eq_of_nhds
  · intro w u
    exact DFunLike.congr_fun (((sm w).differentiableAt (by simp)).hasFDerivAt.comp w
      ((hasFDerivAt_const (𝕜 := ℝ) p w).prodMk (hasFDerivAt_id (𝕜 := ℝ) w))).fderiv u

variable [MeasureSpace W] [BorelSpace W] [IsAddHaarMeasure (volume : Measure W)]

lemma zero_deriv {g : W → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (u : W) :
    Integrable (fun w => fderiv ℝ g w u) ∧ (∫ w, fderiv ℝ g w u) = 0 := by
  have hd : Integrable (fun w => fderiv ℝ g w u) :=
    ((hg.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ u)
  refine ⟨hd,?_⟩
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun _ => (1:ℂ)) (g := g) (v := u) (μ := volume)
    (by simp) (by simpa using! hd) (by simpa using! hg.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => differentiableAt_const _) (fun z _ => hg.differentiable (by simp) z)
  simpa using he


set_option maxHeartbeats 1200000
lemma integral_step (hk : IsCompact K) (hf : ∀ q ∈ K, ContDiffAt ℝ ∞ φ q)
    (hb : ∀ i, ∀ q ∈ K, ContDiffAt ℝ ∞ (b i) q)
    (hu : ∀ q ∈ K, ∑ i, (fderiv ℝ φ q (0,v i) : ℂ) * b i q = 1)
    (hl : Localized B K A) (ha : Jet K s A 0) {p} (hp : p ∈ B) {r} (hr : 1 ≤ r) :
    integralPhase φ (step v b A) r p = -(Complex.I * r) * integralPhase φ A r p := by
  let G := fun i (q : P × W) => A r q * b i q
  let F := fun i q => osc φ r q * G i q
  let H := fun w : W => osc φ r (p,w) * A r (p,w)
  let J := fun i (w : W) => fderiv ℝ (fun y => F i (p,y)) w (v i)
  have gs (i) (q) (h : q ∈ K) : ContDiffAt ℝ ∞ (G i) q :=
    (ha.smooth hr h).mul (hb i q h)
  have fl (i) (w) (h : (p,w) ∉ K) : F i =ᶠ[𝓝 (p,w)] 0 := by
    filter_upwards [hl r hr p hp w h] with z hz
    simp [F,G,show A r z = 0 from hz]
  have fs (i) := fiber (g := F i) hk (fun q h => (osc_smooth (hf q h) r).mul (gs i q h)) (fl i)
  have ji (i) : Integrable (J i) ∧ (∫ w, J i w) = 0 :=
    zero_deriv (fs i).1 (fs i).2.1 (v i)
  have hi : Integrable H := by
    obtain ⟨a,c,_⟩ := fiber (g := fun z => osc φ r z * A r z) hk (p := p)
      (fun q h => (osc_smooth (hf q h) r).mul (ha.smooth hr h)) (by
        intro w h
        filter_upwards [hl r hr p hp w h] with z hz
        simp [show A r z = 0 from hz])
    exact a.continuous.integrable_of_hasCompactSupport c
  have eq : (fun w => osc φ r (p,w) * step v b A r (p,w)) =
      fun w => (∑ i, J i w) - Complex.I * r * H w := by
    funext w
    by_cases hw : (p,w) ∈ K
    · have je (i) : J i w = osc φ r (p,w) * dir (0,v i) (G i) (p,w) +
          Complex.I * r * H w * (↑(fderiv ℝ φ (p,w) (0,v i)) * b i (p,w)) := by
        rw [show J i w = dir (0,v i) (F i) (p,w) from (fs i).2.2 w _]
        have d := (((osc_smooth (hf _ hw) r).differentiableAt (by simp)).hasFDerivAt.mul
          ((gs i _ hw).differentiableAt (by simp)).hasFDerivAt).fderiv
        unfold F dir
        erw [d]
        simp only [ContinuousLinearMap.add_apply,_root_.smul_apply,smul_eq_mul]
        have e := osc_dir (hf _ hw) r (0,v i)
        unfold dir at e
        rw [e]
        unfold H G
        ring
      simp only [je,Finset.sum_add_distrib,← Finset.mul_sum,hu _ hw,mul_one,add_sub_cancel_right]
      rfl
    · have jz (i) : J i w = 0 := by
        rw [show J i w = dir (0,v i) (F i) (p,w) from (fs i).2.2 w _]
        simp [dir,(fl i w hw).fderiv_eq (𝕜 := ℝ)]
      simp [jz,H,show A r (p,w) = 0 from (hl r hr p hp w hw).eq_of_nhds,
        show step v b A r (p,w) = 0 from (step_loc v b hl r hr p hp w hw).eq_of_nhds]
  unfold integralPhase
  rw [eq,integral_sub (integrable_finsetSum _ (fun i _ => (ji i).1)) (hi.const_mul _),
    integral_finsetSum _ (fun i _ => (ji i).1),integral_const_mul]
  simp [fun i => (ji i).2,H]

lemma absolute_bound (hk : IsCompact K) (φ : P × W → ℝ)
    (hl : Localized B K A) (ha : Jet K s A 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r → ∀ p ∈ B, ‖integralPhase φ A r p‖ ≤ C * r ^ s := by
  rw [Jet] at ha
  obtain ⟨_,C,hC,hb⟩ := ha
  let S := Prod.snd '' K
  refine ⟨C * volume.real S,by positivity,?_⟩
  intro r hr p hp
  have hz (w : W) (hw : (p,w) ∉ K) : A r (p,w) = 0 := (hl r hr p hp w hw).eq_of_nhds
  unfold integralPhase
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) (by
    intro w hw
    rw [hz w (fun h => hw ⟨(p,w),h,rfl⟩),mul_zero]),mul_right_comm C]
  apply norm_setIntegral_le_of_norm_le_const (hk.image continuous_snd).measure_lt_top
  intro w _
  rw [norm_mul,show ‖osc φ r (p,w)‖ = 1 by
    unfold osc
    rw [mul_assoc,mul_comm,← Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I],one_mul]
  by_cases h : (p,w) ∈ K
  · exact hb r hr _ h
  rw [hz w h,norm_zero]
  exact mul_nonneg hC (Real.rpow_nonneg (by linarith) _)

lemma decay_aux (hk : IsCompact K) (hf : ∀ q ∈ K, ContDiffAt ℝ ∞ φ q)
    (hb : ∀ i, ∀ q ∈ K, ContDiffAt ℝ ∞ (b i) q)
    (hu : ∀ q ∈ K, ∑ i, (fderiv ℝ φ q (0,v i) : ℂ) * b i q = 1)
    (hl : Localized B K A) (ha : ∀ d, Jet K s A d) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r → ∀ p ∈ B, ‖integralPhase φ A r p‖ ≤ C * r ^ (s-M) := by
  induction M generalizing A with
  | zero => simpa using absolute_bound hk φ hl (ha 0)
  | succ M ih =>
    obtain ⟨C,hC,h⟩ := ih (step_loc v b hl) (step_jet v b hk hb ha)
    refine ⟨C,hC,?_⟩
    intro r hr p hp
    have hr' : 0 < r := by linarith
    specialize h r hr p hp
    rw [integral_step v b hk hf hb hu hl (ha 0) hp hr,norm_mul,norm_neg,norm_mul,
      Complex.norm_I,Complex.norm_real,Real.norm_of_nonneg hr'.le,one_mul] at h
    rw [Nat.cast_succ,← sub_sub,Real.rpow_sub hr',Real.rpow_one,← mul_div_assoc]
    exact (le_div_iff₀ hr').mpr (by rwa [mul_comm])

/-- Arbitrary gain on compact nonstationary fibers, uniform in the parameters. -/
theorem decay (hk : IsCompact K) (hf : ∀ q ∈ K, ContDiffAt ℝ ∞ φ q)
    (hn : ∀ q ∈ K, ∃ w : W, fderiv ℝ φ q (0,w) ≠ 0)
    (hl : Localized B K A) (ha : ∀ d, Jet K s A d) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r → ∀ p ∈ B, ‖integralPhase φ A r p‖ ≤ C * r ^ (s-M) := by
  let e := Module.finBasis ℝ W
  let d := fun i (q : P × W) => fderiv ℝ φ q (0,e i)
  let S := fun q => ∑ i, (d i q)^2
  have pos (q) (hq : q ∈ K) : 0 < S q := by
    apply Finset.sum_pos' (fun i _ => sq_nonneg _)
    obtain ⟨w,hw⟩ := hn q hq
    have he : ∃ i, d i q ≠ 0 := by
      by_contra! h
      apply hw
      let L := (fderiv ℝ φ q).comp (ContinuousLinearMap.inr ℝ P W)
      change L w = 0
      rw [← e.sum_repr w,_root_.map_sum]
      apply Finset.sum_eq_zero
      intro i _
      rw [map_smul,show L (e i) = 0 from h i,smul_zero]
    obtain ⟨i,hi⟩ := he
    exact ⟨i,Finset.mem_univ i,sq_pos_of_ne_zero hi⟩
  apply decay_aux (fun i => e i) (fun i q => ↑(d i q / S q)) hk hf _ _ hl ha M
  · intro i q hq
    have hd (j) : ContDiffAt ℝ ∞ (d j) q :=
      ((hf q hq).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    have hs : ContDiffAt ℝ ∞ S q := ContDiffAt.sum (fun j _ => (hd j).pow 2)
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp q ((hd i).div hs (pos q hq).ne')
  · intro q hq
    change ∑ i, (d i q : ℂ) * ↑(d i q / S q) = 1
    simp only [← Complex.ofReal_mul,← Complex.ofReal_sum,← mul_div_assoc,← sq,
      ← Finset.sum_div]
    rw [show ∑ i, (d i q)^2 = S q from rfl,div_self (pos q hq).ne',Complex.ofReal_one]
variable [FiniteDimensional ℝ P]
lemma param_integral {g : P × W → ℂ} (hs : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    Differentiable ℝ (fun p : P => ∫ w, g (p,w)) ∧
    ∀ u : P, dir u (fun p : P => ∫ w, g (p,w)) =
      fun p => ∫ w, dir (u,0) g (p,w) := by
  let D := fun q => (fderiv ℝ g q).comp (ContinuousLinearMap.inl ℝ P W)
  have dc : Continuous D := (hs.continuous_fderiv (by simp)).clm_comp continuous_const
  let S := Prod.snd '' tsupport g
  have k : IsCompact S := hc.image continuous_snd
  have dz (p : P) (w : W) (h : w ∉ S) : D (p,w) = 0 := by
    simp [D,fderiv_of_notMem_tsupport ℝ (show (p,w) ∉ tsupport g from fun t => h ⟨_,t,rfl⟩)]
  have di (p : P) : Integrable (fun w => D (p,w)) := by
    apply (dc.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact k
    exact fun w h => by_contra fun t => h (dz p w t)
  have gi (p : P) : Integrable (fun w => g (p,w)) := by
    apply (hs.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact k
    exact fun w h => ⟨_,subset_tsupport g (show g (p,w) ≠ 0 from h),rfl⟩
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn dc.continuousOn
  have diff (p : P) : HasFDerivAt (fun y : P => ∫ w, g (y,w)) (∫ w, D (p,w)) p := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun y w => g (y,w)) (F' := fun y w => D (y,w))
      (bound := S.indicator (fun _ => |C|)) (s := Set.univ) Filter.univ_mem
      (.of_forall fun y => (gi y).aestronglyMeasurable) (gi p) (di p).aestronglyMeasurable
      (.of_forall fun w y _ => ?_)
      ((integrable_indicator_iff k.measurableSet).mpr (integrableOn_const k.measure_ne_top))
      (.of_forall fun w y _ => ((hs.differentiable (by simp)) (y,w)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).prodMk (hasFDerivAt_const w y)))
    by_cases h : (y,w) ∈ tsupport g
    · rw [Set.indicator_of_mem (show w ∈ S from ⟨_,h,rfl⟩)]
      exact (hC _ h).trans (le_abs_self _)
    · simp only [D,fderiv_of_notMem_tsupport ℝ h,ContinuousLinearMap.zero_comp,norm_zero]
      exact Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
  refine ⟨fun p => (diff p).differentiableAt,?_⟩
  intro u
  funext p
  rw [dir,(diff p).fderiv,ContinuousLinearMap.integral_apply (di p)]
  rfl

lemma param_smooth {g : P × W → ℂ} (hs : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ContDiff ℝ ∞ (fun p : P => ∫ w, g (p,w)) := by
  apply contDiff_infty.mpr
  intro k
  induction k generalizing g with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact (param_integral hs hc).1.continuous
  | succ k ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv_apply]
    refine ⟨(param_integral hs hc).1,by simp,fun u => ?_⟩
    change ContDiff ℝ (k : ℕ∞ω) (dir u _)
    rw [(param_integral hs hc).2 u]
    exact ih ((hs.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
      (hc.fderiv_apply ℝ (u,0))

def Regular (φ : P × W → ℝ) (A : ℝ → P × W → ℂ) :=
  ∀ r : ℝ, 1 ≤ r → HasCompactSupport (A r) ∧ ∀ q ∈ tsupport (A r),
    ContDiffAt ℝ ∞ φ q ∧ ContDiffAt ℝ ∞ (A r) q

def differentiated (φ : P × W → ℝ) (A : ℝ → P × W → ℂ) (u : P) (r : ℝ) (q : P × W) :=
  dir (u,0) (A r) q + (r • (Complex.I * ↑(fderiv ℝ φ q (u,0)))) * A r q

lemma diff_zero (u : P) {r : ℝ} {q : P × W} (h : A r =ᶠ[𝓝 q] 0) :
    differentiated φ A u r =ᶠ[𝓝 q] 0 := by
  filter_upwards [h,h.fderiv (𝕜 := ℝ)] with z hz hd
  simp [differentiated,dir,hd,show A r z = 0 from hz]

lemma factor_smooth (u : P) {q : P × W} (hf : ContDiffAt ℝ ∞ φ q) :
    ContDiffAt ℝ ∞ (fun z => Complex.I * ↑(fderiv ℝ φ z (u,0))) q := by
  have h : ContDiffAt ℝ ∞ (fun z => fderiv ℝ φ z (u,0)) q :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  exact contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp q h)

lemma diff_smooth (u : P) {r : ℝ} {q : P × W} (hf : ContDiffAt ℝ ∞ φ q)
    (ha : ContDiffAt ℝ ∞ (A r) q) : ContDiffAt ℝ ∞ (differentiated φ A u r) q :=
  ((ha.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).add
    (((contDiffAt_const (c := r)).smul (factor_smooth u hf)).mul ha)

lemma Regular.diff (h : Regular φ A) (u : P) : Regular φ (differentiated φ A u) := by
  intro r hr
  have sub : tsupport (differentiated φ A u r) ⊆ tsupport (A r) := by
    intro q hq
    by_contra hn
    exact notMem_tsupport_iff_eventuallyEq.mpr
      (diff_zero (A := A) (φ := φ) u (notMem_tsupport_iff_eventuallyEq.mp hn)) hq
  refine ⟨(h r hr).1.of_isClosed_subset (isClosed_tsupport _) sub,?_⟩
  intro q hq
  obtain ⟨a,b⟩ := (h r hr).2 q (sub hq)
  exact ⟨a,diff_smooth u a b⟩

lemma diff_jet (hk : IsCompact K) (hf : ∀ q ∈ K, ContDiffAt ℝ ∞ φ q)
    (ha : ∀ d, Jet K s A d) (u : P) (d : ℕ) : Jet K (s+1) (differentiated φ A u) d := by
  have h := ha (d+1)
  rw [Jet] at h
  have z := Jet.weight hk 1 d (f := fun q => Complex.I * ↑(fderiv ℝ φ q (u,0)))
    (fun q hq => factor_smooth u (hf q hq))
  have y := z.mul (ha d)
  simp only [Real.rpow_one,add_comm 1 s] at y
  exact ((h.2 (u,0)).up (by linarith : s ≤ s+1)).add y

lemma Regular.integral (h : Regular φ A) {r : ℝ} (hr : 1 ≤ r) :
    ContDiff ℝ ∞ (integralPhase φ A r) ∧
    ∀ u, dir u (integralPhase φ A r) = integralPhase φ (differentiated φ A u) r := by
  let g := fun q => osc φ r q * A r q
  have gz (q) (hq : q ∉ tsupport (A r)) : g =ᶠ[𝓝 q] 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hq] with z hz
    simp [g,show A r z = 0 from hz]
  have hs : ContDiff ℝ ∞ g := by
    apply contDiff_iff_contDiffAt.mpr
    intro q
    by_cases hq : q ∈ tsupport (A r)
    · obtain ⟨a,b⟩ := (h r hr).2 q hq
      exact (osc_smooth a r).mul b
    exact contDiffAt_const.congr_of_eventuallyEq (gz q hq)
  have hc : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact (h r hr).1
    exact fun q hq => by_contra fun hn => hq (gz q hn).eq_of_nhds
  refine ⟨param_smooth hs hc,fun u => ((param_integral hs hc).2 u).trans ?_⟩
  funext p
  apply integral_congr_ae
  filter_upwards with w
  by_cases hw : (p,w) ∈ tsupport (A r)
  · obtain ⟨a,b⟩ := (h r hr).2 _ hw
    have d := (((osc_smooth a r).differentiableAt (by simp)).hasFDerivAt.mul
      (b.differentiableAt (by simp)).hasFDerivAt).fderiv
    change dir (u,0) g (p,w) = osc φ r (p,w) * differentiated φ A u r (p,w)
    unfold dir g differentiated
    erw [d]
    simp only [ContinuousLinearMap.add_apply,_root_.smul_apply,smul_eq_mul,
      Complex.real_smul,dir]
    have e := osc_dir a r (u,0)
    unfold dir at e
    rw [e]
    ring
  · have hz := diff_zero (φ := φ) (A := A) u (notMem_tsupport_iff_eventuallyEq.mp hw)
    simp [dir,(gz _ hw).fderiv_eq (𝕜 := ℝ),show differentiated φ A u r (p,w) = 0 from hz.eq_of_nhds]

/-- All parameter derivatives are rapidly decreasing, including on closed parameter sets. -/
theorem rapid (hk : IsCompact K) (hf : ∀ q ∈ K, ContDiffAt ℝ ∞ φ q)
    (hn : ∀ q ∈ K, ∃ w : W, fderiv ℝ φ q (0,w) ≠ 0)
    (hl : Localized B K A) (hg : Regular φ A) (ha : ∀ d, Jet K s A d) (t : ℝ) (d : ℕ) :
    Jet B t (integralPhase φ A) d := by
  have base {s : ℝ} {A : ℝ → P × W → ℂ} (l : Localized B K A)
      (g : Regular φ A) (a : ∀ d, Jet K s A d) : Jet B t (integralPhase φ A) 0 := by
    obtain ⟨M,hM⟩ := exists_nat_gt (s-t)
    apply Jet.up (s := s-M) _ (by linarith)
    rw [Jet]
    exact ⟨fun r hr _ _ => (g.integral hr).1.contDiffAt,decay hk hf hn l a M⟩
  induction d generalizing s A with
  | zero => exact base hl hg ha
  | succ d ih =>
    rw [Jet]
    refine ⟨base hl hg ha,fun u => ?_⟩
    have l : Localized B K (differentiated φ A u) :=
      fun r hr p hp w hw => diff_zero (A := A) u (hl r hr p hp w hw)
    apply (ih l (hg.diff u) (diff_jet hk hf ha u)).congr
    intro r hr p _
    exact EventuallyEq.of_eq ((hg.integral hr).2 u)

lemma rapid_local {U : Set P} (ho : IsOpen U) (hB : IsCompact B) (hb : B ⊆ U)
    (hk : IsCompact K) (hf : ∀ q ∈ K, ContDiffAt ℝ ∞ φ q)
    (hn : ∀ q ∈ K, ∃ w : W, fderiv ℝ φ q (0,w) ≠ 0)
    (hl : ∀ r : ℝ, 1 ≤ r → ∀ q : P × W, q.1 ∈ U → A r q ≠ 0 → q ∈ K)
    (ha : ∀ d, Jet K s A d) (t : ℝ) (d : ℕ) :
    Jet B t (integralPhase φ A) d := by
  obtain ⟨f,he,hs,_⟩ := ho.exists_contDiff_support_eq (n := ⊤)
  let g := fun p => (f p : ℂ)
  have gs : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp hs
  have gn (p) (hp : p ∈ U) : g p ≠ 0 := by
    rw [← he] at hp
    exact Complex.ofReal_ne_zero.mpr hp
  let F := fun (r : ℝ) (q : P × W) => A r q * g q.1
  have sub (r : ℝ) (hr : 1 ≤ r) : tsupport (F r) ⊆ K := by
    apply closure_minimal _ hk.isClosed
    intro q h
    apply hl r hr q _ (left_ne_zero_of_mul h)
    rw [← he]
    exact Complex.ofReal_ne_zero.mp (show g q.1 ≠ 0 from right_ne_zero_of_mul h)
  have loc : Localized B K F :=
    fun r hr _ _ _ h => notMem_tsupport_iff_eventuallyEq.mp (fun t => h (sub r hr t))
  have jet (k) : Jet K s F k := by
    have a := (ha k).mul (Jet.fixed hk k (f := fun q => g q.1)
      (fun q _ => (gs.comp contDiff_fst).contDiffAt))
    rw [add_zero] at a
    exact a
  have reg : Regular φ F := by
    intro r hr
    refine ⟨hk.of_isClosed_subset (isClosed_tsupport _) (sub r hr),fun q h =>
      ⟨hf _ (sub r hr h),(jet 0).smooth hr (sub r hr h)⟩⟩
  have j := (rapid hk hf hn loc reg jet t d).mul (Jet.fixed hB d (f := fun p => (g p)⁻¹)
    (fun p hp => gs.contDiffAt.inv (gn p (hb hp))))
  rw [add_zero] at j
  apply j.congr
  intro r hr p hp
  filter_upwards [ho.mem_nhds (hb hp)] with x hx
  unfold integralPhase F
  simp only [← mul_assoc,integral_mul_const]
  rw [mul_assoc,mul_inv_cancel₀ (gn x hx),mul_one]
end
end JointExpansions.AN19.Bolker.DiagonalPsi.Nonstationary

namespace JointExpansions.AN19.Bolker.DiagonalPsi
open Mixed Matching Nonstationary MeasureTheory Module Filter Topology
open scoped ContDiff
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
variable {n N e : ℕ} {Ω : Set (E (n+n) × E N)} {φ : E (n+n) × E N → ℝ}
  {a : E (n+n) × E N → ℂ} {Γ : Set (Cot (E (n+n)))} {m : ℝ}

lemma shell_compact (ha : angularLocalization Ω a) (ho : PhaseCone Ω)
    {ψ : E N → ℂ} (hc : HasCompactSupport ψ) (hz : 0 ∉ tsupport ψ) :
    ∃ T : Set (E (n+n) × E N), IsCompact T ∧ T ⊆ Ω ∧
      ∀ r : ℝ, 1 ≤ r → ∀ q, a (dilate r q) ≠ 0 → ψ q.2 ≠ 0 → q ∈ T := by
  obtain ⟨K,hk,hs,h⟩ := ha
  let F := fun z : (E (n+n) × E N) × E N => (z.1.1,‖z.2‖ • z.1.2)
  refine ⟨F '' (K ×ˢ tsupport ψ),(hk.prod hc).image (by unfold F; fun_prop),?_,?_⟩
  · rintro _ ⟨⟨q,w⟩,⟨hq,hw⟩,rfl⟩
    exact (ho.2 q (hs hq)).2 _ (norm_pos_iff.mpr (fun he => hz (he ▸ hw)))
  intro r hr q hq hw
  have hp : 0 < r := by linarith
  have hn : q.2 ≠ 0 := fun he => hz (he ▸ subset_tsupport ψ hw)
  have ht := h (dilate r q) (subset_tsupport a hq) (smul_ne_zero hp.ne' hn)
  refine ⟨((q.1,‖r • q.2‖⁻¹ • (r • q.2)),q.2),⟨ht,subset_tsupport ψ hw⟩,?_⟩
  change (q.1,‖q.2‖ • ‖r • q.2‖⁻¹ • (r • q.2)) = q
  rw [norm_smul,Real.norm_of_nonneg hp.le,smul_smul,smul_smul,
    show ‖q.2‖ * (r * ‖q.2‖)⁻¹ * r = 1 by have := norm_pos_iff.mpr hn; field_simp,one_smul]


variable (D : E (n+n) ≃L[ℝ] E n × E n)
lemma shellMap_smooth : ContDiff ℝ ∞ (shellMap (N := N) D) := by
  unfold shellMap embedY
  fun_prop

lemma shellPhase_smooth (h : IsPhase Ω φ) {q : ShellPoint n N} (hq : shellMap D q ∈ Ω) :
    ContDiffAt ℝ ∞ (shellPhase D φ) q := by
  have a := (h.2.1.contDiffAt (h.1.1.mem_nhds hq)).comp q (shellMap_smooth D).contDiffAt
  exact a.add (show ContDiffAt ℝ ∞ (fun z : ShellPoint n N => z.1.1.2 (z.2.1 - z.1.1.1)) q by
    fun_prop)

lemma shell_jet (ha : phaseSymbol Set.univ m a) {ψ τ : E N → ℂ}
    (hp : ContDiff ℝ ∞ ψ) (ht : ContDiff ℝ ∞ τ)
    {K : Set (ShellPoint n N)} (hk : IsCompact K) (hn : ∀ q ∈ K, q.2.2 ≠ 0) (d : ℕ) :
    Jet K m (shellAmplitude D a ψ τ) d := by
  have j := Jet.comp hk (u := shellMap D) (fun _ _ => (shellMap_smooth D).contDiffAt)
    (symbolJet ha isOpen_univ (hk.image (shellMap_smooth D).continuous)
      (fun _ _ => trivial) (by rintro _ ⟨q,hq,rfl⟩; exact hn q hq) d)
  have b := Jet.fixed hk d (f := fun q => ψ q.2.2 * τ (q.1.2 • q.2.2)) (by
    intro q _
    fun_prop)
  simpa only [add_zero] using! j.mul b

lemma shell_domain {T : Set (E (n+n) × E N)} (ht : IsCompact T)
    {B : Set (ShellParam n)} (hb : IsCompact B) :
    IsCompact {q : ShellPoint n N | q.1 ∈ B ∧ shellMap D q ∈ T} := by
  let F := fun z : ShellParam n × (E (n+n) × E N) => (z.1, (D z.2.1).2,z.2.2)
  apply ((hb.prod ht).image (show Continuous F by unfold F; fun_prop)).of_isClosed_subset
  · exact (hb.isClosed.preimage continuous_fst).inter
      (ht.isClosed.preimage (shellMap_smooth D).continuous)
  intro q h
  refine ⟨(q.1,shellMap D q),⟨h.1,h.2⟩,?_⟩
  simp [F,shellMap,embedY]

lemma shell_nonzero (h : IsPhase Ω φ) {q : ShellPoint n N} (hq : shellMap D q ∈ Ω)
    (hn : 0 < ‖fderiv ℝ (jointPhase D φ q.1.1.1 q.1.1.2) q.2‖) :
    ∃ w : E n × E N, fderiv ℝ (shellPhase D φ) q (0,w) ≠ 0 := by
  by_contra! hz
  apply (norm_pos_iff.mp hn)
  have d := ((shellPhase_smooth D h hq).differentiableAt (by simp)).hasFDerivAt.comp (f := fun w => (q.1,w)) q.2
    ((hasFDerivAt_const (𝕜 := ℝ) q.1 q.2).prodMk (hasFDerivAt_id q.2))
  apply ContinuousLinearMap.ext
  intro w
  exact (DFunLike.congr_fun d.fderiv w).trans (hz w)

/-- High phase-frequency shells, uniformly for compact families of scaled Fourier
covectors sufficiently near zero and of rescaled cutoff parameters. -/
theorem high_shell (hd : Γ ⊆ diagonal D) (h : IsCleanPhase Ω φ e Γ)
    (ha : phaseSymbol Set.univ m a) (hl : angularLocalization Ω a)
    {ψ τ : E N → ℂ} (hp : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hz : 0 ∉ tsupport ψ) (ht : ContDiff ℝ ∞ τ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ B : Set (ShellParam n), IsCompact B →
      (∀ p ∈ B, ‖p.1.2‖ < δ) → ∀ t : ℝ, ∀ d : ℕ,
        Jet B t (integralPhase (shellPhase D φ) (shellAmplitude D a ψ τ)) d := by
  obtain ⟨T,hT,hs,hsup⟩ := shell_compact hl h.1.1 hc hz
  obtain ⟨δ,C,hδ,_,hg⟩ := noncomparable D hd h hT hs
  refine ⟨δ,hδ,?_⟩
  intro B hb hB t d
  obtain ⟨R,hR⟩ := hb.isBounded.subset_ball (0 : ShellParam n)
  let U := Metric.ball (0 : ShellParam n) R ∩ {p | ‖p.1.2‖ < δ}
  let L := Metric.closedBall (0 : ShellParam n) R ∩ {p | ‖p.1.2‖ ≤ δ}
  have ho : IsOpen U := Metric.isOpen_ball.inter
    (isOpen_lt (continuous_fst.snd.norm) continuous_const)
  have hL : IsCompact L := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_fst.snd.norm continuous_const)
  have hk := shell_domain D hT hL
  let _ : (volume : Measure (E n × E N)).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure (E n)).prod (volume : Measure (E N))).IsAddHaarMeasure
  refine rapid_local (W := E n × E N) (φ := shellPhase D φ) (A := shellAmplitude D a ψ τ) ho hb (fun p h => ⟨hR h,hB p h⟩) hk
    (fun q hq => shellPhase_smooth D h.1 (hs hq.2)) ?_ ?_
    (shell_jet D ha hp ht hk (fun q hq => (h.1.1.2 _ (hs hq.2)).1)) t d
  · intro q hq
    exact shell_nonzero D h.1 (hs hq.2)
      (hδ.trans_le ((hg _ _ hq.2 q.1.1.2).1 hq.1.2))
  · intro r hr q hq ne
    exact ⟨⟨Metric.ball_subset_closedBall hq.1,le_of_lt (show ‖q.1.1.2‖ < δ from hq.2)⟩,
      hsup r hr _ (left_ne_zero_of_mul ne) (left_ne_zero_of_mul (right_ne_zero_of_mul ne))⟩

lemma shell_absolute (h : IsPhase Ω φ)
    (ha : phaseSymbol Set.univ m a) (hl : angularLocalization Ω a)
    {ψ τ : E N → ℂ} (hp : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hz : 0 ∉ tsupport ψ) (ht : ContDiff ℝ ∞ τ) (htc : HasCompactSupport τ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r → ∀ p : ShellParam n,
      ‖integralPhase (shellPhase D φ) (shellAmplitude D a ψ τ) r p‖ ≤ C * r ^ m := by
  obtain ⟨T,hT,hs,hsup⟩ := shell_compact hl h.1 hc hz
  have j := symbolJet ha isOpen_univ hT (fun _ _ => trivial)
    (fun q hq => (h.1.2 q (hs hq)).1) 0
  rw [Jet] at j
  obtain ⟨_,C,hC,b⟩ := j
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn hp.continuous.continuousOn
  obtain ⟨L,hL⟩ := htc.exists_bound_of_continuousOn ht.continuous.continuousOn
  let S := (fun z : E (n+n) × E N => ((D z.1).2,z.2)) '' T
  have k : IsCompact S := hT.image (by fun_prop)
  refine ⟨(C * (|M| * |L|)) * volume.real S,by positivity,?_⟩
  intro r hr p
  have supp (w) (hw : shellAmplitude D a ψ τ r (p,w) ≠ 0) : shellMap D (p,w) ∈ T :=
    hsup r hr _ (left_ne_zero_of_mul hw) (left_ne_zero_of_mul (right_ne_zero_of_mul hw))
  unfold integralPhase
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) (by
    intro w hw
    apply mul_eq_zero_of_right
    by_contra hn
    exact hw ⟨_,supp w hn,by simp [shellMap,embedY]⟩),mul_right_comm _ (volume.real S)]
  apply norm_setIntegral_le_of_norm_le_const k.measure_lt_top
  intro w _
  by_cases hw : shellAmplitude D a ψ τ r (p,w) = 0
  · rw [hw,mul_zero,norm_zero]
    have : 0 ≤ r := by linarith
    positivity
  have hj := b r hr _ (supp w hw)
  have he : ‖osc (shellPhase D φ) r (p,w)‖ = 1 := by
    unfold osc
    rw [mul_assoc,mul_comm,← Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul,he,one_mul,shellAmplitude,norm_mul,norm_mul,mul_right_comm C]
  exact mul_le_mul hj (mul_le_mul
    ((hM _ (subset_tsupport ψ (left_ne_zero_of_mul (right_ne_zero_of_mul hw)))).trans
      (le_abs_self _))
    ((hL _ (subset_tsupport τ (right_ne_zero_of_mul (right_ne_zero_of_mul hw)))).trans
      (le_abs_self _)) (norm_nonneg _) (abs_nonneg _))
    (by positivity) ((norm_nonneg _).trans hj)

lemma cutoff_scales {ψ τ : E N → ℂ} (hc : HasCompactSupport ψ)
    (hz : 0 ∉ tsupport ψ) (htc : HasCompactSupport τ) :
    ∃ L : ℝ, ∀ z : ℝ, ∀ w, ψ w * τ (z • w) ≠ 0 → ‖z‖ ≤ L := by
  let f := fun q : E N × E N => ‖q.2‖ / ‖q.1‖
  have h : ContinuousOn f (tsupport ψ ×ˢ tsupport τ) :=
    continuous_snd.norm.continuousOn.div continuous_fst.norm.continuousOn
      (fun q hq => norm_ne_zero_iff.mpr (fun e => hz (e ▸ hq.1)))
  obtain ⟨L,hL⟩ := (hc.prod htc).exists_bound_of_continuousOn h
  refine ⟨L,?_⟩
  intro z w hw
  have a := subset_tsupport ψ (left_ne_zero_of_mul hw)
  have b := subset_tsupport τ (right_ne_zero_of_mul hw)
  have hn : w ≠ 0 := fun e => hz (e ▸ a)
  specialize hL (w,z • w) ⟨a,b⟩
  simpa [f,norm_smul,mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hn)] using hL


theorem shell_polynomial (hd : Γ ⊆ diagonal D) (h : IsCleanPhase Ω φ e Γ)
    (ha : phaseSymbol Set.univ m a) (hl : angularLocalization Ω a)
    {ψ τ : E N → ℂ} (hp : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hz : 0 ∉ tsupport ψ) (ht : ContDiff ℝ ∞ τ) (htc : HasCompactSupport τ)
    {X : Set (E n)} (hx : IsCompact X) (t : ℝ) :
    ∃ C d : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r → ∀ x ∈ X, ∀ η : E n, ∀ z : ℝ,
      ‖integralPhase (shellPhase D φ) (shellAmplitude D a ψ τ) r (scaledParam x η r z)‖ ≤
        C * r ^ t * rho η ^ d := by
  obtain ⟨δ,hδ,b⟩ := high_shell D hd h ha hl hp hc hz ht
  obtain ⟨L,hL⟩ := cutoff_scales hc hz htc
  let B : Set (ShellParam n) :=
    (X ×ˢ Metric.closedBall 0 (δ/2)) ×ˢ Metric.closedBall 0 L
  have hb : IsCompact B := (hx.prod (isCompact_closedBall _ _)).prod (isCompact_closedBall _ _)
  have j := b B hb (fun p hp => (show ‖p.1.2‖ ≤ δ/2 by
    simpa [Metric.mem_closedBall] using hp.1.2).trans_lt (by linarith)) t 0
  rw [Jet] at j
  obtain ⟨_,C,hC,bc⟩ := j
  obtain ⟨M,hM,bm⟩ := shell_absolute D h.1 ha hl hp hc hz ht htc
  let d := max (m-t) 0
  have hd0 : 0 ≤ d := le_max_right _ _
  have hd1 : m ≤ t+d := by have : m-t ≤ d := le_max_left _ _; linarith
  let F := M * (2/δ)^d
  have hF : 0 ≤ F := by unfold F; positivity
  refine ⟨max C F,d,le_max_of_le_left hC,?_⟩
  intro r hr x hx η z
  have rp : 0 < r := by linarith
  have hρ : 1 ≤ rho η := Real.one_le_sqrt.mpr (by simp)
  have hρ' : ‖η‖ ≤ rho η := Real.le_sqrt_of_sq_le (by simp)
  have hc0 : 0 ≤ max C F := le_max_of_le_left hC
  have he : ‖(scaledParam x η r z).1.2‖ = ‖η‖ / r := by
    simp [scaledParam,norm_smul,Real.norm_of_nonneg rp.le,div_eq_inv_mul]
  by_cases hs : ‖η‖ / r ≤ δ/2
  · by_cases hz' : ‖z‖ ≤ L
    · have hm : scaledParam x η r z ∈ B := by
        refine ⟨⟨hx,?_⟩,?_⟩
        · rw [Metric.mem_closedBall,dist_zero_right,he]
          exact hs
        · simpa [Metric.mem_closedBall,scaledParam] using hz'
      exact (bc r hr _ hm).trans ((mul_le_mul_of_nonneg_right (le_max_left C F)
        (Real.rpow_nonneg rp.le t)).trans (le_mul_of_one_le_right (by positivity)
          (Real.one_le_rpow hρ hd0)))
    · have hzero (w : E N) : ψ w * τ (z • w) = 0 := by_contra fun hn => hz' (hL z w hn)
      simp only [integralPhase,shellAmplitude,scaledParam,hzero,mul_zero,integral_zero,norm_zero]
      have := zero_lt_one.trans_le hρ
      positivity
  · have bound : r ≤ 2/δ * rho η := by
      have := (lt_div_iff₀ rp).mp (lt_of_not_ge hs)
      rw [div_mul_eq_mul_div,le_div_iff₀ hδ]
      nlinarith
    apply (bm r hr _).trans
    calc
      M * r ^ m ≤ M * r ^ (t+d) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr hd1) hM
      _ ≤ M * (r ^ t * (2/δ * rho η)^d) := by
        rw [Real.rpow_add rp]
        gcongr
      _ = F * r ^ t * rho η ^ d := by
        rw [Real.mul_rpow (by positivity) (by linarith)]
        unfold F
        ring
      _ ≤ _ := by
        have := zero_lt_one.trans_le hρ
        gcongr
        exact le_max_right _ _
variable (D : E (n+n) ≃L[ℝ] E n × E n)

def rescaled (φ : E (n+n) × E N → ℝ) (a : E (n+n) × E N → ℂ)
    (ψ τ : E N → ℂ) (r : ℝ) (p : ShellParam n) (w : E n × E N) :=
  osc (shellPhase D φ) r (p,w) * shellAmplitude D a ψ τ r (p,w)

lemma rescaled_good (h : IsPhase Ω φ)
    (ha : phaseSymbol Set.univ m a) (hl : angularLocalization Ω a)
    {ψ τ : E N → ℂ} (hp : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hz : 0 ∉ tsupport ψ) (ht : ContDiff ℝ ∞ τ)
    {r : ℝ} (hr : 1 ≤ r) (p : ShellParam n) :
    Continuous (rescaled D φ a ψ τ r p) ∧ HasCompactSupport (rescaled D φ a ψ τ r p) := by
  obtain ⟨T,hT,hs,hsup⟩ := shell_compact hl h.1 hc hz
  have hk := shell_domain D hT (isCompact_closedBall p 1)
  have j := shell_jet D ha hp ht hk (fun q hq => (h.1.2 _ (hs hq.2)).1) 0
  let g := fun q => osc (shellPhase D φ) r q * shellAmplitude D a ψ τ r q
  have c := fiber (p := p) (g := g) hk
    (fun q hq => (osc_smooth (shellPhase_smooth D h (hs hq.2)) r).mul (j.smooth hr hq)) (by
      intro w hw
      filter_upwards [(shellMap_smooth D).continuous.continuousAt
        (hT.isClosed.isOpen_compl.mem_nhds (show shellMap D (p,w) ∈ Tᶜ from
          fun he => hw ⟨Metric.mem_closedBall_self zero_le_one,he⟩))] with z hz'
      change g z = 0
      apply mul_eq_zero_of_right
      by_contra hn
      exact hz' (hsup r hr _ (left_ne_zero_of_mul hn)
        (left_ne_zero_of_mul (right_ne_zero_of_mul hn))))
  exact ⟨c.1.continuous,c.2.1⟩

def original (φ : E (n+n) × E N → ℝ) (a : E (n+n) × E N → ℂ)
    (τ : E N → ℂ) (ε : ℝ) (x η : E n) (w : E n × E N) :=
  Complex.exp (Complex.I * (jointPhase D φ x (InnerProductSpace.toDual ℝ (E n) η) w : ℂ)) *
    (a (embedY D x w) * τ (ε • w.2))

lemma rescaled_eq (h : IsPhase Ω φ) (hl : angularLocalization Ω a)
    {ψ : E N → ℂ} (hc : HasCompactSupport ψ) (hz : 0 ∉ tsupport ψ)
    (τ : E N → ℂ) (ε : ℝ) (x η : E n) {r : ℝ} (hr : 1 ≤ r) (w : E n × E N) :
    rescaled D φ a ψ τ r (scaledParam x η r (ε*r)) (w.1,r⁻¹ • w.2) =
      original D φ a τ ε x η w * ψ (r⁻¹ • w.2) := by
  have rp : 0 < r := by linarith
  let q := embedY D x (w.1,r⁻¹ • w.2)
  have eq : dilate r q = embedY D x w := by
    change (q.1,r • (r⁻¹ • w.2)) = _
    rw [smul_inv_smul₀ rp.ne']
    rfl
  have ez : (ε*r) • (r⁻¹ • w.2) = ε • w.2 := by rw [mul_smul,smul_inv_smul₀ rp.ne']
  unfold rescaled shellAmplitude shellPhase shellMap scaledParam original osc jointPhase
  dsimp only
  rw [show ((embedY D x (w.1,r⁻¹ • w.2)).1,r • (embedY D x (w.1,r⁻¹ • w.2)).2) = embedY D x w from eq,ez]
  by_cases hn : a (embedY D x w) = 0
  · simp [hn]
  by_cases hw : ψ (r⁻¹ • w.2) = 0
  · simp [hw]
  obtain ⟨T,_,hs,hm⟩ := shell_compact hl h.1 hc hz
  have hq := hs (hm r hr q (by rwa [eq]) hw)
  have e : φ (embedY D x w) = r * φ (embedY D x (w.1,r⁻¹ • w.2)) :=
    (congrArg φ eq.symm).trans (h.2.2 _ hq r rp)
  rw [e,smul_apply,smul_eq_mul]
  push_cast
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast rp.ne'
  rw [show ∀ a b : ℂ, Complex.I * r * (a + (r : ℂ)⁻¹ * b) =
    Complex.I * (r * a + b) from fun a b => by field_simp]
  ring


lemma term_eq (h : IsPhase Ω φ)
    (ha : phaseSymbol Set.univ m a) (hl : angularLocalization Ω a)
    {ψ τ : E N → ℂ} (hp : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hz : 0 ∉ tsupport ψ) (ht : ContDiff ℝ ∞ τ) (ε : ℝ) (x η : E n) (j : ℕ) :
    let f := fun w => original D φ a τ ε x η w * ψ (((2:ℝ)^j)⁻¹ • w.2)
    Integrable f ∧ (∫ w, f w) = term D φ a ψ τ ε x η j := by
  let r := (2:ℝ)^j
  have hr : 1 ≤ r := one_le_pow₀ (by norm_num)
  have rp : 0 < r := by linarith
  let g := rescaled D φ a ψ τ r (scaledParam x η r (ε*r))
  obtain ⟨hg,hcg⟩ := rescaled_good D h ha hl hp hc hz ht hr (scaledParam x η r (ε*r))
  let F := fun w : E n × E N => g (w.1,r⁻¹ • w.2)
  have hi : Integrable F (volume.prod volume) := by
    apply (hg.comp (show Continuous (fun w : E n × E N => (w.1,r⁻¹ • w.2)) by fun_prop)).integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (hcg.image (show Continuous
      (fun w : E n × E N => (w.1,r • w.2)) by fun_prop))
    intro w hw
    exact ⟨_,subset_tsupport g (show g (w.1,r⁻¹ • w.2) ≠ 0 from hw),by simp [smul_inv_smul₀ rp.ne']⟩
  dsimp only
  rw [show (fun w => original D φ a τ ε x η w * ψ (((2:ℝ)^j)⁻¹ • w.2)) = F from
    funext fun w => (rescaled_eq D h hl hc hz τ ε x η hr w).symm]
  refine ⟨hi,?_⟩
  change (∫ w, F w ∂volume.prod volume) = (r^N) • ∫ w, g w ∂volume.prod volume
  rw [integral_prod _ hi,integral_prod _ (hg.integrable_of_hasCompactSupport hcg),← integral_smul]
  apply integral_congr_ae
  filter_upwards with y
  simpa [F,finrank_euclideanSpace_fin,abs_of_pos (pow_pos rp N),E] using
    Measure.integral_comp_inv_smul volume (fun t => g (y,t)) r


lemma annulus_good {χ : E N → ℂ} (hχ : FrequencyCutoff χ) :
    ContDiff ℝ ∞ (annulus χ) ∧ HasCompactSupport (annulus χ) ∧ 0 ∉ tsupport (annulus χ) := by
  have h := hχ.1
  refine ⟨by unfold annulus; fun_prop,?_,?_⟩
  · apply HasCompactSupport.sub _ hχ.2.1
    apply HasCompactSupport.of_support_subset_isCompact
      (hχ.2.1.image (show Continuous (fun w : E N => (2:ℝ) • w) by fun_prop))
    intro w hw
    exact ⟨_,subset_tsupport χ (show χ ((2:ℝ)⁻¹ • w) ≠ 0 from hw),by
      exact smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0) w⟩
  apply notMem_tsupport_iff_eventuallyEq.mpr
  have e : Tendsto (fun w : E N => (2:ℝ)⁻¹ • w) (𝓝 0) (𝓝 0) := by
    simpa using (show
      Continuous (fun w : E N => (2:ℝ)⁻¹ • w) by fun_prop).tendsto 0
  filter_upwards [e.eventually hχ.2.2,hχ.2.2] with w a b
  simp [annulus,a,b]

lemma small_window (ha : ∀ᶠ t in 𝓝 (0 : E N), ∀ z, a (z,t) = 0) :
    ∃ χ : E N → ℂ, FrequencyCutoff χ ∧ ∀ q, a q * χ q.2 = 0 := by
  obtain ⟨δ,hd,h⟩ := Metric.eventually_nhds_iff.mp ha
  let b : ContDiffBump (0 : E N) := ⟨δ/2,δ,by positivity,by linarith⟩
  refine ⟨fun w => ↑(b w),⟨Complex.ofRealCLM.contDiff.comp b.contDiff,
    b.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp),?_⟩,?_⟩
  · filter_upwards [Metric.closedBall_mem_nhds (0 : E N) b.rIn_pos] with w hw
    simp [b.one_of_mem_closedBall hw]
  rintro ⟨x,w⟩
  rcases lt_or_ge (dist w 0) δ with e|e
  · simp [h e x]
  simp [b.zero_of_le_dist e]

lemma window_uniform {χ ψ : E N → ℂ} (hχ : FrequencyCutoff χ) (hp : HasCompactSupport ψ) :
    ∀ᶠ r : ℝ in 𝓝 0, ∀ w, ψ w ≠ 0 → χ (r • w) = 1 := by
  obtain ⟨δ,hd,h⟩ := Metric.eventually_nhds_iff.mp hχ.2.2
  obtain ⟨C,hC⟩ := hp.exists_bound_of_continuousOn
    (show ContinuousOn (fun w => w) (tsupport ψ) from continuousOn_id)
  have ht : Tendsto (fun r : ℝ => ‖r‖ * C) (𝓝 0) (𝓝 0) := by
    simpa using! (continuous_norm.mul continuous_const :
      Continuous (fun r : ℝ => ‖r‖ * C)).tendsto 0
  filter_upwards [ht.eventually (gt_mem_nhds hd)] with r hr
  intro w hw
  apply h
  rw [dist_zero_right,norm_smul]
  exact (mul_le_mul_of_nonneg_left (hC _ (subset_tsupport ψ hw)) (norm_nonneg r)).trans_lt hr

lemma telescope (χ : E N → ℂ) (w : E N) (k : ℕ) :
    ∑ j ∈ Finset.range k, annulus χ (((2:ℝ)^j)⁻¹ • w) = χ (((2:ℝ)^k)⁻¹ • w) - χ w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,ih,annulus,smul_smul,pow_succ,mul_inv_rev]
    ring

lemma term_bound (hd : Γ ⊆ diagonal D) (h : IsCleanPhase Ω φ e Γ)
    (ha : phaseSymbol Set.univ m a) (hl : angularLocalization Ω a)
    {χ τ : E N → ℂ} (hχ : FrequencyCutoff χ) (ht : FrequencyCutoff τ)
    {X : Set (E n)} (hx : IsCompact X) :
    ∃ C d : ℝ, 0 ≤ C ∧ ∀ x ∈ X, ∀ η : E n, ∀ ε : ℝ, ∀ j : ℕ,
      ‖term D φ a (annulus χ) τ ε x η j‖ ≤ C * rho η ^ d * ((2:ℝ)⁻¹)^j := by
  obtain ⟨hp,hc,hz⟩ := annulus_good hχ
  obtain ⟨C,d,hC,b⟩ := shell_polynomial D hd h ha hl hp hc hz ht.1 ht.2.1 hx (-(N:ℝ)-1)
  refine ⟨C,d,hC,?_⟩
  intro x hx η ε j
  let r := (2:ℝ)^j
  have rp : 0 < r := by unfold r; positivity
  unfold term
  rw [norm_smul,Real.norm_of_nonneg (pow_nonneg rp.le N)]
  apply (mul_le_mul_of_nonneg_left (b r (one_le_pow₀ (by norm_num)) x hx η (ε*r))
    (pow_nonneg rp.le N)).trans
  rw [Real.rpow_sub rp,Real.rpow_neg rp.le,Real.rpow_natCast,Real.rpow_one,inv_pow (2:ℝ)]
  change r^N * (C * ((r^N)⁻¹ / r) * rho η ^ d) ≤ C * rho η ^ d * r⁻¹
  exact le_of_eq (by field_simp)

lemma term_limit
    {χ τ : E N → ℂ} (hχ : FrequencyCutoff χ) (ht : FrequencyCutoff τ)
    (x η : E n) (j : ℕ) :
    Tendsto (fun ε => term D φ a (annulus χ) τ ε x η j) (𝓝[>] 0)
      (𝓝 (term D φ a (annulus χ) τ 0 x η j)) := by
  obtain ⟨hp,hc,hz⟩ := annulus_good hχ
  have he : Tendsto (fun ε : ℝ => ε*2^j) (𝓝[>] 0) (𝓝 0) := by
    simpa using! (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0:ℝ))
      ((show Continuous (fun ε : ℝ => ε*2^j) by fun_prop).tendsto 0))
  apply tendsto_const_nhds.congr'
  filter_upwards [he.eventually (window_uniform ht hc)] with ε hε
  unfold term integralPhase
  congr 1
  apply integral_congr_ae
  filter_upwards with w
  by_cases hw : annulus χ w.2 = 0
  · simp [shellAmplitude,hw]
  simp [shellAmplitude,scaledParam,osc,shellPhase,shellMap,hε _ hw,ht.2.2.self_of_nhds]

lemma sum_original (h : IsPhase Ω φ)
    (ha : phaseSymbol Set.univ m a) (hl : angularLocalization Ω a)
    {χ τ : E N → ℂ} (hχ : FrequencyCutoff χ) (ht : FrequencyCutoff τ)
    (hz : ∀ q, a q * χ q.2 = 0) {ε : ℝ} (he : ε ≠ 0) (x η : E n)
    (hs : Summable (term D φ a (annulus χ) τ ε x η)) :
    (∫ y, ∫ w, original D φ a τ ε x η (y,w)) =
      ∑' j, term D φ a (annulus χ) τ ε x η j := by
  have e : Tendsto (fun k : ℕ => ((2:ℝ)^k)⁻¹ * ε⁻¹) atTop (𝓝 0) := by
    simpa [inv_pow] using! (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num)).mul_const ε⁻¹
  obtain ⟨hp,hc,hn⟩ := annulus_good hχ
  apply tendsto_nhds_unique _ hs.hasSum.tendsto_sum_nat
  apply tendsto_const_nhds.congr'
  filter_upwards [e.eventually (window_uniform hχ ht.2.1)] with k hk
  let F := fun (j : ℕ) (w : E n × E N) =>
    original D φ a τ ε x η w * annulus χ (((2:ℝ)^j)⁻¹ • w.2)
  have hi (j) (_ : j ∈ Finset.range k) : Integrable (F j) (volume.prod volume) :=
    (term_eq D h ha hl hp hc hn ht.1 ε x η j).1
  have eq : original D φ a τ ε x η = fun w => ∑ j ∈ Finset.range k, F j w := by
    funext w
    unfold F
    rw [← Finset.mul_sum,telescope]
    by_cases hw : τ (ε • w.2) = 0
    · simp [original,hw]
    have ew := hk _ hw
    rw [mul_smul,inv_smul_smul₀ he] at ew
    rw [ew]
    have z : a (embedY D x w) * χ w.2 = 0 := hz _
    unfold original
    linear_combination Complex.exp (Complex.I * (jointPhase D φ x
      (InnerProductSpace.toDual ℝ (E n) η) w : ℂ)) * τ (ε • w.2) * z
  rw [eq,← integral_prod _ (integrable_finsetSum _ hi),integral_finsetSum _ hi]
  exact Finset.sum_congr rfl fun j _ => (term_eq D h ha hl hp hc hn ht.1 ε x η j).2

/-- Sum the rescaled shells before removing the external cutoff. The same
geometric majorant works for all cutoff scales, including zero. -/
theorem shell_limit : Expected.shell_limit := by
  intro n N l m S φ a Γ D _hn _hD hd hf hz τ ht
  have h := hf.1.2.1
  have ha := hf.1.2.2.1.1
  have hl := hf.1.2.2.2.1
  constructor
  · apply small_window
    filter_upwards [hz] with t hzero
    exact fun z => hzero (D z)
  intro χ hχ hzero
  let F := fun (x η : E n) (ε : ℝ) =>
    term D (φ ∘ liftBase D) (a ∘ liftBase D) (annulus χ) τ ε x η
  have geo := summable_geometric_of_lt_one (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num)
  have hs (x η : E n) (ε : ℝ) : Summable (F x η ε) := by
    obtain ⟨C,d,_,b⟩ := term_bound D hd h ha hl hχ ht (isCompact_singleton (x := x))
    exact (geo.mul_left (C * rho η ^ d)).of_norm_bounded (b x rfl η ε)
  have repr (ε : ℝ) (he : ε ≠ 0) (x η : E n) :
      partialTransform (phaseCutoffKernel φ a τ ε) (x,η) =
        phaseFactor (n+n) N * ∑' j, F x η ε j := by
    rw [partial_formula D,show F x η ε =
      term D (φ ∘ liftBase D) (a ∘ liftBase D) (annulus χ) τ ε x η from rfl,
      ← sum_original D h.1 ha hl hχ ht hzero he x η (hs x η ε)]
    simp only [original,Function.comp_apply,embedY,liftBase,D.apply_symm_apply]
  refine ⟨fun x η => (hs x η 0).norm,?_,?_⟩
  · intro X hx
    obtain ⟨C,d,hC,b⟩ := term_bound D hd h ha hl hχ ht hx
    refine ⟨‖phaseFactor (n+n) N‖ * C * 2,d,by positivity,?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε he
    intro x hx η
    rw [repr ε (ne_of_gt he),norm_mul]
    apply (mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm (hs x η ε).norm).trans
      ((hs x η ε).norm.tsum_le_tsum (b x hx η ε) (geo.mul_left (C * rho η ^ d))))
      (norm_nonneg _)).trans
    rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num)]
    exact le_of_eq (by ring)
  · rintro ⟨x,η⟩
    obtain ⟨C,d,_,b⟩ := term_bound D hd h ha hl hχ ht (isCompact_singleton (x := x))
    have lim := tendsto_tsum_of_dominated_convergence (f := F x η) (g := F x η 0)
      (geo.mul_left (C * rho η ^ d)) (term_limit D hχ ht x η)
      (Eventually.of_forall (b x rfl η))
    apply (lim.const_mul (phaseFactor (n+n) N)).congr'
    filter_upwards [self_mem_nhdsWithin] with ε he
    exact (repr ε (ne_of_gt he) x η).symm

end
end JointExpansions.AN19.Bolker.DiagonalPsi
