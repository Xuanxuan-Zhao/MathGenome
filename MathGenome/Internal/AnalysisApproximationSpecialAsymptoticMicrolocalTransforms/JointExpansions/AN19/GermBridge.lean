import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.GermBridge
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C02_NOETHERIAN
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.SpaceCharts

noncomputable section
open Filter Topology FourVolumes.AN05 FourVolumes.AN05.GermSeries
universe u
namespace JointExpansions.AN19
open GermSpec
set_option maxHeartbeats 800000

theorem localGerms : GermSpec.localGerms :=
  fun n => ⟨(isNoetherianRing_iff_ideal_fg _).2 (germNoetherian n), inferInstance⟩

theorem chartGerms : GermSpec.chartGerms.{u} := by
  intro X A O n e x hx
  obtain ⟨E,hE⟩ := SpaceCharts.manifoldStalk O e.val e.property x hx
  let T := RingEquiv.ofRingHom (translateGerm (e.val x) 0) (translateGerm 0 (e.val x))
    (RingHom.ext (SpaceCharts.translate_cancel _ _))
    (RingHom.ext (SpaceCharts.translate_cancel _ _))
  let D := E.trans T
  let := (localGerms n).1
  let := D.toRingHom.domain_nontrivial
  refine ⟨isNoetherianRing_of_ringEquiv _ D.symm,
    IsLocalRing.of_surjective' D.symm.toRingHom D.symm.surjective, D, ?_⟩
  intro U h s g hg
  have H := hE U h s g hg
  generalize TopCat.Presheaf.germ O.ring.obj U x h s = t at *
  change (translateGerm _ _ (E t)).val = _
  generalize E t = a at *
  rcases a with ⟨a,ha⟩
  change a = _ at H
  subst a
  exact Germ.coe_eq.mpr (show (fun z => g (z - 0 + e.val x)) =ᶠ[𝓝 0]
    (fun z => g (z + e.val x)) from Eventually.of_forall fun z => by simp)

namespace FiberSeries
variable {n m : ℕ}

def base (n m : ℕ) (z : Cn (n+m)) : Cn n := fun i => z (i.castAdd m)
def vert (n m : ℕ) (z : Cn (n+m)) : Cn m := fun j => z (Fin.natAdd n j)

lemma tends (n m : ℕ) : Tendsto (base n m) (𝓝 0) (𝓝 0) :=
  (show Continuous (base n m) by unfold base; fun_prop).tendsto 0

def liftBase (n m : ℕ) : Rn n →+* Rn (n+m) where
  toFun a := ⟨a.val.compTendsto _ (tends n m), by
    obtain ⟨f,⟨U,o,h,F⟩,ha⟩ := a.property
    rw [← ha]
    have p : IsOpen (base n m ⁻¹' U) := o.preimage (by unfold base; fun_prop)
    exact ⟨f ∘ base n m,⟨_,p,h,(holomorphicIff p).2 ((powerDifferentiable F).comp
      (by unfold base; fun_prop) (fun _ hz => hz))⟩,rfl⟩⟩
  map_zero' := Subtype.ext rfl
  map_one' := Subtype.ext rfl
  map_add' := by
    rintro ⟨_,f,_,rfl⟩ ⟨_,g,_,rfl⟩
    exact Subtype.ext rfl
  map_mul' := by
    rintro ⟨_,f,_,rfl⟩ ⟨_,g,_,rfl⟩
    exact Subtype.ext rfl

lemma inj (β : MultiIndex m) : Function.Injective (fun α : MultiIndex n => Fin.append α β) := by
  intro α γ h
  funext i
  simpa using congrFun h (i.castAdd m)

lemma slice_bound (u : Rn (n+m)) :
    ∃ t : Polyradius n, ∀ β : MultiIndex m, Summable (fun α : MultiIndex n =>
      ‖coeff (n+m) u (Fin.append α β)‖ * radiusPow t α) := by
  obtain ⟨_,_,F⟩ := rep u
  obtain ⟨r,H⟩ := localSeries F
  obtain ⟨s,hs,_⟩ := Power.inside (discZero r)
  let t : Polyradius n := ⟨fun i => s.val (i.castAdd m), fun _ => s.property _⟩
  refine ⟨t,fun β => ?_⟩
  let b := ∏ j : Fin m, s.val (Fin.natAdd n j) ^ β j
  have hb : 0 < b := Finset.prod_pos fun j _ => pow_pos (s.property _) _
  have S := ((H.1 s hs).comp_injective (inj (n := n) β)).div_const b
  apply S.congr
  intro α
  have eq : radiusPow s (Fin.append α β) = radiusPow t α * b := by
    simp [radiusPow, Fin.prod_univ_add, t, b]
  simp only [Function.comp_apply, eq, ← mul_assoc, mul_div_cancel_right₀ _ hb.ne']

lemma slice (u : Rn (n+m)) (β : MultiIndex m) :
    ∃ a : Rn n, ∀ α, coeff n a α = coeff (n+m) u (Fin.append α β) := by
  obtain ⟨_,H⟩ := slice_bound (n := n) (m := m) u
  obtain ⟨a,e⟩ := realize (c := fun α => coeff (n+m) u (Fin.append α β)) (H β)
  exact ⟨a,congrFun e⟩

def leftPart (n m : ℕ) (γ : MultiIndex (n+m)) : MultiIndex n := fun i => γ (i.castAdd m)
def rightPart (n m : ℕ) (γ : MultiIndex (n+m)) : MultiIndex m := fun i => γ (Fin.natAdd n i)

lemma product_val (n : ℕ) (β : MultiIndex m) :
    (∏ j, fiberVar n j ^ β j : Rn (n+m)).val =
    (fun z => multiPow (vert n m z) β : Germ (𝓝 (0 : Cn (n+m))) ℂ) := by
  let R := Germ.coeRingHom (R := ℂ) (𝓝 (0 : Cn (n+m)))
  let p := fun j : Fin m => fun z : Cn (n+m) => z (Fin.natAdd n j)
  have e : (fun z => multiPow (vert n m z) β) = ∏ j, p j ^ β j := by
    funext z
    simp [Finset.prod_apply,p,multiPow,vert]
  rw [e]
  change (germRing _).subtype _ = R _
  simp only [map_prod,map_pow]
  rfl

lemma term (a : Rn n) (β : MultiIndex m) (γ : MultiIndex (n+m)) :
    coeff (n+m) (liftBase n m a * ∏ j, fiberVar n j ^ β j) γ =
      if rightPart n m γ = β then coeff n a (leftPart n m γ) else 0 := by
  let d := fun δ => if rightPart n m δ = β then coeff n a (leftPart n m δ) else 0
  suffices h : Represents (liftBase n m a * ∏ j, fiberVar n j ^ β j) d from
    congrFun ((rep _).unique h) γ
  obtain ⟨f,e,F⟩ := rep a
  refine ⟨fun z => f (base n m z) * multiPow (vert n m z) β, ?_, ?_⟩
  · change _ = (liftBase n m a).val * (∏ j, fiberVar n j ^ β j : Rn (n+m)).val
    rw [product_val]
    change _ = a.val.compTendsto _ (tends n m) * _
    rw [← e]
    rfl
  · filter_upwards [(tends n m).eventually F] with z hz
    apply ((inj (n := n) β).hasSum_iff ?_).mp
    · apply (hz.mul_right (multiPow (vert n m z) β)).congr_fun
      intro α
      have er : rightPart n m (Fin.append α β) = β := by funext i; simp [rightPart]
      have el : leftPart n m (Fin.append α β) = α := by funext i; simp [leftPart]
      simp [d,er,el,multiPow,Fin.prod_univ_add,base,vert,mul_assoc]
    · intro δ h
      have ne : rightPart n m δ ≠ β := by
        rintro rfl
        exact h ⟨leftPart n m δ,Fin.append_castAdd_natAdd⟩
      simp [d,ne]

lemma below_mem {N : ℕ} {β : MultiIndex m} (h : ∑ j, β j < N) : β ∈ below m N := by
  refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_, h⟩
  exact lt_of_le_of_lt (Finset.single_le_sum (f := β) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)) h

def degree (n m : ℕ) (γ : MultiIndex (n+m)) := ∑ j, rightPart n m γ j

lemma degree_add (γ : MultiIndex (n+m)) (j : Fin m) :
    degree n m (γ + step (Fin.natAdd n j)) = degree n m γ + 1 := by
  simp [degree,rightPart,step,Finset.sum_add_distrib]

/-- For each fiber direction remove precisely the terms divisible by that
coordinate. Division lowers the required order by one. -/
lemma tail (n m N : ℕ) (u : Rn (n+m))
    (h : ∀ γ, degree n m γ < N → coeff (n+m) u γ = 0) :
    u ∈ fiberIdeal n m ^ N := by
  induction N generalizing u with
  | zero => simp
  | succ N ih =>
    have support : ∀ γ, coeff (n+m) u γ ≠ 0 →
        ∃ j ∈ (Finset.univ : Finset (Fin m)), 0 < γ (Fin.natAdd n j) := by
      intro γ hn
      by_contra! he
      apply hn
      apply h
      have e (j : Fin m) : γ (Fin.natAdd n j) = 0 := Nat.eq_zero_of_le_zero (he j (Finset.mem_univ j))
      simp [degree,rightPart,e]
    generalize (Finset.univ : Finset (Fin m)) = S at support
    induction S using Finset.induction_on generalizing u with
    | empty =>
      have e : u = 0 := by
        apply coeff_injective
        rw [map_zero]
        funext γ
        by_contra hn
        obtain ⟨j,hj,_⟩ := support γ hn
        simp at hj
      simp [e]
    | @insert j S _ rec =>
      let i := Fin.natAdd n j
      obtain ⟨v,hv⟩ := divide u i
      have low : v ∈ fiberIdeal n m ^ N := by
        apply ih
        intro γ hg
        rw [hv]
        apply h
        rw [show degree n m (γ + step i) = _ from degree_add γ j]
        omega
      have divPart : v * coordinateGerm i ∈ fiberIdeal n m ^ (N+1) := by
        rw [pow_succ]
        exact Ideal.mul_mem_mul low (Ideal.subset_span ⟨j,rfl⟩)
      have rest (γ) : coeff (n+m) (u - v * coordinateGerm i) γ =
          if 0 < γ i then 0 else coeff (n+m) u γ := by
        simp only [map_sub,Pi.sub_apply,coeff_mul,← step_le]
        split
        · rename_i l
          rw [hv,show γ - step i + step i = γ by ext k; exact Nat.sub_add_cancel (l k),sub_self]
        · rw [sub_zero]
      have rem : u - v * coordinateGerm i ∈ fiberIdeal n m ^ (N+1) := by
        apply rec
        · intro γ hg
          simp [rest,h γ hg]
        · intro γ hn
          rw [rest] at hn
          split at hn
          · contradiction
          · rename_i neg
            obtain ⟨k,hk,hpos⟩ := support γ hn
            exact ⟨k,(Finset.mem_insert.mp hk).resolve_left (by rintro rfl; exact neg hpos),hpos⟩
      simpa using (fiberIdeal n m ^ (N+1)).add_mem rem divPart

end FiberSeries
open FiberSeries

theorem fiberTaylor : GermSpec.fiberTaylor := by
  intro n m
  refine ⟨liftBase n m, ?_, ?_⟩
  · rintro ⟨a,ha⟩ f hf
    change _ = a at hf
    subst a
    rfl
  intro u
  choose c hc using slice (n := n) (m := m) u
  refine ⟨c,fun α β => hc β α,fun N => ?_⟩
  apply tail
  intro γ hg
  rw [map_sub,Pi.sub_apply,map_sum,Finset.sum_apply]
  simp only [term]
  rw [Finset.sum_eq_single_of_mem (rightPart n m γ) (below_mem hg)]
  · rw [ite_eq_left rfl,hc,show Fin.append (leftPart n m γ) (rightPart n m γ) = γ from
      Fin.append_castAdd_natAdd,sub_self]
  · intro β _ ne
    exact ite_eq_right (Ne.symm ne)

/-- The coefficient identity in fiberTaylor gives representatives on one
common base polydisc, with actual convergence near the zero section. -/
theorem fiberConvergence {n m : ℕ} (u : Rn (n+m)) (c : MultiIndex m → Rn n)
    (hc : ∀ α β, coeff n (c β) α = coeff (n+m) u (Fin.append α β)) :
    ∃ (t : Polyradius n) (g : MultiIndex m → Cn n → ℂ) (f : Cn (n+m) → ℂ),
      (f : Germ (𝓝 (0 : Cn (n+m))) ℂ) = u.val ∧
      (∀ β, HolomorphicOn (g β) (polydisc 0 t) ∧
        (g β : Germ (𝓝 (0 : Cn n)) ℂ) = (c β).val) ∧
      ∀ᶠ z in 𝓝 (0 : Cn (n+m)), HasSum
        (fun β => g β (base n m z) * multiPow (vert n m z) β) (f z) := by
  obtain ⟨f,e,F⟩ := rep u
  obtain ⟨t,H⟩ := slice_bound (n := n) (m := m) u
  let g := fun β (x : Cn n) => ∑' α, coeff n (c β) α * multiPow x α
  have series (β) : HasPolydiscSeries (g β) (coeff n (c β)) 0 t := by
    apply powerOfSum
    intro x hx
    rw [sub_zero]
    apply Summable.hasSum
    apply Summable.of_norm_bounded (H β)
    intro α
    rw [norm_mul,hc,multiPow,norm_prod]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro i _
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (by simpa using (hx i).le) _
  refine ⟨t,g,f,e,fun β => ⟨powerReexpand (series β),?_⟩,?_⟩
  · obtain ⟨p,ep,hp⟩ := rep (c β)
    rw [← ep]
    apply Germ.coe_eq.mpr
    filter_upwards [hp] with x hx
    exact hx.tsum_eq
  let E : MultiIndex m × MultiIndex n ≃ MultiIndex (n+m) := {
    toFun := fun p => Fin.append p.2 p.1
    invFun := fun γ => (rightPart n m γ,leftPart n m γ)
    left_inv := by
      rintro ⟨β,α⟩
      apply Prod.ext <;> funext i <;> simp [rightPart,leftPart]
    right_inv := fun _ => Fin.append_castAdd_natAdd }
  filter_upwards [F,(tends n m).eventually ((discOpen t).eventually_mem (discZero t))] with z hz ht
  apply (E.hasSum_iff.mpr hz).prod_fiberwise
  intro β
  apply (((series β).2 _ ht).mul_right (multiPow (vert n m z) β)).congr_fun
  intro α
  simp [show E (β,α) = Fin.append α β from rfl,hc,multiPow,Fin.prod_univ_add,base,vert,mul_assoc]

end JointExpansions.AN19
