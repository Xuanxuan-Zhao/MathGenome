import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Transverse
noncomputable section
namespace FourVolumes.EQ01.Transverse
open Spec FourVolumes.EQ01.Spatial.Spec Filter Topology
open scoped ContDiff
variable {n N : ℕ} {r : ℕ∞ω}
section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {p : E} {f g : E → F}

lemma regD (hr : ∞ ≤ r) (h : Reg r p f) (v : E) : Reg r p (D v f) := by
  have hle : r + 1 ≤ r := by
    rcases eq_or_ne r ω with h | h
    · subst r; simp
    · have : r = ∞ := le_antisymm (by
        obtain ⟨k,hk⟩ := WithTop.ne_top_iff_exists.mp h
        rw [← hk]; exact WithTop.coe_le_coe.mpr le_top) hr
      subst r; simp
  exact h.mono fun x hx => (hx.fderiv_right hle).clm_apply contDiffAt_const

lemma eqD (h : f =ᶠ[𝓝 p] g) (v : E) : D v f =ᶠ[𝓝 p] D v g :=
  (h.fderiv (𝕜 := ℝ)).mono fun _ hx => congrArg (fun L : E →L[ℝ] F => L v) hx

lemma regAdd (hf : Reg r p f) (hg : Reg r p g) : Reg r p (f + g) :=
  (hf.and hg).mono fun _ h => h.1.add h.2

lemma regSmul {c : E → ℝ} (hc : Reg r p c) (hf : Reg r p f) : Reg r p (c • f) :=
  (hc.and hf).mono fun _ h => h.1.smul h.2

lemma smooth (hr : ∞ ≤ r) (h : Reg r p f) : Reg ∞ p f :=
  h.mono fun _ hx => hx.of_le hr

lemma swap (h : Reg ∞ p f) (v w : E) : D v (D w f) =ᶠ[𝓝 p] D w (D v f) := by
  filter_upwards [h] with x hx
  have hd := (hx.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have aux (a b : E) : D a (D b f) x = fderiv ℝ (fderiv ℝ f) x a b := by
    unfold D
    rw [(hd.hasFDerivAt.clm_apply (hasFDerivAt_const b x)).fderiv]
    simp
  rw [aux, aux]
  exact hx.isSymmSndFDerivAt (by simp) v w
end

variable {p : Space n} {q : Chart n} {u : Chart n → Vec N}

lemma incl (p : Space n) : Tendsto (fun x => (x,(0 : ℝ))) (𝓝 p) (𝓝 (p,0)) :=
  tendsto_id.prodMk_nhds tendsto_const_nhds

lemma regTr {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Chart n → F} (h : Reg r (p,0) f) : Reg r p (tr f) := by
  filter_upwards [(incl p).eventually h] with x hx
  exact hx.comp x (contDiffAt_id.prodMk contDiffAt_const)

def horizontal (w : List (Fin n)) (u : Chart n → Vec N) :=
  w.foldr (fun i g => D (X i) g) u

lemma horReg (hu : Reg ∞ q u) (w : List (Fin n)) : Reg ∞ q (horizontal w u) := by
  induction w with
  | nil => exact hu
  | cons i w ih => exact regD le_rfl ih (X i)

lemma normReg (hu : Reg ∞ q u) (l : ℕ) : Reg ∞ q ((D (T n))^[l] u) := by
  induction l with
  | zero => exact hu
  | succ l ih => rw [Function.iterate_succ_apply']; exact regD le_rfl ih _

lemma commute (hu : Reg ∞ q u) (w : List (Fin n)) :
    D (T n) (horizontal w u) =ᶠ[𝓝 q] horizontal w (D (T n) u) := by
  induction w with
  | nil => exact EventuallyEq.rfl
  | cons i w ih => exact (swap (horReg hu w) (T n) (X i)).trans (eqD ih (X i))

lemma restrictHor (hu : Reg ∞ (p,0) u) (w : List (Fin n)) :
    tr (horizontal w u) =ᶠ[𝓝 p] tang w (tr u) := by
  induction w with
  | nil => exact EventuallyEq.rfl
  | cons i w ih =>
    refine EventuallyEq.trans ?_ (eqD ih (e i))
    filter_upwards [(incl p).eventually (horReg hu w)] with x hx
    have hd := (hx.differentiableAt (by simp)).hasFDerivAt
    have hc := hd.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (0 : ℝ) x))
    change D (X i) (horizontal w u) (x,0) =
      fderiv ℝ (horizontal w u ∘ fun y => (id y, (0 : ℝ))) x (e i)
    rw [hc.fderiv]
    simp [D, X]

def ambient (u : Chart n → Vec N) : Row n → Chart n → Vec N
| .zero => 0
| .term c l w => c • horizontal w ((D (T n))^[l] u)
| .add s t => ambient u s + ambient u t

variable {j : ℕ} {s : Row n} {b : Chart n → ℝ} {a : Fin n → Chart n → ℝ}

lemma ambientReg (hr : ∞ ≤ r) (hs : Good r q j s) (hu : Reg ∞ q u) :
    Reg ∞ q (ambient u s) := by
  induction s with
  | zero => exact Eventually.of_forall fun _ => contDiffAt_const
  | term c l w => exact regSmul (smooth hr hs.1) (horReg (normReg hu l) w)
  | add s t ih ik => exact regAdd (ih hs.1) (ik hs.2)

lemma restrictRow (hu : Reg ∞ (p,0) u) (s : Row n) :
    tr (ambient u s) =ᶠ[𝓝 p] lower (normal u) s := by
  induction s with
  | zero => exact EventuallyEq.rfl
  | term c l w =>
    exact (EventuallyEq.refl _ (tr c)).smul (restrictHor (normReg hu l) w)
  | add s t ih ik => exact ih.add ik

abbrev Op (n N : ℕ) := (Chart n → Vec N) → Chart n → Vec N

def Rep (r : ℕ∞ω) (q : Chart n) (j : ℕ) (F : Op n N) :=
  ∃ s, Good r q j s ∧ ∀ u, Reg ∞ q u → F u =ᶠ[𝓝 q] ambient u s

variable {F G : Op n N}

lemma repAdd (hf : Rep r q j F) (hg : Rep r q j G) :
    Rep r q j (fun u => F u + G u) := by
  obtain ⟨s,hs,fs⟩ := hf
  obtain ⟨t,ht,gt⟩ := hg
  exact ⟨.add s t, ⟨hs,ht⟩, fun u hu => (fs u hu).add (gt u hu)⟩

lemma repZero : Rep r q j (fun _ : Chart n → Vec N => 0) :=
  ⟨.zero, trivial, fun _ _ => EventuallyEq.rfl⟩

lemma repSum (H : Fin n → Op n N) (h : ∀ i, Rep r q j (H i)) (I : Finset (Fin n)) :
    Rep r q j (fun u => ∑ i ∈ I, H i u) := by
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact repZero
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact repAdd (h i) ih

lemma repTerm {c : Chart n → ℝ} (hc : Reg r q c) (l : ℕ) (w : List (Fin n))
    (hl : l < j) (hw : w.length + l ≤ j) :
    Rep r q j (fun u : Chart n → Vec N => c • horizontal w ((D (T n))^[l] u)) :=
  ⟨.term c l w, ⟨hc,hl,hw⟩, fun _ _ => EventuallyEq.rfl⟩

lemma transfer (hg : Rep r q j G) (h : ∀ u, Reg ∞ q u → F u =ᶠ[𝓝 q] G u) :
    Rep r q j F := by
  obtain ⟨s,hs,gs⟩ := hg
  exact ⟨s,hs,fun u hu => (h u hu).trans (gs u hu)⟩

lemma fieldEq {v : Chart n → Vec N} (h : u =ᶠ[𝓝 q] v) (b : Chart n → ℝ) (a : Fin n → Chart n → ℝ) :
    field b a u =ᶠ[𝓝 q] field b a v := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with x hx
  simp only [field, Pi.add_apply, Finset.sum_apply, Pi.smul_apply', D, hx]

lemma fieldAdd {v : Chart n → Vec N} (hu : Reg ∞ q u) (hv : Reg ∞ q v)
    (b : Chart n → ℝ) (a : Fin n → Chart n → ℝ) :
    field b a (u + v) =ᶠ[𝓝 q] field b a u + field b a v := by
  filter_upwards [hu,hv] with x hx hy
  have h := ((hx.differentiableAt (by simp)).hasFDerivAt.add
    (hy.differentiableAt (by simp)).hasFDerivAt).fderiv
  simp only [field, Pi.add_apply, Finset.sum_apply, Pi.smul_apply', D, h,
    add_apply, smul_add, Finset.sum_add_distrib]
  abel

lemma weighted {c d : Chart n → ℝ} (hc : Reg ∞ q c) (hu : Reg ∞ q u) (v : Chart n) :
    d • D v (c • u) =ᶠ[𝓝 q] (d * c) • D v u + (d * D v c) • u := by
  filter_upwards [hc,hu] with x hx hy
  have h := ((hx.differentiableAt (by simp)).hasFDerivAt.smul
    (hy.differentiableAt (by simp)).hasFDerivAt).fderiv
  simp [D, h, smul_add, mul_smul]

lemma regMul {c : Chart n → ℝ} (hb : Reg r q b) (hc : Reg r q c) : Reg r q (b*c) :=
  (hb.and hc).mono fun _ h => h.1.mul h.2

lemma regPow (hb : Reg r q b) (k : ℕ) : Reg r q (b^k) :=
  hb.mono fun _ h => h.pow k

section
variable (hr : ∞ ≤ r) (hb : Reg r q b) (ha : ∀ i, Reg r q (a i))
include hr hb ha

lemma stepTerm {c : Chart n → ℝ} (hc : Reg r q c) (l : ℕ) (w : List (Fin n))
    (hw : w.length + l ≤ j) :
    ∃ s, Good r q (j+1) s ∧ ∀ u : Chart n → Vec N, Reg ∞ q u →
      field b a (c • horizontal w ((D (T n))^[l] u)) =ᶠ[𝓝 q]
        (b*c) • horizontal w ((D (T n))^[l+1] u) + ambient u s := by
  let V : Op n N := fun u => horizontal w ((D (T n))^[l] u)
  have hv (u) (hu : Reg ∞ q u) : Reg ∞ q (V u) := horReg (normReg hu l) w
  have hsum : Rep r q (j+1) (fun u => ∑ i, a i • D (X i) (c • V u)) := by
    apply repSum (fun i u => a i • D (X i) (c • V u))
    intro i
    apply transfer (repAdd
      (repTerm (N := N) (regMul (ha i) hc) l (i::w) (by omega) (by simp; omega))
      (repTerm (regMul (ha i) (regD hr hc (X i))) l w (by omega) (by omega)))
    intro u hu
    exact weighted (smooth hr hc) (hv u hu) (X i)
  obtain ⟨s,hs,he⟩ := repAdd
    (repTerm (regMul hb (regD hr hc (T n))) l w (by omega) (by omega)) hsum
  refine ⟨s, hs, fun u hu => ?_⟩
  have hm := commute (normReg hu l) w
  rw [Function.iterate_succ_apply']
  unfold field
  filter_upwards [weighted (d := b) (smooth hr hc) (hv u hu) (T n), hm, he u hu]
    with x hx hy hz
  simp only [Pi.add_apply] at hx hz ⊢
  unfold V at hx hz
  rw [hx, add_assoc, hz]
  simp only [Pi.smul_apply', hy]

lemma stepRow (hs : Good r q j s) :
    Rep r q (j+1) (fun u : Chart n → Vec N => field b a (ambient u s)) := by
  induction s with
  | zero =>
    apply transfer repZero
    intro u _
    have hzero (v : Chart n) : D v (0 : Chart n → Vec N) = 0 := by
      funext x
      change fderiv ℝ (fun _ : Chart n => (0 : Vec N)) x v = 0
      simp
    simp [ambient, field, hzero]
  | term c l w =>
    obtain ⟨t,ht,he⟩ := stepTerm (N := N) hr hb ha hs.1 l w hs.2.2
    have hl := hs.2.1
    have hw := hs.2.2
    refine ⟨.add (.term (b*c) (l+1) w) t, ⟨⟨regMul hb hs.1, by omega, by omega⟩,ht⟩, he⟩
  | add s t ih ik =>
    apply transfer (repAdd (ih hs.1) (ik hs.2))
    intro u hu
    exact fieldAdd (ambientReg hr hs.1 hu) (ambientReg hr hs.2 hu) b a

lemma expand (j : ℕ) :
    ∃ s, Good r q j s ∧ ∀ u : Chart n → Vec N, Reg ∞ q u →
      (field b a)^[j] u =ᶠ[𝓝 q] b^j • (D (T n))^[j] u + ambient u s := by
  induction j with
  | zero =>
    refine ⟨.zero, trivial, fun u _ => ?_⟩
    simp [ambient]
  | succ j ih =>
    obtain ⟨s,hs,es⟩ := ih
    obtain ⟨t,ht,et⟩ := stepRow (N := N) hr hb ha hs
    obtain ⟨v,hv,ev⟩ := stepTerm (N := N) (j := j) hr hb ha (regPow hb j) j [] (by simp)
    refine ⟨.add v t, ⟨hv,ht⟩, fun u hu => ?_⟩
    rw [Function.iterate_succ_apply', pow_succ', ambient, ← add_assoc]
    exact ((fieldEq (es u hu) b a).trans (fieldAdd
      (regSmul (smooth hr (regPow hb j)) (normReg hu j))
      (ambientReg hr hs hu) b a)).trans ((ev u hu).add (et u hu))
end

variable {d g : Data n N} {R : ℕ → Row n} {m : ℕ}

lemma lowerEq (hs : Good r (p,0) j s) (hd : Agree p j d g) :
    lower d s =ᶠ[𝓝 p] lower g s := by
  induction s with
  | zero => exact EventuallyEq.rfl
  | add s t ih ik => exact (ih hs.1).add (ik hs.2)
  | term c l w =>
    have he (v : List (Fin n)) : tang v (d l) =ᶠ[𝓝 p] tang v (g l) := by
      induction v with
      | nil => exact hd l hs.2.1
      | cons i v ih => exact eqD ih (e i)
    exact (EventuallyEq.refl _ (tr c)).smul (he w)

lemma lowerReg (hr : ∞ ≤ r) (hs : Good r (p,0) j s) (hd : Regular r p j d) :
    Reg r p (lower d s) := by
  induction s with
  | zero => exact Eventually.of_forall fun _ => contDiffAt_const
  | add s t ih ik => exact regAdd (ih hs.1) (ik hs.2)
  | term c l w =>
    have he (v : List (Fin n)) : Reg r p (tang v (d l)) := by
      induction v with
      | nil => exact hd l hs.2.1
      | cons i v ih => exact regD hr ih (e i)
    exact regSmul (regTr hs.1) (he w)

lemma diagReg (hb : Reg r (p,0) b) (j : ℕ) : Reg r p (tr b ^ j) :=
  (regTr hb).mono fun _ h => h.pow j

lemma forwardReg (hr : ∞ ≤ r) (hb : Reg r (p,0) b) (hR : ∀ j, Good r (p,0) j (R j))
    (hd : Regular r p m d) : Regular r p m (forward b R d) := by
  intro j hj
  exact regAdd (regSmul (diagReg hb j) (hd j hj))
    (lowerReg hr (hR j) (fun l hl => hd l (hl.trans hj)))

lemma forwardEq (b : Chart n → ℝ) (hR : ∀ j, Good r (p,0) j (R j)) (hd : Agree p m d g) :
    Agree p m (forward b R d) (forward b R g) := by
  intro j hj
  exact ((EventuallyEq.refl _ (tr b ^ j)).smul (hd j hj)).add
    (lowerEq (hR j) (fun l hl => hd l (hl.trans hj)))

lemma diagNe (hb : Reg r (p,0) b) (hn : b (p,0) ≠ 0) (j : ℕ) :
    ∀ᶠ x in 𝓝 p, (tr b ^ j) x ≠ 0 :=
  (diagReg hb j).self_of_nhds.continuousAt.eventually_ne (by
    rw [Pi.pow_apply]; exact pow_ne_zero j hn)

lemma reflectEq (hb : Reg r (p,0) b) (hn : b (p,0) ≠ 0) (hR : ∀ j, Good r (p,0) j (R j))
    (h : Agree p m (forward b R d) (forward b R g)) : Agree p m d g := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    have he : Agree p j d g := fun l hl => ih l hl (hl.trans hj)
    filter_upwards [h j hj, lowerEq (hR j) he, diagNe hb hn j] with x hx hy hz
    simp only [forward, Pi.add_apply, Pi.smul_apply', hy, add_left_inj] at hx
    exact smul_right_injective (Vec N) hz hx

lemma solve (hr : ∞ ≤ r) (hb : Reg r (p,0) b) (hn : b (p,0) ≠ 0)
    (hR : ∀ j, Good r (p,0) j (R j)) (hg : Regular r p m g) :
    ∃ d, Regular r p m d ∧ Agree p m (forward b R d) g := by
  induction m with
  | zero => exact ⟨g, hg, fun j hj => by omega⟩
  | succ m ih =>
    obtain ⟨d,hd,he⟩ := ih (fun l hl => hg l (by omega))
    let v := (tr b ^ m)⁻¹ • (g m - lower d (R m))
    have hv : Reg r p v := by
      apply regSmul
      · filter_upwards [diagReg hb m, diagNe hb hn m] with x hx hy
        exact hx.inv hy
      · filter_upwards [hg m (by omega), lowerReg hr (hR m) hd] with x hx hy
        exact hx.sub hy
    let d' := Function.update d m v
    have old (l : ℕ) (hl : l < m) : d' l = d l := Function.update_of_ne hl.ne _ _
    have new : d' m = v := Function.update_self _ _ _
    have ho : Agree p m d' d := by
      intro l hl
      rw [old l hl]
    refine ⟨d', ?_, ?_⟩
    · intro l hl
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with h|rfl
      · rw [old l h]; exact hd l h
      · rw [new]; exact hv
    · intro l hl
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with h|rfl
      · exact (forwardEq b hR ho l h).trans (he l h)
      · filter_upwards [lowerEq (hR l) ho, diagNe hb hn l] with x hx hy
        simp only [forward, Pi.add_apply, Pi.smul_apply', new, v, Pi.inv_apply,
          Pi.sub_apply, hx, smul_inv_smul₀ hy, sub_add_cancel]

theorem conversion : Conversion := by
  intro n N r hr p b a hb ha hn
  choose R hR hE using expand (N := N) hr hb ha
  refine ⟨R, hR, ?_, fun m => ⟨fun _ => forwardReg hr hb hR,
    fun _ _ => ⟨reflectEq hb hn hR, forwardEq b hR⟩, fun _ => solve hr hb hn hR⟩⟩
  intro u hu j
  filter_upwards [(incl p).eventually (hE j u hu), restrictRow hu (R j)] with x hx hy
  change (field b a)^[j] u (x,0) = _
  change ambient u (R j) (x,0) = _ at hy
  simp only [hx, forward, Pi.add_apply, Pi.smul_apply', Pi.pow_apply, hy]
  rfl

end FourVolumes.EQ01.Transverse
