import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.PainleveTransfers
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
open Filter Topology
namespace JointExpansions.AN14.Painleve.Transfer
set_option maxHeartbeats 4000000

private def D (r : Row) (x : ℂ) : ℂ :=
  match r with
  | .iii | .v => 1
  | .swap => -1
  | .recip => -1/x^2
  | .moving => -1/(x-1)^2

private def E (r : Row) (x : ℂ) : ℂ :=
  match r with
  | .recip => 2/x^3
  | .moving => 2/(x-1)^3
  | _ => 0

private def U (r : Row) (x u : ℂ) : ℂ :=
  match r with
  | .moving => x-(x-1)*u
  | .swap => 1-u
  | _ => u⁻¹

private def W (r : Row) (x u v : ℂ) : ℂ :=
  match r with
  | .moving => 1-(u+(x-1)*v)
  | .swap => -v
  | _ => -v/u^2

private def T (r : Row) (x u v w : ℂ) : ℂ :=
  match r with
  | .moving => -(v+(v+(x-1)*w))
  | .swap => -w
  | _ => (-w*u^2 - -v*(2*u*v))/(u^2)^2

private theorem algebra (r : Row) (p : Parameters) (x u z : ℂ)
    (hx : x ∈ base (eqn r)) (hu : ordinary (eqn r) (X r x) u) :
    T r x u (z * D r x) (rhs (eqn r) p (X r x) u z * D r x * D r x + z * E r x) =
    rhs (eqn r) (params r p) x (U r x u) (W r x u (z * D r x)) := by
  cases r <;> simp [ordinary, base, exceptional, X, eqn] at hx hu <;>
    simp only [T,D,E,U,W,rhs,A,B,C,X,eqn,params]
  · have h := hu.2
    field_simp
    ring
  · have h := hu.2.1
    have k := sub_ne_zero.mpr hu.2.2
    rw [show u⁻¹-1 = -(u-1)/u by field_simp; ring]
    field_simp
    ring
  · obtain ⟨a,b⟩ := hx
    obtain ⟨_,c,d,e⟩ := hu
    have f := sub_ne_zero.mpr b
    have g := sub_ne_zero.mpr d
    have i := sub_ne_zero.mpr e
    rw [show 1-x = -(x-1) by ring] at i
    rw [show 1-u-x = -(u-(1-x)) by ring, show 1-u-1 = -u by ring,
        show 1-x-1 = -x by ring, show 1-u = -(u-1) by ring,
        show 1-x = -(x-1) by ring]
    field_simp
    ring
  · obtain ⟨a,b⟩ := hx
    obtain ⟨_,c,d,e⟩ := hu
    have f := sub_ne_zero.mpr b
    have g := sub_ne_zero.mpr d
    have i : u*x-1 ≠ 0 := sub_ne_zero.mpr (fun h => e (by rw [← one_div, eq_div_iff a]; exact h))
    rw [show u⁻¹-1 = -(u-1)/u by field_simp; ring,
        show x⁻¹-1 = -(x-1)/x by field_simp; ring,
        show u⁻¹-x = -(u*x-1)/u by field_simp; ring,
        show u-x⁻¹ = (u*x-1)/x by field_simp]
    field_simp
    ring
  · obtain ⟨a,b⟩ := hx
    obtain ⟨_,c,d,e⟩ := hu
    have f := sub_ne_zero.mpr b
    have g := sub_ne_zero.mpr d
    have i : x-(x-1)*u ≠ 0 := sub_ne_zero.mpr (fun h => e (by rw [eq_div_iff f,mul_comm]; exact h.symm))
    rw [show x/(x-1)-1 = 1/(x-1) by field_simp; ring,
        show u-x/(x-1) = -(x-(x-1)*u)/(x-1) by field_simp; ring,
        show x-(x-1)*u-1 = -(x-1)*(u-1) by ring,
        show x-(x-1)*u-x = -(x-1)*u by ring]
    field_simp
    ring
private theorem nz {r : Row} {x y : ℂ} (h : ordinary (eqn r) x y) : y ≠ 0 := by
  cases r <;> simp [eqn, ordinary, exceptional] at h <;> tauto

private theorem diff (x : ℂ) (h : x ≠ 1) : x/(x-1)-1 = 1/(x-1) := by
  have := sub_ne_zero.mpr h
  field_simp
  ring

private theorem geo (r : Row) (x : ℂ) (hx : x ∈ base (eqn r)) :
    X r x ∈ base (eqn r) ∧ AnalyticAt ℂ (X r) x ∧ X r (X r x) = x := by
  have i : AnalyticAt ℂ (fun t : ℂ => t) x := analyticAt_id
  have c : AnalyticAt ℂ (fun _ : ℂ => (1:ℂ)) x := analyticAt_const
  cases r <;> simp [eqn,base,X] at hx ⊢
  · exact ⟨hx,i⟩
  · exact ⟨hx,i⟩
  · exact ⟨⟨sub_ne_zero.mpr (Ne.symm hx.2), hx.1⟩,c.sub i⟩
  · exact ⟨hx,i.inv hx.1⟩
  · have h := sub_ne_zero.mpr hx.2
    have h' := diff x hx.2
    refine ⟨⟨⟨hx.1,h⟩,sub_ne_zero.mp ?_⟩, i.div (i.sub c) h, ?_⟩
    · rw [h']; exact one_div_ne_zero h
    · rw [h']; field_simp

private theorem invSphere (r : Row) (x : ℂ) (hx : x ∈ base (eqn r)) (u : Option ℂ) :
    sphere r (X r x) (sphere r x u) = u := by
  cases r <;> cases u <;> simp [sphere,X,Y,eqn,base] at hx ⊢
  all_goals try (rename_i y; by_cases h : y = 0 <;> simp [h])
  all_goals
    have h := sub_ne_zero.mpr hx.2
    rw [diff x hx.2]
    field_simp
    ring

theorem geometry : Spec.geometry := by
  intro r x hx
  obtain ⟨a,b,c⟩ := geo r x hx
  have im : sphere r x '' exceptional (eqn r) x = exceptional (eqn r) (X r x) := by
    cases r <;> simp [base,eqn] at hx <;>
      simp [Set.image_insert_eq,exceptional,eqn,sphere,Y,X,hx]
    all_goals try rw [div_self (sub_ne_zero.mpr hx.2)]
    all_goals ext t; simp; tauto
  refine ⟨a,b,c,im,invSphere r x hx,?_⟩
  intro y hy
  have n := nz hy
  have e : sphere r x (some y) = some (Y r x y) := by cases r <;> simp [sphere,Y,n]
  refine ⟨e,a,?_⟩
  rw [← im, ← e]
  exact fun ⟨t,ht,he⟩ => hy.2 (((show Function.LeftInverse (sphere r (X r x)) (sphere r x)
    from invSphere r x hx).injective he) ▸ ht)

private theorem derivatives (r : Row) (x : ℂ) (hx : x ∈ base (eqn r)) :
    HasDerivAt (X r) (D r x) x ∧ HasDerivAt (D r) (E r x) x := by
  have i := hasDerivAt_id' x
  have c := hasDerivAt_const x (1:ℂ)
  have n := hasDerivAt_const x (-1:ℂ)
  cases r <;> simp only [eqn,base,Set.mem_ofPred_eq,D,E] at hx ⊢
  · exact ⟨i,c⟩
  · exact ⟨i,c⟩
  · exact ⟨i.const_sub 1,n⟩
  · refine ⟨i.inv hx.1,?_⟩
    convert! n.div (i.pow 2) (pow_ne_zero 2 hx.1) using 1
    simp
    field_simp [hx.1]
  · have h := sub_ne_zero.mpr hx.2
    have j := i.sub_const (1:ℂ)
    constructor
    · convert! i.div j h using 1
      simp
    · convert! n.div (j.pow 2) (pow_ne_zero 2 h) using 1
      simp
      field_simp

private theorem stateDerivs (r : Row) (x : ℂ) (u v : ℂ → ℂ) (w : ℂ)
    (hu : HasDerivAt u (v x) x) (hv : HasDerivAt v w x) (h : u x ≠ 0) :
    HasDerivAt (fun t => U r t (u t)) (W r x (u x) (v x)) x ∧
    HasDerivAt (fun t => W r t (u t) (v t)) (T r x (u x) (v x) w) x := by
  have i := hasDerivAt_id' x
  have j := i.sub_const (1:ℂ)
  cases r <;> simp only [U,W,T]
  all_goals try exact ⟨hu.inv h, by simpa using! hv.neg.div (hu.pow 2) (pow_ne_zero 2 h)⟩
  · exact ⟨hu.const_sub 1,hv.neg⟩
  · exact ⟨by simpa using! i.sub (j.mul hu),by simpa using! (hu.add (j.mul hv)).const_sub 1⟩

private theorem pull_eq (r : Row) (y : ℂ → ℂ) :
    pull r y = fun t => U r t (y (X r t)) := by cases r <;> rfl

private theorem uy (r : Row) (x u : ℂ) (hx : x ∈ base (eqn r)) :
    U r x u = Y r (X r x) u := by
  cases r <;> simp [eqn,base] at hx <;> simp [U,Y,X]
  have h := sub_ne_zero.mpr hx.2
  rw [diff x hx.2]
  field_simp

private theorem undo (r : Row) (x u : ℂ) (hx : x ∈ base (eqn r)) :
    Y r x (U r x u) = u := by
  cases r <;> simp [eqn,base] at hx <;> simp [U,Y]
  have h := sub_ne_zero.mpr hx.2
  field_simp

private theorem analyticU (r : Row) (x : ℂ) (u : ℂ → ℂ)
    (ha : AnalyticAt ℂ u x) (hn : u x ≠ 0) :
    AnalyticAt ℂ (fun t => U r t (u t)) x := by
  have i : AnalyticAt ℂ (fun t : ℂ => t) x := analyticAt_id
  have c : AnalyticAt ℂ (fun _ : ℂ => (1:ℂ)) x := analyticAt_const
  cases r <;> simp only [U]
  all_goals first | exact ha.inv hn | exact c.sub ha | exact i.sub ((i.sub c).mul ha)

private theorem nearBase (r : Row) (a : ℂ) (h : a ∈ base (eqn r)) :
    ∀ᶠ x in 𝓝 a, x ∈ base (eqn r) := by
  have ho : IsOpen (base (eqn r)) := by
    cases r <;> simp [eqn,base] <;>
      first | exact isOpen_ne_fun continuous_id continuous_const
            | exact (isOpen_ne_fun continuous_id continuous_const).inter
                (isOpen_ne_fun continuous_id continuous_const)
  exact ho.mem_nhds h

theorem germs : Spec.germs := by
  intro r p a y hy ha
  obtain ⟨hXa,hA,_⟩ := geo r a ha
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · rw [pull_eq]
    exact analyticU r a (y ∘ X r) (hy.1.comp hA) (nz hy.2.self_of_nhds.1)
  · let u := y ∘ X r
    let v := fun t => deriv y (X r t) * D r t
    let f := fun t => W r t (u t) (v t)
    have ht := hA.continuousAt.tendsto
    have hj : ∀ᶠ x in 𝓝 a, ordinary (eqn r) x (pull r y x) ∧
        deriv (pull r y) x = f x ∧ HasDerivAt f
          (rhs (eqn r) (params r p) x (pull r y x) (f x)) x := by
      filter_upwards [nearBase r a ha, ht.eventually hy.2,
        ht.eventually hy.1.eventually_analyticAt] with x hx he han
      obtain ⟨dx,ddx⟩ := derivatives r x hx
      have du : HasDerivAt u (v x) x := han.differentiableAt.hasDerivAt.comp x dx
      have dz := han.deriv.differentiableAt.hasDerivAt
      rw [he.2] at dz
      have dv : HasDerivAt v
          (rhs (eqn r) p (X r x) (u x) (deriv y (X r x)) * D r x * D r x +
          deriv y (X r x) * E r x) x := (dz.comp x dx).mul ddx
      obtain ⟨h₁,h₂⟩ := stateDerivs r x u v _ du dv (nz he.1)
      rw [algebra r p x (u x) (deriv y (X r x)) hx he.1] at h₂
      rw [pull_eq]
      refine ⟨?_,h₁.deriv,h₂⟩
      have ho := ((geometry r (X r x) he.1.1).2.2.2.2.2 _ he.1).2
      rw [(geo r x hx).2.2] at ho
      simp only [uy r x _ hx]
      exact ho
    have hf : deriv (pull r y) =ᶠ[𝓝 a] f := hj.mono fun _ h => h.2.1
    filter_upwards [hj,hf.eventually_nhds] with x h hg
    refine ⟨h.1,?_⟩
    rw [h.2.1]
    exact (h.2.2.congr_of_eventuallyEq hg).deriv
  · filter_upwards [nearBase r a ha] with x hx
    rw [pull_eq]
    exact (undo r x _ hx).symm
  · filter_upwards [nearBase r _ hXa] with x hx
    rw [pull_eq,pull_eq]
    simp only [(geo r x hx).2.2]
    rw [uy r x _ hx, undo r _ _ (geo r x hx).1]
  · cases p
    cases r <;> simp [params]

/-- The opposite direction, starting with η and recovering y in the old coordinates. -/
theorem recover (r : Row) (p : Parameters) (a : ℂ) (η : ℂ → ℂ)
    (h : RegularAt (eqn r) (params r p) a η) :
    RegularAt (eqn r) p (X r a) (pull r η) ∧
    ∀ᶠ x in 𝓝 a, pull r η (X r x) = Y r x (η x) := by
  have ha := h.2.self_of_nhds.1.1
  obtain ⟨hx,_,hi⟩ := geo r a ha
  have k := germs r (params r p) (X r a) η (by rw [hi]; exact h) hx
  have hp : params r (params r p) = p := by
    cases p
    cases r <;> simp [params]
  refine ⟨hp ▸ k.1,?_⟩
  filter_upwards [nearBase r a ha] with x hxx
  simp only [pull_eq,uy r _ _ (geo r x hxx).1,(geo r x hxx).2.2]

end JointExpansions.AN14.Painleve.Transfer
