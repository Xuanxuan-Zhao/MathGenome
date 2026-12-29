import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.Sublevel
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

open Set
namespace JointExpansions.AN15

/-- Existence of n strictly increasing zeros in the open interval. -/
private def Roots (f : ℝ → ℝ) : ℕ → ℝ → ℝ → Prop
  | 0, _, _ => True
  | n+1, a, b => ∃ c ∈ Ioo a b, f c = 0 ∧ Roots f n a c

variable {a b c α σ L : ℝ} {f d : ℝ → ℝ} {n : ℕ}

private lemma prependRoot (hc : a < c) (hz : f c = 0) (hb : c < b)
    (h : Roots f n c b) : Roots f (n+1) a b := by
  induction n generalizing b with
  | zero => exact ⟨c, ⟨hc,hb⟩, hz, trivial⟩
  | succ n ih =>
    obtain ⟨x,hx,e,r⟩ := h
    exact ⟨x, ⟨hc.trans hx.1,hx.2⟩, e, ih hx.1 r⟩

private lemma firstRoot (h : ¬ Roots f n a b) :
    (∀ x ∈ Ioo a b, f x ≠ 0) ∨
    ∃ c ∈ Ioo a b, f c = 0 ∧ ∀ x ∈ Ioo a c, f x ≠ 0 := by
  induction n generalizing b with
  | zero => exact (h trivial).elim
  | succ n ih =>
    by_cases e : ∀ x ∈ Ioo a b, f x ≠ 0
    · exact .inl e
    push Not at e
    obtain ⟨x,hx,hz⟩ := e
    right
    rcases ih (b := x) (fun r => h ⟨x,hx,hz,r⟩) with u | ⟨y,hy,v,w⟩
    · exact ⟨x,hx,hz,u⟩
    · exact ⟨y,⟨hy.1,hy.2.trans hx.2⟩,v,w⟩

private lemma rolleRoots (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (d x) x)
    (hb : f b = 0) (h : Roots f n a b) : Roots d n a b := by
  induction n generalizing b with
  | zero => trivial
  | succ n ih =>
    obtain ⟨x,hx,hz,r⟩ := h
    obtain ⟨y,hy,e⟩ := exists_hasDerivAt_eq_zero hx.2
      (hc.mono (Icc_subset_Icc hx.1.le le_rfl)) (hz.trans hb.symm)
      (fun z h => hd z ⟨hx.1.trans h.1,h.2⟩)
    refine ⟨y,⟨hx.1.trans hy.1,hy.2⟩,e,?_⟩
    have t := ih (hc.mono (Icc_subset_Icc le_rfl hx.2.le))
      (fun z h => hd z ⟨h.1,h.2.trans hx.2⟩) hz r
    cases n with
    | zero => trivial
    | succ n =>
      obtain ⟨z,hz,u,v⟩ := t
      exact ⟨z,⟨hz.1,hz.2.trans hy.1⟩,u,v⟩

private structure Tower (F : ℕ → ℝ → ℝ) (n : ℕ) (a b : ℝ) : Prop where
  cont : ∀ i ≤ n, ContinuousOn (F i) (Icc a b)
  diff : ∀ i < n, ∀ x ∈ Ioo a b, HasDerivAt (F i) (F (i+1) x) x

variable {F : ℕ → ℝ → ℝ}

private lemma rootBound (T : Tower F n a b) (top : ∀ x ∈ Ioo a b, F n x ≠ 0) :
    ¬ Roots (F 0) (n+1) a b := by
  induction n generalizing F b with
  | zero =>
    rintro ⟨x,hx,e,_⟩
    exact top x hx e
  | succ n ih =>
    rintro ⟨x,hx,e,r⟩
    have sub := Icc_subset_Icc (le_refl a) hx.2.le
    apply ih (F := fun i => F (i+1)) (b := x)
      ⟨fun i hi => (T.cont _ (by omega : i+1 ≤ n+1)).mono sub,
       fun i hi z hz => T.diff (i+1) (by omega) z ⟨hz.1,hz.2.trans hx.2⟩⟩
      (fun z hz => top z ⟨hz.1,hz.2.trans hx.2⟩)
    exact rolleRoots ((T.cont 0 (by omega)).mono sub)
      (fun z hz => T.diff 0 (by omega) z ⟨hz.1,hz.2.trans hx.2⟩) e r

/-- Passing to the forward difference doubles the upper bound and, by
the mean value theorem, multiplies the lower bound one order down by h. -/
private lemma differenceBound {h : ℝ} (hh : 0 < h) (T : Tower F n a b)
    (span : b - a = n * h) (low : ∀ x ∈ Icc a b, |F 0 x| ≤ α)
    (top : ∀ x ∈ Icc a b, σ ≤ |F n x|) :
    σ * h ^ n ≤ 2 ^ n * α := by
  induction n generalizing F b σ α with
  | zero =>
    have ha : a ∈ Icc a b := ⟨le_rfl, by simp at span; linarith⟩
    simpa using (top a ha).trans (low a ha)
  | succ n ih =>
    let G := fun i x => F i (x+h) - F i x
    have sub : Icc a (b-h) ⊆ Icc a b := Icc_subset_Icc le_rfl (by linarith)
    have shift : MapsTo (fun x => x+h) (Icc a (b-h)) (Icc a b) := by
      intro x hx
      exact ⟨hx.1.trans (by linarith), le_sub_iff_add_le.mp hx.2⟩
    have U : Tower G n a (b-h) := by
      constructor
      · intro i hi
        have u := T.cont i (by omega)
        exact (u.comp (continuous_id.add continuous_const).continuousOn shift).sub (u.mono sub)
      · intro i hi x hx
        have hx' : x+h ∈ Ioo a b :=
          ⟨hx.1.trans (by linarith), lt_sub_iff_add_lt.mp hx.2⟩
        have e : HasDerivAt (fun y => F i (y+h)) (F (i+1) (x+h)) x := by
          have v : HasDerivAt (fun y => y+h) 1 x := (hasDerivAt_id' x).add_const h
          simpa only [mul_one, Function.comp_def] using
            (T.diff i (by omega) (x+h) hx').comp x v
        exact e.sub (T.diff i (by omega) x ⟨hx.1,hx.2.trans (by linarith)⟩)
    have lo : ∀ x ∈ Icc a (b-h), |G 0 x| ≤ 2*α := by
      intro x hx
      exact (abs_sub _ _).trans (by linarith [low (x+h) (shift hx), low x (sub hx)])
    have up : ∀ x ∈ Icc a (b-h), σ*h ≤ |G n x| := by
      intro x hx
      have xu : x+h ≤ b := (shift hx).2
      obtain ⟨z,hz,e⟩ := exists_hasDerivAt_eq_slope (F n) (F (n+1))
        (show x < x+h by linarith)
        ((T.cont n (by omega)).mono (Icc_subset_Icc hx.1 xu))
        (fun y hy => T.diff n (by omega) y ⟨hx.1.trans_lt hy.1,hy.2.trans_le xu⟩)
      have v := top z ⟨hx.1.trans hz.1.le,hz.2.le.trans xu⟩
      rw [e, add_sub_cancel_left, abs_div, abs_of_pos hh] at v
      exact (le_div_iff₀ hh).mp v
    have v := ih U (by push_cast at span; linarith) lo up
    rw [pow_succ,pow_succ]
    linarith

private lemma lengthBound (hn : 0 < n) (hs : 0 < σ) (hp : 0 < α)
    (T : Tower F n a b) (low : ∀ x ∈ Icc a b, |F 0 x| ≤ α)
    (top : ∀ x ∈ Icc a b, σ ≤ |F n x|) :
    b-a ≤ 2*n*(α/σ)^(1/(n : ℝ)) := by
  have pn : 0 < (n : ℝ) := by exact_mod_cast hn
  rcases le_or_gt b a with u | u
  · exact (sub_nonpos.mpr u).trans (by positivity)
  let h := (b-a)/n
  have hh : 0 < h := div_pos (sub_pos.mpr u) pn
  have eq : b-a = n*h := (mul_div_cancel₀ _ pn.ne').symm
  have v := differenceBound hh T eq low top
  have w : h ≤ 2*(α/σ)^(1/(n : ℝ)) := by
    apply (pow_le_pow_iff_left₀ hh.le (by positivity) hn.ne').mp
    rw [mul_pow, ← Real.rpow_mul_natCast (by positivity), div_mul_cancel₀ _ pn.ne',
      Real.rpow_one, ← mul_div_assoc, le_div_iff₀ hs, mul_comm]
    exact v
  rw [eq]
  linarith [mul_le_mul_of_nonneg_left w pn.le]

private lemma partitionAtRoots (h : ¬ Roots d n a b)
    (block : ∀ x y, a ≤ x → y ≤ b → (∀ z ∈ Ioo x y, d z ≠ 0) →
      SublevelBlock f α L x y) :
    SublevelPartition f α L n a b := by
  induction n generalizing a with
  | zero => exact (h trivial).elim
  | succ n ih =>
    rw [SublevelPartition]
    rcases firstRoot h with u | ⟨x,hx,hz,u⟩
    · exact .inl (block _ _ le_rfl le_rfl u)
    exact .inr ⟨x,hx,block _ _ le_rfl hx.2.le u,
      ih (fun r => h (prependRoot hx.1 hz hx.2 r))
        (fun y z hy => block y z (hx.1.le.trans hy))⟩

private lemma monoBlock (m : MonotoneOn f (Icc a b) ∨ AntitoneOn f (Icc a b))
    (length : ∀ x y, a ≤ x → y ≤ b → (∀ z ∈ Icc x y, |f z| ≤ α) → y-x ≤ L) :
    SublevelBlock f α L a b := by
  have interval : ∀ s : Set ℝ, OrdConnected s → OrdConnected (Icc a b ∩ f ⁻¹' s) := by
    intro s hs
    obtain ⟨u,hu,e⟩ := m.elim hs.preimage_monotoneOn hs.preimage_antitoneOn
    rw [e]
    exact ordConnected_Icc.inter hu
  have lo := interval (Icc (-α) α) ordConnected_Icc
  refine ⟨m,interval _ ordConnected_Iio,interval _ ordConnected_Ioi,lo,?_⟩
  intro x hx y hy vx vy
  apply length x y hx.1 hy.2
  intro z hz
  exact abs_le.mpr (lo.out (show x ∈ _ from ⟨hx,abs_le.mp vx⟩)
    (show y ∈ _ from ⟨hy,abs_le.mp vy⟩) hz).2

private lemma monoOfNoRoot (hc : ContinuousOn f (Icc a b))
    (hd : ∀ z ∈ Ioo a b, HasDerivAt f (d z) z)
    (dc : ContinuousOn d (Ioo a b)) (nz : ∀ z ∈ Ioo a b, d z ≠ 0) :
    MonotoneOn f (Icc a b) ∨ AntitoneOn f (Icc a b) := by
  have hd' : ∀ z ∈ interior (Icc a b), HasDerivWithinAt f (d z) (interior (Icc a b)) z := by
    rw [interior_Icc]
    exact fun z hz => (hd z hz).hasDerivWithinAt
  by_cases p : ∀ z ∈ Ioo a b, 0 ≤ d z
  · exact .inl (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hc hd'
      (by rwa [interior_Icc]))
  push Not at p
  obtain ⟨x,hx,neg⟩ := p
  right
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hc hd'
  rw [interior_Icc]
  intro y hy
  by_contra! pos
  obtain ⟨z,hz,e⟩ := isPreconnected_Ioo.intermediate_value hx hy dc
    (show (0 : ℝ) ∈ Icc (d x) (d y) from ⟨neg.le,pos.le⟩)
  exact nz z hz e

private lemma towerPartition (hn : 0 < n) (hs : 0 < σ) (hp : 0 < α)
    (T : Tower F n a b) (top : ∀ x ∈ Icc a b, σ ≤ |F n x|) :
    SublevelPartition (F 0) α (2*n*(α/σ)^(1/(n : ℝ))) n a b := by
  have few : ¬ Roots (F 1) n a b := by
    cases n with
    | zero => omega
    | succ n =>
      apply rootBound (F := fun i => F (i+1))
        ⟨fun i hi => T.cont (i+1) (by omega), fun i hi => T.diff (i+1) (by omega)⟩
      intro x hx
      exact abs_pos.mp (hs.trans_le (top x (Ioo_subset_Icc_self hx)))
  apply partitionAtRoots few
  intro x y ax yb nz
  have sub := Icc_subset_Icc ax yb
  apply monoBlock (monoOfNoRoot ((T.cont 0 hn.le).mono sub)
    (fun z hz => T.diff 0 hn z ⟨ax.trans_lt hz.1,hz.2.trans_le yb⟩)
    ((T.cont 1 hn).mono (Ioo_subset_Icc_self.trans sub)) nz)
  intro u v xu vy low
  have au := ax.trans xu
  have vb := vy.trans yb
  have sub' := Icc_subset_Icc au vb
  exact lengthBound hn hs hp (F := F)
    ⟨fun i hi => (T.cont i hi).mono sub',
     fun i hi z hz => T.diff i hi z ⟨au.trans_lt hz.1,hz.2.trans_le vb⟩⟩
    low (fun z hz => top z (sub' hz))

theorem sublevel : SublevelStatement := by
  intro g A B σ α k hk hs ha hg top
  by_cases hab : A < B
  · let F := fun i => iteratedDerivWithin i g (Icc A B)
    have ud := uniqueDiffOn_Icc hab
    have T : Tower F k A B := by
      constructor
      · intro i hi
        exact hg.continuousOn_iteratedDerivWithin (by exact_mod_cast hi) ud
      · intro i hi x hx
        have u : DifferentiableOn ℝ (F i) (Icc A B) :=
          hg.differentiableOn_iteratedDerivWithin (by exact_mod_cast hi) ud
        dsimp only [F]
        rw [iteratedDerivWithin_succ]
        exact (u x (Ioo_subset_Icc_self hx)).hasDerivWithinAt.hasDerivAt
          (Icc_mem_nhds hx.1 hx.2)
    simpa only [F, iteratedDerivWithin_zero] using towerPartition hk hs ha T top
  · cases k with
    | zero => omega
    | succ k =>
      rw [SublevelPartition]
      left
      apply monoBlock
      · left
        intro x hx y hy hxy
        exact le_of_eq (congrArg g (le_antisymm hxy
          (hy.2.trans ((le_of_not_gt hab).trans hx.1))))
      · intro x y hx hy _
        exact (sub_nonpos.mpr (hy.trans ((le_of_not_gt hab).trans hx))).trans (by positivity)

end JointExpansions.AN15
