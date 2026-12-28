import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DSumEmbedding
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DSumArc
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCap
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DRound
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

noncomputable section
namespace JointTopology.SumEmbedding
open SumArc Set Metric
open scoped ContDiff RealInnerProductSpace
set_option maxHeartbeats 800000

private lemma spare (d x y : E) :
    ∃ w : E, w ≠ 0 ∧ ⟪d,w⟫ = 0 ∧ ⟪x,w⟫ = 0 ∧ ⟪y,w⟫ = 0 := by
  classical
  let s : Finset E := {d,x,y}
  let P := Submodule.span ℝ (s : Set E)
  have b : Module.finrank ℝ P ≤ 3 := by
    apply (finrank_span_finset_le_card (R := ℝ) s).trans
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (by simp)))
  have eq := P.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at eq
  have : Nontrivial Pᗮ := Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank ℝ Pᗮ)
  obtain ⟨w,hw⟩ := exists_ne (0 : Pᗮ)
  have h := (P.mem_orthogonal _).mp w.property
  exact ⟨w, fun e => hw (Subtype.ext e), h _ (Submodule.subset_span (by simp [s])),
    h _ (Submodule.subset_span (by simp [s])), h _ (Submodule.subset_span (by simp [s]))⟩

private def step (t : ℝ) := Real.smoothTransition (3*t-1)

private lemma stepSm : ContDiff ℝ ∞ step :=
  Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => 3*t-1))

private lemma stepL {t : ℝ} (ht : t ≤ 1/3) : step t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
private lemma stepR {t : ℝ} (ht : 2/3 ≤ t) : step t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private def mirror (v : E) := (ℝ ∙ v)ᗮ.reflection

private lemma fixed {v x : E} (h : ⟪x,v⟫ = 0) : mirror v x = x :=
  Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr h)

private lemma mirrorPath (d x y v : E) (hd : ⟪d,v⟫ = 0) :
    ∃ M : ℝ → E ≃ₗᵢ[ℝ] E, ContDiff ℝ ∞ (fun p : ℝ × E => M p.1 p.2) ∧
      (∀ t, M t d = d) ∧ (∀ t ≤ 1/3, M t x = x ∧ M t y = y) ∧
      (∀ t ≥ 2/3, M t = mirror v) := by
  by_cases hv : v = 0
  · subst v
    refine ⟨fun _ => mirror 0, (mirror 0).toContinuousLinearEquiv.contDiff.comp contDiff_snd,
      fun _ => fixed hd, fun _ _ => ⟨fixed (by simp), fixed (by simp)⟩, fun _ _ => rfl⟩
  obtain ⟨w,hw,wd,wx,wy⟩ := spare d x y
  obtain ⟨a,ha,ad,ax,ay,av⟩ : ∃ a : E, a ≠ 0 ∧ ⟪d,a⟫ = 0 ∧ ⟪x,a⟫ = 0 ∧
      ⟪y,a⟫ = 0 ∧ 0 ≤ ⟪a,v⟫ := by
    rcases le_total 0 ⟪w,v⟫ with h|h
    · exact ⟨w,hw,wd,wx,wy,h⟩
    · exact ⟨-w, neg_ne_zero.mpr hw, by simp [wd], by simp [wx], by simp [wy], by simpa using h⟩
  let n := fun t => (1-step t) • a + step t • v
  have hn (t) : n t ≠ 0 := by
    intro e
    have lo : 0 ≤ step t := Real.smoothTransition.nonneg _
    have hi : step t ≤ 1 := Real.smoothTransition.le_one _
    rcases hi.eq_or_lt with h|h
    · simp [n,h,hv] at e
    have f := congrArg (fun z => ⟪a,z⟫) e
    simp only [n, inner_add_right, real_inner_smul_right, inner_zero_right] at f
    exact (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) (real_inner_self_pos.mpr ha))
      (mul_nonneg lo av)).ne' f
  refine ⟨fun t => mirror (n t), ?_, fun t => fixed (by
    simp [n, inner_add_right, real_inner_smul_right, ad, hd]), ?_, ?_⟩
  · have c : ContDiff ℝ ∞ n := ((contDiff_const.sub stepSm).smul contDiff_const).add
      (stepSm.smul contDiff_const)
    have b := c.comp (contDiff_fst (F := E))
    simp only [mirror, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
    exact (((((b.inner ℝ contDiff_snd).div (b.norm_sq (𝕜 := ℝ))
      (fun p => pow_ne_zero _ (norm_ne_zero_iff.mpr (hn p.1)))).smul b).const_smul
        (2 : ℕ)).sub contDiff_snd).neg
  · intro t ht
    simp only [n, stepL ht, sub_zero, one_smul, zero_smul, add_zero]
    exact ⟨fixed ax, fixed ay⟩
  · intro t ht
    simp [n, stepR ht]

private lemma agree {A B : Frame} (h : A 1 = B 1) (i : A Complex.I = B Complex.I) : A = B := by
  ext z
  have e : z.re • (1 : ℂ) + z.im • Complex.I = z := by
    simp [Complex.real_smul]
  rw [← e, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h, i]

theorem frames : framesType := by
  intro d A B a b
  let v := A 1 - B 1
  have dv : ⟪d,v⟫ = 0 := by rw [real_inner_comm]; simp [v,inner_sub_left,a _,b _]
  obtain ⟨M,mc,md,ml,mr⟩ := mirrorPath d (A 1) (A Complex.I) v dv
  let C := (mirror v).toLinearIsometry.comp A
  have c1 : C 1 = B 1 := Submodule.reflection_sub (by simp)
  have cd (z : ℂ) : ⟪C z,d⟫ = 0 := by
    change ⟪mirror v (A z),d⟫ = 0
    rw [← fixed dv, LinearIsometryEquiv.inner_map_map, a]
  let w := C Complex.I - B Complex.I
  have dw : ⟪d,w⟫ = 0 := by rw [real_inner_comm]; simp [w,inner_sub_left,cd,b _]
  have bw : ⟪B 1,w⟫ = 0 := by
    unfold w
    rw [inner_sub_right, B.inner_map_map, ← c1, C.inner_map_map, sub_self]
  obtain ⟨N,nc,nd,nl,nr⟩ := mirrorPath d (A 1) (A Complex.I) w dw
  refine ⟨fun t => (N t).toLinearIsometry.comp ((M t).toLinearIsometry.comp A),
    nc.comp (contDiff_fst.prodMk (mc.comp (contDiff_fst.prodMk
      (A.toContinuousLinearMap.contDiff.comp contDiff_snd)))), ?_, ?_, ?_⟩
  · intro t z
    change ⟪N t (M t (A z)),d⟫ = 0
    rw [← nd t, LinearIsometryEquiv.inner_map_map, ← md t, LinearIsometryEquiv.inner_map_map, a]
  · intro t ht
    apply agree
    · change N t (M t (A 1)) = _
      rw [(ml t ht).1,(nl t ht).1]
    · change N t (M t (A Complex.I)) = _
      rw [(ml t ht).2,(nl t ht).2]
  · intro t ht
    dsimp only
    rw [nr t ht,mr t ht]
    apply agree
    · change mirror w (C 1) = _
      rw [c1, fixed bw]
    · change mirror w (C Complex.I) = _
      exact Submodule.reflection_sub (by simp)

private lemma profile {r : ℝ} (hr : 0 < r) (small : r < 1/8) :
    ∃ h R, Profile r h R ∧ ∀ t ∈ Icc (-2*r) (1+2*r), R t ≤ 3*r ∧
      (R t = 3*r → t = -2*r ∨ t = 1+2*r) := by
  obtain ⟨φ,_,_,_,c,b⟩ := DRound.exists_rounding r hr
  let f := fun x => DRound.smoothMax φ x 0
  have fc : ContDiff ℝ ∞ f := c.comp (contDiff_id.prodMk contDiff_const)
  have lo (x) : 0 ≤ f x ∧ x ≤ f x :=
    ⟨(le_max_right _ _).trans (b x 0).1,(le_max_left _ _).trans (b x 0).1⟩
  have hi (x) : f x ≤ max x 0 + r/2 := (b x 0).2.1
  have l (x) (hx : x ≤ -r) : f x = 0 :=
    ((b x 0).2.2.1 (by rw [sub_zero,abs_of_neg (by linarith)]; linarith)).trans
      (max_eq_right (by linarith))
  have u (x) (hx : r ≤ x) : f x = x :=
    ((b x 0).2.2.1 (by rw [sub_zero,abs_of_pos (by linarith)]; exact hx)).trans
      (max_eq_left (by linarith))
  let h := fun t => t + f (-t) - f (t-1)
  let R := fun t => r + f (-t) + f (t-1)
  have left (t) (ht : t ≤ -r) : h t = 0 ∧ R t = r-t := by
    unfold h R
    rw [u _ (by linarith), l _ (by linarith)]
    constructor <;> ring
  have right (t) (ht : 1+r ≤ t) : h t = 1 ∧ R t = r+t-1 := by
    unfold h R
    rw [l _ (by linarith), u _ (by linarith)]
    constructor <;> ring
  have mid (t) (ht : t ∈ Icc r (1-r)) : h t = t ∧ R t = r := by
    unfold h R
    rw [l _ (by linarith [ht.1]), l _ (by linarith [ht.2])]
    simp
  have nearL (t) (ht : t ≤ r) : 0 ≤ h t ∧ h t ≤ 1/3 := by
    unfold h
    rw [l (t-1) (by linarith)]
    have e := hi (-t)
    rcases max_choice (-t) 0 with eq|eq <;> rw [eq] at e <;> constructor <;> linarith [(lo (-t)).2]
  have nearR (t) (ht : 1-r ≤ t) : 2/3 ≤ h t ∧ h t ≤ 1 := by
    unfold h
    rw [l (-t) (by linarith)]
    have e := hi (t-1)
    rcases max_choice (t-1) 0 with eq|eq <;> rw [eq] at e <;> constructor <;> linarith [(lo (t-1)).2]
  refine ⟨h,R,⟨?_,?_,?_,left,right,mid,fun x => 2 * step x - 1, ?_, ?_⟩, ?_⟩
  · unfold h
    fun_prop
  · unfold R
    fun_prop
  · intro t
    refine ⟨?_, by unfold R; linarith [(lo (-t)).1,(lo (t-1)).1]⟩
    rcases le_total t r with ht|ht
    · exact ⟨(nearL t ht).1,by linarith [(nearL t ht).2]⟩
    rcases le_total (1-r) t with ht'|ht'
    · exact ⟨by linarith [(nearR t ht').1],(nearR t ht').2⟩
    rw [(mid t ⟨ht,ht'⟩).1]
    constructor <;> linarith
  · exact (contDiff_const.mul stepSm).sub contDiff_const
  · intro t
    dsimp only
    rcases le_total t r with ht|ht
    · rw [stepL (nearL t ht).2]
      unfold h R
      rw [l (t-1) (by linarith)]
      ring
    rcases le_total (1-r) t with ht'|ht'
    · rw [stepR (nearR t ht').1]
      unfold h R
      rw [l (-t) (by linarith)]
      ring
    rw [(mid t ⟨ht,ht'⟩).1,(mid t ⟨ht,ht'⟩).2]
    ring
  · rintro t ⟨a,b'⟩
    by_cases e : t ≤ -r
    · rw [(left t e).2]
      exact ⟨by linarith, fun h' => .inl (by linarith)⟩
    by_cases e' : 1+r ≤ t
    · rw [(right t e').2]
      exact ⟨by linarith, fun h' => .inr (by linarith)⟩
    suffices R t < 3*r from ⟨this.le,fun h' => (this.ne h').elim⟩
    unfold R
    rcases le_total t r with ht|ht
    · rw [l (t-1) (by linarith)]
      linarith [hi (-t),show max (-t) 0 ≤ r from max_le (by linarith) hr.le]
    rw [l (-t) (by linarith)]
    linarith [hi (t-1),show max (t-1) 0 ≤ r from max_le (by linarith) hr.le]

private def height (p d x : E) := ⟪x-p,d⟫ / ⟪d,d⟫

private lemma heightAt {p d : E} (hd : d ≠ 0) {L : ℝ → Frame}
    (normal : ∀ t, Normal d (L t)) (h R : ℝ → ℝ) (x : ℝ × ℂ) :
    height p d (tube p d L h R x) = h x.1 := by
  unfold height tube
  rw [add_sub_right_comm,add_sub_cancel_left,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,normal _ _,mul_zero,add_zero,mul_div_cancel_right₀ _ (real_inner_self_pos.mpr hd).ne']

private lemma inverse {p d : E} (hd : d ≠ 0) {A B L} (m : Moves d A B L)
    {r : ℝ} (hr : 0 < r) {h R} (pr : Profile r h R) :
    ContDiff ℝ ∞ (tube p d L h R) ∧
    ∃ g : E → ℝ × ℂ, ∀ x ∈ band r,
      g (tube p d L h R x) = x ∧ ContDiffAt ℝ ∞ g (tube p d L h R x) := by
  have hc := pr.1
  have rc := pr.2.1
  obtain ⟨k,kc,eq⟩ := pr.2.2.2.2.2.2
  let H := height p d
  let V := fun y => y - (p + H y • d)
  let Z := fun y => (‖V y‖)⁻¹ • V y
  let g := fun y => (H y + k (H y) * (‖V y‖ - r),
    ⟪L (H y) 1,Z y⟫ • (1 : ℂ) + ⟪L (H y) Complex.I,Z y⟫ • Complex.I)
  have Hc : ContDiff ℝ ∞ H := ((contDiff_id.sub contDiff_const).inner ℝ
    contDiff_const).div_const _
  have Vc : ContDiff ℝ ∞ V := contDiff_id.sub (contDiff_const.add (Hc.smul contDiff_const))
  refine ⟨(contDiff_const.add ((hc.comp contDiff_fst).smul contDiff_const)).add
    ((rc.comp contDiff_fst).smul (m.1.comp ((hc.comp contDiff_fst).prodMk contDiff_snd))),g,?_⟩
  rintro ⟨t,z⟩ ⟨_,hz⟩
  have nz : ‖z‖ = 1 := by simpa [mem_sphere] using hz
  let y := tube p d L h R (t,z)
  have he : H y = h t := heightAt hd m.2.1 h R (t,z)
  have ve : V y = R t • L (h t) z := by
    unfold V
    rw [he]
    exact add_sub_cancel_left _ _
  have rp := hr.trans_le (pr.2.2.1 t).2
  have re : ‖V y‖ = R t := by
    rw [ve,norm_smul,Real.norm_of_nonneg rp.le,LinearIsometry.norm_map,nz,mul_one]
  have ze : Z y = L (h t) z := by
    unfold Z
    rw [re,ve,inv_smul_smul₀ rp.ne']
  constructor
  · change g y = (t,z)
    unfold g
    rw [he,re,ze,← eq t,LinearIsometry.inner_map_map,LinearIsometry.inner_map_map]
    simp [Complex.inner, Complex.real_smul]
  · have nc : ContDiffAt ℝ ∞ (fun a => ‖V a‖) y :=
      Vc.contDiffAt.norm ℝ (norm_ne_zero_iff.mp (re.trans_ne rp.ne'))
    have zc : ContDiffAt ℝ ∞ Z y := (nc.inv (re.trans_ne rp.ne')).smul Vc.contDiffAt
    have lc (z : ℂ) : ContDiff ℝ ∞ (fun a => L (H a) z) :=
      m.1.comp (Hc.prodMk contDiff_const)
    exact (Hc.contDiffAt.add ((kc.comp Hc).contDiffAt.mul (nc.sub contDiffAt_const))).prodMk
      ((((lc 1).contDiffAt.inner ℝ zc).smul contDiffAt_const).add
        (((lc Complex.I).contDiffAt.inner ℝ zc).smul contDiffAt_const))

private lemma diskOfFlat {S U : Set E} {p q : E} {D : E ≃ₜ E}
    (flat : FlatEnd S U p q D) : ∃ A, Disk (D '' S) p (q-p) A := by
  obtain ⟨P,dim,orth,r,hr,e⟩ := flat.2.2.2.2
  let i : ℂ ≃ₗᵢ[ℝ] P := (stdOrthonormalBasis ℝ ℂ).repr.trans
    ((stdOrthonormalBasis ℝ P).reindex (finCongr (dim.trans Complex.finrank_real_complex.symm))).repr.symm
  refine ⟨P.subtypeₗᵢ.comp i.toLinearIsometry,fun z =>
    (P.mem_orthogonal _).mp orth _ (i z).property,r,hr,?_⟩
  intro x hx
  rw [e x hx]
  constructor
  · intro h
    exact ⟨i.symm ⟨_,h⟩, congrArg Subtype.val (i.apply_symm_apply ⟨_,h⟩)⟩
  · rintro ⟨z,h⟩
    rw [← h]
    exact (i z).property

private lemma clearance {S T : Set E} {p q : E} (cs : IsCompact S) (ct : IsCompact T)
    (pt : p ∉ T) (qs : q ∉ S)
    (avoid : ∀ t ∈ Ioo (0:ℝ) 1, p + t • (q-p) ∉ S ∪ T)
    {a b : ℝ} (ap : 0 < a) (bp : 0 < b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ x : E, dist x (p + t • (q-p)) < δ →
      (x ∈ S → x ∈ ball p a) ∧ (x ∈ T → x ∈ ball q b) := by
  let K := (S \ ball p a) ∪ (T \ ball q b)
  have ck : IsCompact K := (cs.diff isOpen_ball).union (ct.diff isOpen_ball)
  let f := fun t : ℝ => p + t • (q-p)
  have cf : IsCompact (f '' Icc (0:ℝ) 1) := isCompact_Icc.image (by unfold f; fun_prop)
  have sub : f '' Icc (0:ℝ) 1 ⊆ Kᶜ := by
    rintro _ ⟨t,⟨l,u⟩,rfl⟩
    rcases l.eq_or_lt with h|h
    · subst t
      simp [f,K,pt,ap]
    rcases u.eq_or_lt with e|e
    · subst t
      simp [f,K,qs,bp]
    exact fun h' => avoid t ⟨h,e⟩ (h'.elim (fun s => .inl s.1) (fun s => .inr s.1))
  obtain ⟨δ,pos,thin⟩ := cf.exists_thickening_subset_open ck.isClosed.isOpen_compl sub
  refine ⟨δ,pos,?_⟩
  intro t ht x hx
  have h : x ∉ K := thin (mem_thickening_iff.mpr ⟨f t,⟨t,ht,rfl⟩,hx⟩)
  exact ⟨fun s => by_contra fun e => h (.inl ⟨s,e⟩),
    fun s => by_contra fun e => h (.inr ⟨s,e⟩)⟩

private lemma attach {S T : Set E} {p q : E} (cs : IsCompact S) (ct : IsCompact T)
    (pt : p ∉ T) (qs : q ∉ S) (ne : q ≠ p)
    (avoid : ∀ t ∈ Ioo (0:ℝ) 1, p + t • (q-p) ∉ S ∪ T)
    {A B L} (da : Disk S p (q-p) A) (db : Disk T q (q-p) B)
    (m : Moves (q-p) A B L) (ε : ℝ) (ep : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < ε ∧ r < 1/8 ∧
      (∀ x ∈ ball p (4*r), x ∈ S ↔ x-p ∈ range A) ∧
      (∀ x ∈ ball q (4*r), x ∈ T ↔ x-q ∈ range B) ∧
      ∃ h R, Profile r h R ∧ Attached S T p q r (tube p (q-p) L h R) := by
  obtain ⟨na,a,ap,fa⟩ := da
  obtain ⟨nb,b,bp,fb⟩ := db
  obtain ⟨δ,dp,clear⟩ := clearance cs ct pt qs avoid ap bp
  obtain ⟨r,hr,hmin⟩ := exists_between (show (0:ℝ) < min ε (min (1/8) (min (a/4)
    (min (b/4) (δ/4)))) by positivity)
  simp only [lt_min_iff] at hmin
  obtain ⟨re,s,ra,rb,rd⟩ := hmin
  obtain ⟨h,R,pr,bounds⟩ := profile hr s
  have hd := sub_ne_zero.mpr ne
  obtain ⟨sm,inv⟩ := inverse (p := p) hd m hr pr
  refine ⟨r,hr,re,s,fun x hx => fa x (ball_subset_ball (by linarith) hx),
    fun x hx => fb x (ball_subset_ball (by linarith) hx),h,R,pr,sm,inv,?_⟩
  rintro ⟨t,z⟩ ⟨ht,hz⟩
  change t ∈ Icc (-2*r) (1+2*r) at ht
  have zn : ‖z‖ = 1 := by simpa [mem_sphere] using hz
  let x := tube p (q-p) L h R (t,z)
  change (x ∈ S \ ball p (3*r) ↔ t = -2*r) ∧ (x ∈ T \ ball q (3*r) ↔ t = 1+2*r)
  have hh : height p (q-p) x = h t := heightAt hd m.2.1 h R (t,z)
  have n : dist x (p + h t • (q-p)) = R t := by
    unfold x tube
    dsimp only
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg
      (hr.le.trans (pr.2.2.1 t).2),LinearIsometry.norm_map,zn,mul_one]
  obtain ⟨ub,edge⟩ := bounds t ht
  have near := clear _ (pr.2.2.1 t).1 x (by rw [n]; linarith)
  have zero (hs : x ∈ S) : h t = 0 := by
    obtain ⟨v,hv⟩ := (fa x (near.1 hs)).mp hs
    rw [← hh,height,← hv,na,zero_div]
  have one (hs : x ∈ T) : h t = 1 := by
    obtain ⟨v,hv⟩ := (fb x (near.2 hs)).mp hs
    rw [← hh,height,show x-p = B v + (q-p) by rw [hv]; abel,inner_add_left,nb,zero_add,
      div_self (real_inner_self_pos.mpr hd).ne']
  have first (e : t = -2*r) : h t = 0 ∧ R t = 3*r := by
    rw [(pr.2.2.2.1 t (by linarith)).1,(pr.2.2.2.1 t (by linarith)).2]
    exact ⟨rfl,by linarith⟩
  have last (e : t = 1+2*r) : h t = 1 ∧ R t = 3*r := by
    rw [(pr.2.2.2.2.1 t (by linarith)).1,(pr.2.2.2.2.1 t (by linarith)).2]
    exact ⟨rfl,by linarith⟩
  constructor
  · constructor
    · rintro ⟨hs,ho⟩
      rw [zero hs,zero_smul,add_zero] at n
      rw [mem_ball,n] at ho
      exact (edge (le_antisymm ub (not_lt.mp ho))).resolve_right
        (fun e => zero_ne_one ((zero hs).symm.trans (last e).1))
    · intro e
      obtain ⟨ht0,rt⟩ := first e
      rw [ht0,zero_smul,add_zero,rt] at n
      refine ⟨(fa x (by rw [mem_ball,n]; linarith)).mpr ⟨R t • z,?_⟩,by simp [mem_ball,n]⟩
      unfold x tube
      dsimp only
      rw [ht0,zero_smul,add_zero,m.2.2.1 0 (by norm_num),map_smul,add_sub_cancel_left]
  · constructor
    · rintro ⟨hs,ho⟩
      rw [one hs,one_smul,add_sub_cancel] at n
      rw [mem_ball,n] at ho
      exact (edge (le_antisymm ub (not_lt.mp ho))).resolve_left
        (fun e => zero_ne_one ((first e).1.symm.trans (one hs)))
    · intro e
      obtain ⟨ht1,rt⟩ := last e
      rw [ht1,one_smul,add_sub_cancel,rt] at n
      refine ⟨(fb x (by rw [mem_ball,n]; linarith)).mpr ⟨R t • z,?_⟩,by simp [mem_ball,n]⟩
      unfold x tube
      dsimp only
      rw [ht1,one_smul,add_sub_cancel,m.2.2.2 1 (by norm_num),map_smul,add_sub_cancel_left]

theorem sum : sumType := by
  intro S T U V s t u v su tv dis
  obtain ⟨p,ps,q,qt,D,F,γ,df,ff,line,_,_,_,avoid⟩ :=
    SumArc.join S T U V s t u v su tv dis
  have pv : p ∉ V := fun h => Set.disjoint_left.mp dis (su ps) h
  have qu : q ∉ U := fun h => Set.disjoint_left.mp dis h (tv qt)
  have ne : q ≠ p := fun h => qu (h.symm ▸ su ps)
  have pt : p ∉ F '' T := by
    rintro ⟨y,hy,e⟩
    exact pv ((F.injective (e.trans (ff.2.2.1 p pv).symm)) ▸ tv hy)
  have qs : q ∉ D '' S := by
    rintro ⟨y,hy,e⟩
    exact qu ((D.injective (e.trans (df.2.2.1 q qu).symm)) ▸ su hy)
  obtain ⟨B,nb,flat⟩ := diskOfFlat ff
  refine ⟨p,ps,q,qt,D,F,df,ff,diskOfFlat df,⟨B,?_,flat⟩,?_⟩
  · intro z
    rw [← neg_sub p q,inner_neg_right,nb,neg_zero]
  intro A B' da db
  obtain ⟨L,m⟩ := frames _ _ _ da.1 db.1
  exact ⟨L,m,attach (s.2.1.image D.continuous) (t.2.1.image F.continuous)
    pt qs ne (fun x hx => by rw [← line x]; exact avoid x hx) da db m⟩

theorem twist : twistType := by
  intro e he a ha
  obtain ⟨h,l,eq⟩ := Cap.lift e he
  obtain ⟨χ,δ,pos,_,_,_,one,zero,c,b⟩ := Cap.collar h l a ha
  refine ⟨fun p => Cap.blend h (χ p.1) p.2,c,fun t => (b t).1,
    ⟨δ,pos,?_⟩,?_⟩
  · intro t ht x
    simp [Cap.blend,one t ht,eq x]
  · intro t ht x
    simp [Cap.blend,zero t ht]

end JointTopology.SumEmbedding
