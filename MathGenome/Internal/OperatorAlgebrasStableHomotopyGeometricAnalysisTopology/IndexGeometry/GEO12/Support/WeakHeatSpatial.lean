import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.WeakHeatSpatial
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.WeakHeatEnergy

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal
namespace IndexGeometry.GEO12.Support.WeakHeat
open Specs.IndexGeometry.GEO12.WeakHeat

variable {n k : ℕ} {Q : Cylinder n} {P : Operator n} {K L : Set (Point n)}
  {u s : Scalar n} {g H : Fin n → Scalar n} {C D E N R lam : ℝ}

private theorem coeff_sub {m : ℕ} (h : CoeffBound Q K k P R) (hs : L ⊆ K) (hm : m ≤ k) :
    CoeffBound Q L m P R :=
  ⟨fun i j d hd z hz => h.1 i j d (hd.trans hm) z (hs hz),
   fun i d hd z hz => h.2.1 i d (hd.trans hm) z (hs hz),
   fun d hd z hz => h.2.2 d (hd.trans hm) z (hs hz)⟩

private theorem order_one (h : Equation P K (k+1) C N u g H s) :
    Equation P K 1 C N u g H s := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih h.lower

private theorem axes_unit (i : Fin n) : ‖axis i‖ ≤ 1 := (norm_axis i).le

private def stepCost (n k : ℕ) (R C D E : ℝ) :=
  let T := Reg.prodCost E R k
  let A := (n:ℝ)^2 * T
  max (max C D) (max (2*(A+C)) (2*(2*(A+T)+C)))

private theorem differentiated (hk : IsCompact K) (hs : K ⊆ Q.region)
    (hp : Parabolic Q P lam) (hb : CoeffBound Q K (k+1) P R)
    (h : Equation P K (k+1) C N u g H s)
    (hu : Spatial K E N k u) (hg : ∀ i, Spatial K E N k (g i))
    (i : Fin n) {G : Fin n → Scalar n}
    (hd : ∀ j, HasPartial K (axis i) (g j) (G j))
    (hG : ∀ j, SquareBound K (G j) D N) :
    ∃ H' s', Equation P K k (stepCost n k R C D E) N (g i) G H' s' := by
  choose dH hH rH using fun j => (h.flux j).next i
  obtain ⟨ds,hds,rs⟩ := h.source.next i
  have prod {a v : Scalar n} (ha : ContDiffOn ℝ ∞ a Q.region)
      (hb' : BoundedJet Q K (k+1) a R) (hv : Spatial K E N k v) :=
    hv.mul hk hs axes_unit ((JetBound.mk ha hb').deriv hs (axes_unit i))
  refine ⟨_,_,(h.grad i).mono ((le_max_left C D).trans (le_max_left _ _)),
    fun j => (hG j).mono ((le_max_right C D).trans (le_max_left _ _)),
    fun j => (h.deriv i).swap (h.deriv j) (hd j),?_,?_,
    differentiate_evolution hk hs hp h.balance (h.deriv i) hd hH hds⟩
  · intro l
    have t := Reg.sum hk (fun j => prod (hp.2.1 l j) (hb.1 l j) (hg j))
    exact (t.add (rH l) hk).weaken Subset.rfl ((le_max_left _ _).trans (le_max_right _ _))
  · have t := Reg.sum hk (fun j => prod (hp.2.2.1 j) (hb.2.1 j) (hg j))
    exact ((t.add (prod hp.2.2.2.1 hb.2.2 hu) hk).add rs hk).weaken Subset.rfl
      ((le_max_right _ _).trans (le_max_right _ _))

/-- Bootstrap the equation with rough flux and source on nested patches. -/
theorem spatialBootstrap (Q : Cylinder n) (x : Point n) (hx : x ∈ Q.region)
    (lam R : ℝ) (k : ℕ) (b C : ℝ) (hb : 0 < b) (hs : patch Q x b ⊆ Q.region)
    (hc : 0 < C) :
    ∃ r D : ℝ, 0 < r ∧ r ≤ b ∧ C ≤ D ∧
    ∀ (P : Operator n) (u : Scalar n) (g H : Fin n → Scalar n) (s : Scalar n) (N : ℝ),
      0 ≤ N → Parabolic Q P lam → CoeffBound Q (patch Q x b) k P R →
      Equation P (patch Q x b) k C N u g H s →
      Spatial (patch Q x r) D N k u ∧ ∀ j, Spatial (patch Q x r) D N k (g j) := by
  induction k generalizing b C with
  | zero =>
    exact ⟨b,C,hb,le_rfl,le_rfl,fun _ _ _ _ _ _ _ _ _ h => ⟨h.val,h.grad⟩⟩
  | succ k ih =>
    obtain ⟨a,E,ha,hab,hE,first⟩ := ih b C hb hs hc
    have ab : patch Q x a ⊆ patch Q x b := patch_mono hab
    obtain ⟨t,D,ht,hta,hD,gain⟩ := spatialGain Q x a hx ha (ab.trans hs) lam R C hc
    have ta : patch Q x t ⊆ patch Q x a := patch_mono hta.le
    have tb := ta.trans ab
    let M := stepCost n k R C D E
    have hm : C ≤ M := (le_max_left C D).trans (le_max_left _ _)
    obtain ⟨r,B,hr,hrt,_,last⟩ := ih t M ht (tb.trans hs) (hc.trans_le hm)
    have rt : patch Q x r ⊆ patch Q x t := patch_mono hrt
    have cd := hE.trans (le_max_left E B)
    refine ⟨r,max E B,hr,hrt.trans (hta.le.trans hab),cd,?_⟩
    intro P u g H s N hn hp hcoeff he
    obtain ⟨hu,hg⟩ := first P u g H s N hn hp
      (coeff_sub hcoeff Subset.rfl (Nat.le_succ k)) he.lower
    have htEq := he.restrict tb
    have hgrad := gain P u g H s N hn hp (coeff_sub hcoeff ab (by omega))
      (order_one (he.restrict ab))
    have hrEq := htEq.restrict rt
    refine ⟨⟨hrEq.val.mono cd,fun i => ⟨g i,hrEq.deriv i,
      (hg i).weaken (rt.trans ta) (le_max_left _ _)⟩⟩,fun j =>
      ⟨(hrEq.grad j).mono cd,fun i => ?_⟩⟩
    choose G hd hG using hgrad i
    have hct := coeff_sub hcoeff tb le_rfl
    obtain ⟨H',s',hnew⟩ := differentiated (compact_patch _ _ _) (tb.trans hs) hp hct
      htEq (hu.weaken ta le_rfl) (fun l => (hg l).weaken ta le_rfl) i hd hG
    have hfinal := last P (g i) G H' s' N hn hp (coeff_sub hct Subset.rfl (Nat.le_succ k)) hnew
    exact ⟨G j,(hd j).restrict rt,(hfinal.2 j).weaken Subset.rfl (le_max_right _ _)⟩

private theorem zero_spatial (K : Set (Point n)) (hc : 0 ≤ C) (N : ℝ) (k : ℕ) :
    Spatial K C N k 0 := by
  have h : SquareBound K (0 : Scalar n) C N := by
    refine ⟨MemLp.zero,?_⟩
    simpa using mul_nonneg hc (sq_nonneg N)
  induction k with
  | zero => exact h
  | succ k ih =>
    exact ⟨h,fun i => ⟨0,⟨h.mem,h.mem,by intro φ _ _ _; simp⟩,ih⟩⟩

theorem spatialRegularity : spatialRegularitySpec := by
  intro n Q L hl hs k
  refine ⟨k,le_rfl,?_⟩
  intro lam R x hx hn
  obtain ⟨b,A,hb,hA,hbl,initial⟩ := local_gradient hl hs hx hn lam R
  let K := patch Q x b
  have hk : IsCompact K := compact_patch _ _ _
  have hq : K ⊆ Q.region := hbl.trans hs
  let C := max (max 1 A) (volume.real K)
  have h1 : 1 ≤ C := (le_max_left 1 A).trans (le_max_left _ _)
  have ha : A ≤ C := (le_max_right 1 A).trans (le_max_left _ _)
  have hc := zero_lt_one.trans_le h1
  obtain ⟨r,D,hr,hrb,hD,boot⟩ := spatialBootstrap Q x hx lam R k b C hb hq hc
  have hrk : patch Q x r ⊆ K := patch_mono hrb
  refine ⟨r,D,hr,hc.trans_le hD,hrk.trans hbl,?_⟩
  intro P hp hbnd f u hw F hF hf S N
  have hN : 0 ≤ N := add_nonneg ENNReal.toReal_nonneg hF
  obtain ⟨g,heg,hg,hj,hg'⟩ := initial P hp (coeff_sub hbnd Subset.rfl (Nat.zero_le _))
    f u hw F hF (fun d hd => hf d (hd.trans (Nat.zero_le _)))
  have hu : SquareBound K u 1 N := by
    have hm := hw.2.1 L hl hs
    refine ⟨hw.2.1 K hk hq,?_⟩
    apply (setIntegral_mono_set hm.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall hbl)).trans
    rw [square_integral hm,one_mul]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg (le_add_of_nonneg_right hF) _
  have hjet : JetBound Q K k f N :=
    ⟨hw.1,fun d hd z hz => (hf d hd z (hbl hz)).trans
      (le_add_of_nonneg_left ENNReal.toReal_nonneg)⟩
  have hbal : Balance K (evolutionLaw P u g 0 f) := by
    have heq : evolutionLaw P u g 0 f = heatLaw P f u g := by
      simp [evolutionLaw,heatLaw]
    rw [heq]
    exact hj.balance hq
  have he : Equation P K k C N u g 0 f :=
    ⟨hu.mono h1,fun i => (SquareBound.of_grad (fun j => heg j K hk hq) hg' i).mono ha,
     fun i => gradient_partial hk hq hw.2.1 heg i (hg i),
     fun _ => zero_spatial K hc.le N k,
     (Reg.of_jet hk hq axes_unit hjet).weaken Subset.rfl (le_max_right _ _),hbal⟩
  have ht := he.restrict hrk
  exact ⟨g,⟨ht.val.mono hD,fun i => (ht.grad i).mono hD,ht.deriv,
    fun i => (ht.flux i).weaken Subset.rfl hD,ht.source.weaken Subset.rfl hD,ht.balance⟩,
    boot P u g 0 f N hN hp (coeff_sub hbnd hbl le_rfl) he⟩

end IndexGeometry.GEO12.Support.WeakHeat
