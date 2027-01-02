import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.WeakGaugeProducts
import MathGenome.Internal.FourierSobolev.P102.U4.ACL
import MathGenome.Internal.FourierSobolev.P102.U4.DifferenceQuotientConverse
import MathGenome.Internal.LinearPDE.P201.Heat.DistributionRegularity

noncomputable section
open MeasureTheory P201Specs P201Specs.Elliptic.LocalW2p
namespace IndexGeometry.GEO12.WeakGaugeProducts
open GaugeSpaces Gauge WeakGaugeGain
variable {V : Domain 4} {r n : ℕ}
abbrev Dist (V : Domain 4) := Distribution ℝ V
abbrev FunR := X → ℝ
abbrev reg (V : Domain 4) (f : FunR) := regularDistribution V f
abbrev LI (V : Domain 4) (f : FunR) := LocallyIntegrableOn f V volume
def D (V : Domain 4) (i : I) : Dist V →ₗ[ℝ] Dist V where
  toFun := distributionDerivative {i}
  map_add' := by
    intro T S
    ext φ
    simp [distributionDerivative, P102.U4.distributionPartial]
  map_smul' := by
    intro c T
    ext φ
    simp [distributionDerivative, P102.U4.distributionPartial]

variable {f g h k : FunR}
theorem rsm (hf : LI V f) (c : ℝ) : reg V (c • f) = c • reg V f := by
  ext φ
  rw [smul_apply, P102.U4.regular_pairing 4 ℝ V _ (hf.smul c) φ,
    P102.U4.regular_pairing 4 ℝ V _ hf φ]
  simp only [Pi.smul_apply,smul_eq_mul,← integral_const_mul,mul_assoc]

theorem rsub (hf : LI V f) (hg : LI V g) :
    reg V (f-g) = reg V f - reg V g := P201.Heat.regularDistribution_sub hf hg

theorem radd (hf : LI V f) (hg : LI V g) :
    reg V (f+g) = reg V f + reg V g := by
  have hn := rsm hg (-1)
  simp only [neg_one_smul] at hn
  simpa only [sub_neg_eq_add, hn] using rsub hf hg.neg

theorem liSum (f : Fin n → FunR) (hf : ∀ j, LI V (f j)) : LI V (∑ j, f j) :=
  Finset.sum_induction f (LI V) (fun _ _ => LocallyIntegrableOn.add)
    locallyIntegrableOn_zero (fun j _ => hf j)

theorem rsum (f : Fin n → FunR) (hf : ∀ j, LI V (f j)) :
    reg V (∑ j, f j) = ∑ j, reg V (f j) :=
  P201.Heat.regularDistribution_sum _ _ (fun j _ => hf j)

theorem leibniz (i : I) (hf : LI V f) (hg : LI V g) (hh : LI V h) (hk : LI V k)
    (hp : LI V (f*g)) (hq : LI V (g*h)) (hr : LI V (f*k))
    (df : D V i (reg V f) = reg V h) (dg : D V i (reg V g) = reg V k) :
    D V i (reg V (f*g)) = reg V (g*h) + reg V (f*k) := by
  rw [← radd hq hr]
  have acl := P102.U4.acl_characterization 4 (by decide) ℝ V i
  obtain ⟨a,ha,da⟩ := (acl f h hf hh).mp df
  obtain ⟨b,hb,db⟩ := (acl g k hg hk).mp dg
  apply (acl _ _ hp (hq.add hr)).mpr
  refine ⟨a*b, ha.mul hb, ?_⟩
  filter_upwards [da, db, P102.U4.ACL.ae_on_fibers (Ω := V) i ha,
    P102.U4.ACL.ae_on_fibers (Ω := V) i hb] with z hz wz ea eb
  refine ⟨fun l r hl => (hz.1 l r hl).mul (wz.1 l r hl), ?_⟩
  filter_upwards [hz.2,wz.2,ea,eb] with t ht wt et ft
  simp only [Pi.mul_apply, Pi.add_apply, et, ft]
  rw [mul_comm (b _)]
  exact ht.mul wt

local instance : ENNReal.HolderTriple 4 4 2 := by
  constructor
  apply ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness) |>.mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

theorem two (hf : LocallyMemLp V 4 f) : LocallyMemLp V 2 f := by
  intro U hU
  let : IsFiniteMeasure (domainMeasure U) :=
    ⟨by rw [domainMeasure, Measure.restrict_apply_univ]
        exact (measure_mono subset_closure).trans_lt hU.1.measure_lt_top⟩
  exact (show MemLp f 4 (domainMeasure U) from hf U hU).mono_exponent (by norm_num)

theorem liMul (hf : LocallyMemLp V 2 f) (hg : LocallyMemLp V 2 g) : LI V (f*g) := by
  have h : LocallyMemLp V 1 (f*g) := fun U hu => (hf U hu).mul (hg U hu)
  exact h.locallyIntegrableOn le_rfl

variable {E : Type} [AddCommGroup E] [Module ℝ E]
variable {L : Dist V →ₗ[ℝ] E}
def Good (L : Dist V →ₗ[ℝ] E) (f : FunR) := LI V f ∧ L (reg V f) = 0

theorem Good.sub (hf : Good L f) (hg : Good L g) : Good L (f-g) :=
  ⟨hf.1.sub hg.1, by rw [rsub hf.1 hg.1,map_sub,hf.2,hg.2,sub_zero]⟩

theorem Good.add (hf : Good L f) (hg : Good L g) : Good L (f+g) :=
  ⟨hf.1.add hg.1, by rw [radd hf.1 hg.1,map_add,hf.2,hg.2,add_zero]⟩

theorem Good.scale (hf : Good L f) (c : ℝ) : Good L (c • f) :=
  ⟨hf.1.smul c, by rw [rsm hf.1,map_smul,hf.2,smul_zero]⟩

theorem goodSum {a : Fin n → FunR} (ha : ∀ j, Good L (a j)) : Good L (∑ j, a j) :=
  ⟨liSum a (fun j => (ha j).1), by
    rw [rsum a (fun j => (ha j).1),map_sum]
    exact Finset.sum_eq_zero fun j _ => (ha j).2⟩

abbrev Vec (n : ℕ) := Fin n → FunR
def mix (u : Vec n) (B : Fin n → Mat r) (x : X) : Mat r := ∑ j, u j x • B j

def basis (e : Coordinates r n) (i : I) (j : Fin n) := e.symm (Pi.single j 1) i

theorem reconstruct (e : Coordinates r n) (w : X → I → Mat r) (i : I) :
    (fun x => w x i) = mix (fun j x => e (w x) j) (basis e i) := by
  funext x
  have he : e (w x) = ∑ j, e (w x) j • (Pi.single j 1 : Fin n → ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  have h := congrArg e.symm he
  rw [LinearEquiv.symm_apply_apply,map_sum] at h
  simpa only [mix,basis,map_smul,Finset.sum_apply,Pi.smul_apply] using congrFun h i

variable {u v w : Vec n}
variable (G : StructureGroup r) (Z : Mat r) (B C H : Fin n → Mat r)

theorem lin :
    (fun x => G.inner (mix u B x) Z) = ∑ j, G.inner (B j) Z • u j := by
  ext x
  simp only [mix,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem quad (hu : ∀ j l, Good L (u j * v l)) :
    Good L (fun x => G.inner (mix u B x * mix v C x) Z) := by
  have eq : (fun x => G.inner (mix u B x * mix v C x) Z) =
      ∑ j, ∑ l, G.inner (B j * C l) Z • (u j * v l) := by
    ext x
    simp only [mix,Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
      map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_apply,
      Pi.smul_apply,Pi.mul_apply,smul_eq_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [eq]
  exact goodSum fun j => goodSum fun l => (hu j l).scale _

theorem bracket (x : X) :
    mix u B x * Z - Z * mix u B x = mix u (fun j => B j * Z - Z * B j) x := by
  simp only [mix,Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    smul_sub,Finset.sum_sub_distrib]

theorem pair (hu : ∀ j l, Good L (v l * u j)) :
    Good L (fun x => G.inner (mix u B x) (mix v C x)) := by
  have eq : (fun x => G.inner (mix u B x) (mix v C x)) =
      ∑ l, ∑ j, G.inner (B j) (C l) • (v l * u j) := by
    ext x
    simp only [mix,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
      Finset.sum_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [eq]
  exact goodSum fun j => goodSum fun l => (hu l j).scale _

theorem triple (hu : ∀ j l t, Good L (w t * u j * v l)) :
    Good L (fun x => G.inner (mix u B x * mix v C x) (mix w H x)) := by
  have eq : (fun x => G.inner (mix u B x * mix v C x) (mix w H x)) =
      ∑ t, ∑ l, ∑ j, G.inner (B j * C l) (H t) • (w t * u j * v l) := by
    ext x
    simp only [mix,Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
      map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_apply,
      Pi.smul_apply,Pi.mul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro t _
    ring
  rw [eq]
  exact goodSum fun l => goodSum fun j => goodSum fun t => (hu t j l).scale _

theorem linD (i : I) (hu : ∀ j, LI V (u j)) (hv : ∀ j, LI V (v j))
    (hd : ∀ j, D V i (reg V (u j)) = reg V (v j)) :
    D V i (reg V (fun x => G.inner (mix u B x) Z)) =
      reg V (fun x => G.inner (mix v B x) Z) := by
  rw [lin,lin,rsum _ (fun j => (hu j).smul _),rsum _ (fun j => (hv j).smul _),map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [rsm (hu j),map_smul,hd,rsm (hv j)]

theorem derive (e : Coordinates r n) (A : I → Coeff V 2 r 1)
    (u : Vec n) (d : I → Vec n)
    (va : ∀ i x, value (A i) x = mix u (basis e i) x)
    (pa : ∀ i j x, partialAt (A i) j x = mix (d j) (basis e i) x)
    (du : ∀ i l, D V i (reg V (u l)) = reg V (d i l))
    (gu : ∀ l, Good L (u l)) (gd : ∀ i l, Good L (d i l))
    (gq : ∀ j l, Good L (u j * u l)) (gp : ∀ j i l, Good L (u j * d i l))
    (gt : ∀ s j l, Good L (u s * u j * u l)) :
    let U := fun i => reg V (fun x => G.inner (value (A i) x) Z)
    let F := fun i j => reg V (fun x => G.inner (strength A i j x) Z)
    let R := fun i j s => reg V (fun x => G.inner (strength A i j x)
      (value (A s) x * Z - Z * value (A s) x))
    (∀ i, L (U i) = 0) ∧ (∀ i j, L (D V j (U i)) = 0) ∧
    (∀ i j, L (F i j) = 0) ∧ (∀ i j s, L (R i j s) = 0) ∧
    (∀ i j s, L (D V s (F i j) - (D V s (D V i (U j)) - D V s (D V j (U i)))) = 0) := by
  intro U F R
  let b := basis e
  let p := fun i j x => G.inner (mix (d i) (b j) x) Z
  let q := fun i j x => G.inner (mix u (b i) x * mix u (b j) x) Z
  have pu (i) : L (U i) = 0 := by
    simp only [U,va,lin]
    exact (goodSum fun j => (gu j).scale (G.inner (b i j) Z)).2
  have pp (i j) : Good L (p i j) := by
    unfold p
    rw [lin]
    exact goodSum fun l => (gd i l).scale _
  have pq (i j) : Good L (q i j) := quad G Z _ _ gq
  have dp (i j) : D V i (U j) = reg V (p i j) := by
    simp only [U,va]
    exact linD G Z (b j) i (fun l => (gu l).1) (fun l => (gd i l).1) (du i)
  have ef (i j) : F i j = reg V (p i j) - reg V (p j i) +
      (reg V (q i j) - reg V (q j i)) := by
    rw [← rsub (pp i j).1 (pp j i).1, ← rsub (pq i j).1 (pq j i).1,
      ← radd ((pp i j).sub (pp j i)).1 ((pq i j).sub (pq j i)).1]
    unfold F
    congr 1
    funext x
    simp only [strength,pa,va,map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,
      Pi.add_apply,Pi.sub_apply,p,q,b]
  have dq (s i j) : L (D V s (reg V (q i j))) = 0 := by
    suffices Good (L.comp (D V s)) (q i j) from this.2
    apply quad
    intro l t
    refine ⟨(gq l t).1, ?_⟩
    rw [LinearMap.comp_apply,leibniz s (gu l).1 (gu t).1 (gd s l).1 (gd s t).1
      (gq l t).1 (gp t s l).1 (gp l s t).1 (du s l) (du s t),map_add,
      (gp t s l).2,(gp l s t).2,add_zero]
  refine ⟨pu,fun i j => by rw [dp]; exact (pp j i).2, ?_, ?_, ?_⟩
  · intro i j
    rw [ef,map_add,map_sub,map_sub,(pp i j).2,(pp j i).2,(pq i j).2,(pq j i).2]
    simp
  · intro i j s
    let H := fun l => b s l * Z - Z * b s l
    have hd (a c) := pair (L := L) (u := d a) (v := u) G (b c) H (fun l t => gp t a l)
    have hc (a c) := triple (L := L) (u := u) (v := u) (w := u) G (b a) (b c) H
      (fun l t z => gt z l t)
    have hR := ((hd i j).sub (hd j i)).add ((hc i j).sub (hc j i))
    unfold R
    simp only [strength,va,pa,bracket Z,map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply]
    exact hR.2
  · intro i j s
    rw [ef,dp,dp,map_add,map_sub (D V s),map_sub (D V s),add_sub_cancel_left,map_sub,dq,dq,sub_zero]

theorem products : Specs.IndexGeometry.GEO12.WeakGaugeProducts.products := by
  intro V r n e A u d reg' D' hu hd du E _ _ Q K ku kd kq kp kt G Z _ U F R
  have va (i : I) : value (A i) = mix u (basis e i) :=
    reconstruct e (fun x j => value (A j) x) i
  have pa (i j : I) : partialAt (A i) j = mix (d j) (basis e i) :=
    reconstruct e (fun x k => partialAt (A k) j x) i
  have ld (i l) : LocallyMemLp V 2 (d i l) := by
    intro W hW
    exact (hd i l).mono_measure (Measure.restrict_mono
      (show (W : Set X) ⊆ V from subset_closure.trans hW.2) le_rfl)
  have lq (j l) : LocallyMemLp V 2 (u j * u l) :=
    fun W hW => (hu j W hW).mul (hu l W hW)
  let L := fun g : SmoothCoefficient ℝ V =>
    Q.comp (P102.U4.distributionMultiplier g).toLinearMap
  have allg (g : SmoothCoefficient ℝ V) :=
    derive (L := L g) G Z e A u d (fun i => congrFun (va i))
      (fun i j => congrFun (pa i j)) du
      (fun l => ⟨(hu l).locallyIntegrableOn (by norm_num), ku l g⟩)
      (fun i l => ⟨(ld i l).locallyIntegrableOn (by norm_num), kd i l g⟩)
      (fun j l => ⟨(lq j l).locallyIntegrableOn (by norm_num), kq j l g⟩)
      (fun j i l => ⟨liMul (two (hu j)) (ld i l), kp j i l g⟩)
      (fun s j l => ⟨liMul (lq s j) (two (hu l)), kt s j l g⟩)
  exact ⟨fun i g => (allg g).1 i, fun i j g => (allg g).2.1 i j,
    fun i j g => (allg g).2.2.1 i j, fun i j s g => (allg g).2.2.2.1 i j s,
    fun i j s g => (allg g).2.2.2.2 i j s⟩

end IndexGeometry.GEO12.WeakGaugeProducts
