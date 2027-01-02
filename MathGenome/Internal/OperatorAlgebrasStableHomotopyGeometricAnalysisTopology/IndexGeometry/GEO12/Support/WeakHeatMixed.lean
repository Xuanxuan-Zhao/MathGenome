import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.WeakHeatMixed
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.WeakHeatSpatial

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal
namespace IndexGeometry.GEO12.Support.WeakHeat
open Specs.IndexGeometry.GEO12.WeakHeat

variable {n k d : ℕ} {Q : Cylinder n} {P : Operator n} {K : Set (Point n)}
  {u v f : Scalar n} {g : Fin n → Scalar n} {C D N R lam : ℝ}

namespace Mixed

/-- Up to k spatial differentiations, each followed by up to d arbitrary ones. -/
def Layers (K : Set (Point n)) (C N : ℝ) (d : ℕ) : ℕ → Scalar n → Prop
  | 0, u => Reg K fullAxes C N d u
  | k+1, u => Reg K fullAxes C N d u ∧
      ∀ i, ∃ v, HasPartial K (axis i) u v ∧ Layers K C N d k v

namespace Layers

theorem root (h : Layers K C N d k u) : Reg K fullAxes C N d u := by
  cases k
  · exact h
  · exact h.1

theorem child (h : Layers K C N d (k+1) u) (i : Fin n) :
    ∃ v, HasPartial K (axis i) u v ∧ Layers K C N d k v := h.2 i

theorem init (h : Spatial K C N k u) : Layers K C N 0 k u := by
  induction k generalizing u with
  | zero => exact h.base
  | succ k ih =>
    refine ⟨h.base,fun i => ?_⟩
    obtain ⟨w,hw,h'⟩ := h.next i
    exact ⟨w,hw,ih h'⟩

theorem mono (h : Layers K C N d k u) (hle : C ≤ D) : Layers K D N d k u := by
  induction k generalizing u with
  | zero => exact h.root.weaken Subset.rfl hle
  | succ k ih =>
    refine ⟨h.root.weaken Subset.rfl hle,fun i => ?_⟩
    obtain ⟨w,hw,h'⟩ := h.child i
    exact ⟨w,hw,ih h'⟩

theorem drop (h : Layers K C N d (k+1) u) : Layers K C N d k u := by
  induction k generalizing u with
  | zero => exact h.root
  | succ k ih =>
    refine ⟨h.root,fun i => ?_⟩
    obtain ⟨w,hw,h'⟩ := h.child i
    exact ⟨w,hw,ih h'⟩

theorem add (h : Layers K C N d k u) (h' : Layers K D N d k v) (hk : IsCompact K) :
    Layers K (2*(C+D)) N d k (u+v) := by
  induction k generalizing u v with
  | zero => exact h.root.add h'.root hk
  | succ k ih =>
    refine ⟨h.root.add h'.root hk,fun i => ?_⟩
    obtain ⟨a,ha,ha'⟩ := h.child i
    obtain ⟨b,hb,hb'⟩ := h'.child i
    exact ⟨_,ha.add hk hb,ih ha' hb'⟩

theorem sum {U : Fin n → Scalar n} (hk : IsCompact K) (h : ∀ i, Layers K C N d k (U i)) :
    Layers K ((n:ℝ)^2*C) N d k (fun z => ∑ i, U i z) := by
  induction k generalizing U with
  | zero => exact Reg.sum hk fun i => (h i).root
  | succ k ih =>
    refine ⟨Reg.sum hk (fun i => (h i).root),fun i => ?_⟩
    choose V hv hv' using fun j => (h j).child i
    exact ⟨_,HasPartial.sum hk hv,ih hv'⟩

theorem unit_axes (i : Option (Fin n)) : ‖fullAxes i‖ ≤ 1 := by
  cases i with
  | none => simp [fullAxes,Prod.norm_def]
  | some i => exact (norm_axis i).le

def cost (C R : ℝ) (d : ℕ) : ℕ → ℝ
  | 0 => Reg.prodCost C R d
  | k+1 => max (Reg.prodCost C R d) (2*(cost C R d k + cost C R d k))

theorem mul (h : Layers K C N d k u) (hk : IsCompact K) (hs : K ⊆ Q.region)
    (hv : JetBound Q K (d+k) v R) :
    Layers K (cost C R d k) N d k (v*u) := by
  induction k generalizing u v with
  | zero => exact h.root.mul hk hs unit_axes hv
  | succ k ih =>
    have hj : JetBound Q K d v R := ⟨hv.smooth,fun j hj => hv.bound j (by omega)⟩
    rw [cost]
    refine ⟨(h.root.mul hk hs unit_axes hj).weaken Subset.rfl (le_max_left _ _),fun i => ?_⟩
    obtain ⟨w,hw,h'⟩ := h.child i
    have hj' : JetBound Q K (d+k) v R := ⟨hv.smooth,fun j hj => hv.bound j (by omega)⟩
    exact ⟨_,hw.mul_smooth hk hs hv.smooth,
      ((ih h' hj').add (ih h.drop (hv.deriv hs (norm_axis i).le)) hk).mono (le_max_right _ _)⟩

theorem jet (hk : IsCompact K) (hs : K ⊆ Q.region) (hf : JetBound Q K (d+k) f N) :
    Layers K (volume.real K) N d k f := by
  induction k generalizing f with
  | zero => exact Reg.of_jet hk hs unit_axes hf
  | succ k ih =>
    have hj : JetBound Q K d f N := ⟨hf.smooth,fun j hj => hf.bound j (by omega)⟩
    exact ⟨Reg.of_jet hk hs unit_axes hj,fun i =>
      ⟨_,smooth_partial hk hs hf.smooth,ih (hf.deriv hs (norm_axis i).le)⟩⟩

theorem upgradeRoot (h : Layers K C N d (k+1) u) (ht : HasPartial K (0,1) u v)
    (hv : Layers K D N d k v) : Reg K fullAxes (max C D) N (d+1) u := by
  refine ⟨h.root.base.mono (le_max_left _ _),?_⟩
  rintro (_|i)
  · exact ⟨v,ht,hv.root.weaken Subset.rfl (le_max_right _ _)⟩
  · obtain ⟨w,hw,h'⟩ := h.child i
    exact ⟨w,hw,h'.root.weaken Subset.rfl (le_max_left _ _)⟩

theorem upgrade (h : Layers K C N d (k+1) u) (ht : HasPartial K (0,1) u v)
    (hv : Layers K D N d k v) : Layers K (max C D) N (d+1) k u := by
  induction k generalizing u v with
  | zero => exact h.upgradeRoot ht hv
  | succ k ih =>
    refine ⟨h.upgradeRoot ht hv,fun i => ?_⟩
    obtain ⟨w,hw,h'⟩ := h.child i
    obtain ⟨z,hz,hz'⟩ := hv.child i
    exact ⟨w,hw,ih h' (hw.swap ht hz) hz'⟩

end Layers

/-- Recover the time partial directly from the patch balance, keeping the
divergence in flux form until its spatial partials have been selected. -/
theorem timePartial {q q' : Fin n → Scalar n} {s : Scalar n}
    (hk : IsCompact K) (hu : MemLp u 2 (volume.restrict K))
    (hs : MemLp s 2 (volume.restrict K))
    (hb : Balance K ⟨u,-q,s⟩)
    (hd : ∀ i, HasPartial K (axis i) (q i) (q' i)) :
    HasPartial K (0,1) u (fun z => (∑ i, q' i z) + s z) := by
  refine ⟨hu,(memLp_finsetSum _ (fun i _ => (hd i).der)).add hs,?_⟩
  intro φ hc hp ht
  have he := hb φ hc hp ht
  rw [pair_split hk hc hu (fun i => (hd i).val.neg) hs] at he
  have hm := compact_mem (p := 2) hk hc.continuous.continuousOn
  have hi (i : Fin n) (_ : i ∈ Finset.univ) : IntegrableOn (fun z => φ z * q' i z) K :=
    hm.integrable_mul (hd i).der
  have hj : IntegrableOn (fun z => φ z * s z) K := hm.integrable_mul hs
  simp only [Pi.neg_apply,mul_neg,integral_neg,Finset.sum_neg_distrib] at he
  simp only [mul_add,Finset.mul_sum,integral_add (integrable_finsetSum _ hi) hj,
    integral_finsetSum _ hi,fun i => (hd i).weak φ hc hp ht,Finset.sum_neg_distrib]
  linarith

/-- One time derivative costs two spatial derivatives, including for the
specified gradient of the weak solution. -/
theorem step (hk : IsCompact K) (hs : K ⊆ Q.region) (d k : ℕ) (C R : ℝ) :
    ∃ D : ℝ, C ≤ D ∧
    ∀ (P : Operator n) (lam : ℝ) (f u : Scalar n) (g : Fin n → Scalar n) (N : ℝ),
    Parabolic Q P lam → CoeffBound Q K (d+(k+2)) P R → JetBound Q K (d+(k+2)) f N →
    Balance K (heatLaw P f u g) → (∀ i, HasPartial K (axis i) u (g i)) →
    Layers K C N d (k+2) u → (∀ i, Layers K C N d (k+2) (g i)) →
    Layers K D N (d+1) k u ∧ ∀ i, Layers K D N (d+1) k (g i) := by
  let T := Layers.cost C R d (k+2)
  let A := (n:ℝ)^2*T
  let B := 2*(2*(A+T)+volume.real K)
  let E := 2*((n:ℝ)^2*A+B)
  refine ⟨max C E,le_max_left _ _,?_⟩
  intro P lam f u g N hp hb hf hbal hgrad hu hg
  let q := fun (i : Fin n) (z : Point n) => ∑ j, P.A i j z * g j z
  have hq (i : Fin n) : Layers K A N d (k+2) (q i) :=
    Layers.sum hk fun j => (hg j).mul hk hs ⟨hp.2.1 i j,hb.1 i j⟩
  let s := (heatLaw P f u g).r
  have hsrc : Layers K B N d (k+2) s :=
    ((Layers.sum hk fun i => (hg i).mul hk hs ⟨hp.2.2.1 i,hb.2.1 i⟩).add
      (hu.mul hk hs ⟨hp.2.2.2.1,hb.2.2⟩) hk).add
        (Layers.jet (d := d) (k := k+2) hk hs hf) hk
  choose q' hd hq' using fun i => (hq i).child i
  have ht := timePartial hk hu.root.base.mem hsrc.root.base.mem hbal hd
  have hv : Layers K E N d (k+1) (fun z => (∑ i, q' i z) + s z) :=
    (Layers.sum hk hq').add hsrc.drop hk
  refine ⟨hu.drop.upgrade ht hv.drop,fun i => ?_⟩
  obtain ⟨w,hw,hw'⟩ := hv.child i
  exact (hg i).drop.upgrade ((hgrad i).swap ht hw) hw'

theorem bootstrap (hk : IsCompact K) (hs : K ⊆ Q.region) (d k : ℕ) (C R : ℝ) :
    ∃ D : ℝ, C ≤ D ∧
    ∀ (P : Operator n) (lam : ℝ) (f u : Scalar n) (g : Fin n → Scalar n) (N : ℝ),
    Parabolic Q P lam → CoeffBound Q K (2*d+k) P R → JetBound Q K (2*d+k) f N →
    Balance K (heatLaw P f u g) → (∀ i, HasPartial K (axis i) u (g i)) →
    Spatial K C N (2*d+k) u → (∀ i, Spatial K C N (2*d+k) (g i)) →
    Layers K D N d k u ∧ ∀ i, Layers K D N d k (g i) := by
  induction d generalizing k with
  | zero =>
    simp only [Nat.mul_zero,Nat.zero_add]
    exact ⟨C,le_rfl,fun _ _ _ _ _ _ _ _ _ _ _ hu hg =>
      ⟨Layers.init hu,fun i => Layers.init (hg i)⟩⟩
  | succ d ih =>
    obtain ⟨A,hA,hprev⟩ := ih (k+2)
    obtain ⟨D,hD,hstep⟩ := step hk hs d k A R
    refine ⟨D,hA.trans hD,?_⟩
    rw [show 2*(d+1)+k = 2*d+(k+2) by omega]
    intro P lam f u g N hp hb hf he hd hu hg
    obtain ⟨h1,h2⟩ := hprev P lam f u g N hp hb hf he hd hu hg
    have le : d+(k+2) ≤ 2*d+(k+2) := by omega
    exact hstep P lam f u g N hp
      ⟨fun i j a ha => hb.1 i j a (ha.trans le),
       fun i a ha => hb.2.1 i a (ha.trans le),fun a ha => hb.2.2 a (ha.trans le)⟩
      ⟨hf.smooth,fun a ha => hf.bound a (ha.trans le)⟩ he hd h1 h2

end Mixed

theorem mixedRegularity : mixedRegularitySpec := by
  intro n Q L hl hs d
  obtain ⟨m,hm,spatial⟩ := spatialRegularity Q L hl hs (2*d+0)
  refine ⟨m,?_⟩
  intro lam R x hx hn
  obtain ⟨r,C,hr,hC,hrl,hsp⟩ := spatial lam R x hx hn
  obtain ⟨D,hD,hboot⟩ := Mixed.bootstrap (compact_patch Q x r) (hrl.trans hs) d 0 C R
  refine ⟨r,D,hr,hC.trans_le hD,hrl,?_⟩
  intro P hp hb f u hw F hF hf S N
  obtain ⟨g,he,hu,hg⟩ := hsp P hp hb f u hw F hF hf
  have hbal : Balance S (heatLaw P f u g) := by
    have eq : evolutionLaw P u g 0 f = heatLaw P f u g := by simp [evolutionLaw,heatLaw]
    rw [← eq]
    exact he.balance
  have hjet : JetBound Q S (2*d+0) f N :=
    ⟨hw.1,fun a ha z hz => (hf a (ha.trans hm) z (hrl hz)).trans
      (le_add_of_nonneg_left ENNReal.toReal_nonneg)⟩
  exact (hboot P lam f u g N hp
    ⟨fun i j a ha z hz => hb.1 i j a (ha.trans hm) z (hrl hz),
     fun i a ha z hz => hb.2.1 i a (ha.trans hm) z (hrl hz),
     fun a ha z hz => hb.2.2 a (ha.trans hm) z (hrl hz)⟩
    hjet hbal he.deriv hu hg).1.root

end IndexGeometry.GEO12.Support.WeakHeat
