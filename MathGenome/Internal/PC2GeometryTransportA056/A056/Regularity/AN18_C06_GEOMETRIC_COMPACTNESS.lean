import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_C06_GEOMETRIC_COMPACTNESS
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_C06_COMPACTNESS
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.FlatPushEvaluation
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C05_CURRENTS

import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_C06_REALIZATION
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.GeometricClosure
open Filter Topology Set
open scoped ENNReal
namespace A056.Flat

variable {N : ℕ} {m : ℤ} {K J : Set (E N)}

private lemma containingBox (hk : IsCompact K) : ∃ J, IsChainBox J ∧ K ⊆ J := by
  obtain ⟨r,hr⟩ := isBounded_iff_forall_norm_le.mp hk.isBounded
  let a : E N := WithLp.toLp 2 (fun _ => -|r|)
  let b : E N := WithLp.toLp 2 (fun _ => |r|)
  refine ⟨{x | ∀ i, x i ∈ Icc (a i) (b i)}, ⟨a,b,fun _ => neg_le_self (abs_nonneg r),rfl⟩,?_⟩
  intro x hx i
  have h := (PiLp.norm_apply_le x i).trans ((hr x hx).trans (le_abs_self r))
  rw [Real.norm_eq_abs,abs_le] at h
  exact h

private lemma supportLimit {S : ℕ → AmbientCurrent N m} {T : AmbientCurrent N m}
    (hk : IsCompact K) (hs : ∀ j, currentSupport (S j) ⊆ K)
    (hi : ∀ j, IsIntegralCurrent (S j)) (hw : currentWeaklyConverges atTop S T) :
    currentSupport T ⊆ K := by
  intro x hx
  by_contra h
  apply hx.2 ⟨Kᶜ,hk.isClosed.isOpen_compl⟩ h
  intro α hα
  refine tendsto_nhds_unique (hw α) (tendsto_const_nhds.congr' (Eventually.of_forall ?_))
  intro j
  symm
  rw [← map_zero (S j)]
  apply SmoothPush.congr_on (hi j).2.1
  intro y hy
  exact image_eq_zero_of_notMem_tsupport (fun he => hα he (hs j hy))

-- Both clamps agree on the support. The clamp of the original box
-- fixes the chain, so the other clamp realizes the same current.
private lemma transferBox (R : Chain N m →+ AmbientCurrent N m)
    (he : ∀ P : PolyhedralChain N m, R (embed P) = P.val)
    (hc : ∀ α : AmbientTest N m, Continuous (fun A => R A α))
    (hinj : ∀ K J, IsChainBox K → IsChainBox J →
      ∀ A ∈ inSet K m, ∀ B ∈ inSet J m, R A = R B → A = B)
    (hk : IsChainBox K) (hj : IsChainBox J) (A : Chain N m) (ha : A ∈ inSet K m)
    (ht : CompactNormal (R A)) (hs : currentSupport (R A) ⊆ K)
    (hs' : currentSupport (R A) ⊆ J) : A ∈ inSet J m := by
  obtain ⟨_,_,hb⟩ := boxes
  obtain ⟨_,_,hp⟩ := pushEvaluation
  obtain ⟨a,b,_,_,hl,haff,_,hf,P,F,hext,hF⟩ := hb hk
  obtain ⟨c,d,_,_,hl',haff',_,hg,Q,G,hext',hG⟩ := hb hj
  have h₁ := (hp hk hl haff hext R he hc A ha).2.1 ht.2
  rw [((hF m).2.2 A ha).1] at h₁
  have h₂ := (hp hk hl' haff' hext' R he hc A ha).2.1 ht.2
  have hu : TendstoUniformlyOn (fun _ : ℕ => boxClamp a b) (boxClamp c d)
      atTop (currentSupport (R A)) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => Eventually.of_forall fun _ x hx => ?_
    rw [hf (hs hx),hg (hs' hx),dist_self]
    exact hε
  have hw := NormalPush.continuity ht isOpen_univ (subset_univ _)
    (fun _ => hl.lipschitzOnWith) hu h₂ (fun _ => h₁)
  have eq : R A = R (G m A) := ContinuousLinearMap.ext fun α =>
    tendsto_nhds_unique tendsto_const_nhds (hw α)
  exact (hinj K J hk hj A ha _ ((hG m).2.1 A) eq).symm ▸ (hG m).2.1 A

theorem geometricCompactness_conditional
    (realize : Spec.rectifiableEmbedding)
    (integral : GeometricClosureSpec.closure) : Spec.geometricCompactness := by
  obtain ⟨_,_,hR⟩ := realize
  refine ⟨metricLaws,boundaryClosed,fun N => ?_⟩
  obtain ⟨R,hR⟩ := hR N
  refine ⟨R,fun m => ?_⟩
  obtain ⟨he,hc,hinj,hem⟩ := hR m
  refine ⟨he,hc,?_⟩
  intro K S C hk hs hi hC hb
  obtain ⟨J,hj,hkj⟩ := containingBox hk
  obtain ⟨_,_,boxes'⟩ := boxes
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hJ⟩ := boxes' hj
  have lift (U : AmbientCurrent N m) (hu : IsIntegralCurrent U) (hsu : currentSupport U ⊆ K) :
      ∃ A ∈ inSet J m, R m A = U ∧ mass A = currentMass U ∧
        boundary A ∈ inSet J (m-1) ∧ R (m-1) (boundary A) = currentBoundary U ∧
        mass (boundary A) = currentMass (currentBoundary U) := by
    have hcomp := hk.of_isClosed_subset (SmoothPush.closedSupport _) hsu
    obtain ⟨L,hl,hsl,A,ha,rfl,hm,hd⟩ := hem U hcomp hu.1.2.1 hu.2.1
    have ha' := transferBox (R m) he hc hinj hl hj A ha ⟨hcomp,hu.2⟩ hsl (hsu.trans hkj)
    exact ⟨A,ha',rfl,hm,((hJ m).2.2 A ha').2.1,(hd hu).2⟩
  choose A hA using fun j => lift (S j) (hi j) (hs j)
  obtain ⟨_,_,hflat⟩ := compactness
  obtain ⟨_,hflat⟩ := hflat N
  have hsub := (hflat m).2.1 J hj (C+C).toReal
  have hmem (j : ℕ) : A j ∈ {D : Chain N m | D ∈ inSet J m ∧
      0 ≤ (C+C).toReal ∧ normalMass D ≤ ENNReal.ofReal (C+C).toReal} := by
    refine ⟨(hA j).1,ENNReal.toReal_nonneg,?_⟩
    rw [normalMass,(hA j).2.2.1,(hA j).2.2.2.2.2,
      ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr ⟨hC.ne,hC.ne⟩)]
    exact add_le_add (hb j).1 (hb j).2
  obtain ⟨B,hB,φ,hφ,hlim⟩ := hsub.isSeqCompact hmem
  have hw : currentWeaklyConverges atTop (S ∘ φ) (R m B) := by
    intro α
    refine ((hc α).tendsto B |>.comp hlim).congr' (Eventually.of_forall fun j => ?_)
    exact congrArg (fun U : AmbientCurrent N m => U α) (hA (φ j)).2.1
  have hw' : currentWeaklyConverges atTop (fun j => currentBoundary (S (φ j)))
      (currentBoundary (R m B)) := fun α => hw (boundaryD ⊤ m α)
  have hmass := Currents.lowerSemicontinuity hw ⊤
  have hbd := Currents.lowerSemicontinuity hw' ⊤
  have hn : IsNormalCurrent (R m B) :=
    ⟨(hmass.trans (liminf_le_of_frequently_le'
        (Eventually.of_forall fun j => (hb (φ j)).1).frequently)).trans_lt hC,
     (hbd.trans (liminf_le_of_frequently_le'
        (Eventually.of_forall fun j => (hb (φ j)).2).frequently)).trans_lt hC⟩
  have hsB := supportLimit hk (fun j => hs (φ j)) (fun j => hi (φ j)) hw
  have hiB := integral N m (S ∘ φ) (R m B)
    ⟨fun j => hi (φ j),⟨K,hk,fun j => hs (φ j)⟩,⟨C,hC,fun j => hb (φ j)⟩,
      hw,hn,hk.of_isClosed_subset (SmoothPush.closedSupport _) hsB⟩
  obtain ⟨D,hD,eq,hm,hd⟩ := lift _ hiB hsB
  have same := hinj J J hj hj D hD B hB.1 eq
  subst D
  exact ⟨φ,R m B,hφ,hiB,hsB,hw,hmass,hbd,J,hj,hkj,A,B,hA,
    ⟨hD,rfl,hm,hd⟩,hlim,((hflat m).2.2 _ _ hlim).1⟩

end A056.Flat

theorem _root_.«A056».«Flat».«geometricCompactness» : _root_.«A056».«Flat».«Spec».«geometricCompactness» :=
  @_root_.«A056».«Flat».«geometricCompactness_conditional» (@_root_.«A056».«Flat».«rectifiableEmbedding») (@_root_.«A056».«GeometricClosure».«closure»)
