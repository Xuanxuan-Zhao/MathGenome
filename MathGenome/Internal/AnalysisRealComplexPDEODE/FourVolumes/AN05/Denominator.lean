import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.SpecialFibers
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.CoverConnected
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.SpaceCharts
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.PrimeIdeal
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Denominator
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.BranchDenominator

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.BranchDenominator
open CategoryTheory TopologicalSpace TopCat.Presheaf Filter Topology
universe u
namespace FourVolumes.AN05.Denominator
variable {X : TopCat.{u}} (A : ComplexSpace X)
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

/-- The conclusion of the uniform denominator assertion on a specified open. -/
def Clears (U : Opens X) (h : Scalars A.ring U) : Prop :=
  ∀ y : X, ∀ hy : y ∈ U,
    IsRegular (germ A.ring.obj U y hy h : LocalAnalyticRing A y) ∧
    ∀ (V : Opens X), y ∈ V → ∀ f : weakSections A V,
      ∃ (W : Opens X) (_ : y ∈ W) (i : W ≤ U) (j : W ≤ V) (g : Scalars A.ring W),
        A.ring.obj.map (homOfLE (show regPart A W ≤ W from inf_le_left)).op g =
          A.ring.obj.map (homOfLE (show regPart A W ≤ U from inf_le_left.trans i)).op h *
            (weakRestriction A (homOfLE j) f).val

lemma clears_regular : Clears A (regularLocus A) 1 := by
  intro y hy
  constructor
  · exact (show IsUnit ((germ A.ring.obj _ y hy).hom 1) by rw [map_one]; exact isUnit_one).isRegular
  intro V hv f
  let W := regPart A V
  let i : W ≤ regularLocus A := inf_le_right
  let j : W ≤ V := inf_le_left
  refine ⟨W,⟨hv,hy⟩,i,j,f.val,?_⟩
  have e : A.ring.obj.map (homOfLE (show regPart A W ≤ regularLocus A from
      inf_le_left.trans i)).op 1 = 1 := map_one (A.ring.obj.map _).hom
  rw [e,one_mul]
  rfl

/-- A set of points which tests equality of sections on every smaller open. -/
def Tests (U : Opens X) (D : Set X) : Prop :=
  ∀ W : Opens X, W ≤ U → ∀ s t : Scalars A.ring W,
    (∀ z : X, ∀ hz : z ∈ W, z ∈ D →
      sectionResidue A W z hz s = sectionResidue A W z hz t) → s = t

lemma regular_of_tests {U : Opens X} {D : Set X} (h : Scalars A.ring U)
    (test : Tests A U D)
    (hn : ∀ z : X, ∀ hz : z ∈ U, z ∈ D → sectionResidue A U z hz h ≠ 0)
    (y : X) (hy : y ∈ U) :
    IsRegular (germ A.ring.obj U y hy h : LocalAnalyticRing A y) := by
  refine (Commute.isRegular_iff (a := (germ A.ring.obj U y hy h : LocalAnalyticRing A y)) (fun b : LocalAnalyticRing A y => mul_comm _ b)).mpr ?_
  intro a b hab
  obtain ⟨V,i,hv,s,hs⟩ := exists_le_germ_eq A.ring.obj (x := y) a hy
  obtain ⟨W,j,hw,t,ht⟩ := exists_le_germ_eq A.ring.obj (x := y) b hv
  let k := homOfLE (j.trans i)
  let p := homOfLE j
  let H := A.ring.obj.map k.op h
  let S := A.ring.obj.map p.op s
  have he : germ A.ring.obj W y hw (H * S) = germ A.ring.obj W y hw (H * t) := by
    rw [show germ A.ring.obj W y hw (H * S) = _ from map_mul (germ A.ring.obj W y hw).hom H S,
        show germ A.ring.obj W y hw (H * t) = _ from map_mul (germ A.ring.obj W y hw).hom H t]
    change germ A.ring.obj W y hw H * germ A.ring.obj W y hw S =
      germ A.ring.obj W y hw H * germ A.ring.obj W y hw t
    unfold H S
    rw [germ_res_apply,germ_res_apply,hs,ht]
    exact hab
  obtain ⟨L,hl,q,r,e⟩ := germ_eq A.ring.obj y hw hw _ _ he
  have eq : A.ring.obj.map q.op S = A.ring.obj.map r.op t := by
    apply test L (q.le.trans (j.trans i))
    intro z hz hd
    rw [residue_res,residue_res,residue_res]
    apply mul_left_cancel₀ (hn z (i (j (q.le hz))) hd)
    have ee := congrArg (sectionResidue A L z hz) e
    rw [residue_res,residue_res,map_mul,map_mul] at ee
    unfold H at ee
    rw [residue_res,residue_res] at ee
    exact ee
  have E := germ_ext A.ring.obj (hxU := hw) (hxV := hw) L hl q r eq
  unfold S at E
  rw [germ_res_apply,hs,ht] at E
  exact E


/-- Combine ambient lifts using separators. Only the values on the testing
set matter, so no compatibility is needed on overlaps outside that set. -/
lemma clears_sum {U : Opens X} {D : Set X} (test : Tests A U D)
    {ι : Type} [Fintype ι] (v δ : ι → Scalars A.ring U)
    (sep : ∀ z : X, ∀ hz : z ∈ U, z ∈ D → ∃ i,
      sectionResidue A U z hz (v i) ≠ 0 ∧ sectionResidue A U z hz (δ i) ≠ 0 ∧
      ∀ j, j ≠ i → sectionResidue A U z hz (v j) = 0)
    (lift : ∀ y ∈ U, ∀ V : Opens X, y ∈ V → ∀ f : weakSections A V,
      ∃ (W : Opens X) (_ : y ∈ W) (i : W ≤ U) (j : W ≤ V) (g : ι → Scalars A.ring W),
        ∀ z : X, ∀ hz : z ∈ regPart A W, z ∈ D → ∀ l,
          sectionResidue A U z (i hz.1) (v l) ≠ 0 →
          sectionResidue A W z hz.1 (g l) =
            sectionResidue A U z (i hz.1) (δ l) *
              sectionResidue A (regPart A V) z ⟨j hz.1,hz.2⟩ f.val) :
    Clears A U (∑ i, v i * δ i) := by
  intro y hy
  constructor
  · apply regular_of_tests A _ test _ y hy
    intro z hz hd
    obtain ⟨i,hi,di,other⟩ := sep z hz hd
    rw [map_sum,Finset.sum_eq_single i,map_mul]
    · exact mul_ne_zero hi di
    · intro j _ h
      rw [map_mul,other j h,zero_mul]
    · simp
  intro V hv f
  obtain ⟨W,hw,i,j,g,hg⟩ := lift y hy V hv f
  refine ⟨W,hw,i,j,∑ l, A.ring.obj.map (homOfLE i).op (v l) * g l,?_⟩
  apply test _ (inf_le_left.trans i)
  intro z hz hd
  rw [residue_res,map_mul,residue_res,map_sum,map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  rw [map_mul,residue_res,map_mul,mul_assoc]
  by_cases he : sectionResidue A U z (i hz.1) (v l) = 0
  · rw [he,zero_mul,zero_mul]
  rw [hg z hz hd l he]
  congr 1
  congr 1
  exact (residue_res A (regIncl A (homOfLE j)) z hz f.val).symm

/-- Nonzero residue persists near a point because the inverse germ
has a section representative and its product identity spreads. -/
lemma nonzero_near {W : Opens X} (s : Scalars A.ring W) (x : X) (hx : x ∈ W)
    (hne : sectionResidue A W x hx s ≠ 0) :
    ∃ L : Opens X, x ∈ L ∧ ∃ i : L ≤ W, ∀ z : X, ∀ hz : z ∈ L,
      sectionResidue A W z (i hz) s ≠ 0 := by
  have hu : IsUnit (germ A.ring.obj W x hx s : LocalAnalyticRing A x) :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hne
  obtain ⟨a,ha⟩ := hu.exists_right_inv
  obtain ⟨V,i,hv,t,ht⟩ := exists_le_germ_eq A.ring.obj (x := x) a hx
  let r := homOfLE i
  let S := A.ring.obj.map r.op s
  have e : germ A.ring.obj V x hv (S * t) = germ A.ring.obj V x hv 1 := by
    change (germ A.ring.obj V x hv).hom (S * t) = (germ A.ring.obj V x hv).hom 1
    rw [map_mul,map_one]
    change germ A.ring.obj V x hv S * germ A.ring.obj V x hv t = 1
    unfold S
    rw [germ_res_apply,ht]
    exact ha
  obtain ⟨L,hl,j,k,eq⟩ := germ_eq A.ring.obj x hv hv _ _ e
  refine ⟨L,hl,j.le.trans i,fun z hz h => ?_⟩
  have E := congrArg (sectionResidue A L z hz) eq
  rw [residue_res,residue_res,map_one,map_mul] at E
  unfold S at E
  rw [residue_res,h,zero_mul] at E
  exact zero_ne_one E

lemma tests_dense {U : Opens X} {D : Set X} (all : Tests A U Set.univ)
    (dense : (U : Set X) ⊆ closure D) : Tests A U D := by
  intro W i s t eq
  apply all W i
  intro z hz _
  by_contra h
  obtain ⟨L,hl,j,ne⟩ := nonzero_near A (s - t) z hz (by rw [map_sub]; exact sub_ne_zero.mpr h)
  obtain ⟨w,hw,hd⟩ := mem_closure_iff.mp (dense (i hz)) L L.isOpen hl
  apply ne w hw
  rw [map_sub,eq w (j hw) hd,sub_self]

/-- Choose a separator in the product of the other branch ideals.
The empty product also handles the one-branch case. -/
lemma separator {n : ℕ} {a : Cn n} {S : AnalyticSetGerm a}
    {ι : Type} [Fintype ι] (B : ι → AnalyticSetGerm a)
    (inj : Function.Injective B) (branch : ∀ j, GermBranch S (B j))
    (zero : ∀ j, IsZeroGermOf (germVanishingIdeal (B j)) (B j))
    (prime : ∀ j, (germVanishingIdeal (B j)).IsPrime) (i : ι) :
    ∃ v : germRing a, v ∉ germVanishingIdeal (B i) ∧
      ∀ j, j ≠ i → v ∈ germVanishingIdeal (B j) := by
  classical
  let P := fun j => germVanishingIdeal (B j)
  let T := Finset.univ.erase i
  have h : ¬ (∏ j ∈ T, P j) ≤ P i := by
    intro le
    obtain ⟨j,hj,hji⟩ := (prime i).prod_le.mp le
    have e : B i ≤ B j := (zero j).2 hji
    exact (Finset.mem_erase.mp hj).1 (inj ((branch i).2.2 _ (branch j).1 e (branch j).2.1))
  obtain ⟨v,hv,hn⟩ := Set.not_subset.mp h
  refine ⟨v,hn,fun j hj => ?_⟩
  have hjT : j ∈ T := Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩
  have le : (∏ k ∈ T, P k) ≤ P j := by
    rw [← Finset.mul_prod_erase T P hjT]
    exact Ideal.mul_le_left
  exact le hv


variable {n : ℕ}

/-- Pointwise vanishing on a finite zero locus kills the image of a
holomorphic germ in any reduced quotient by the equations. -/
lemma kill_of_vanish {R : Type u} [CommRing R] [IsReduced R] {a : Cn n}
    (p : germRing a →+* R) {k : ℕ} (g : Fin k → Cn n → ℂ)
    (G : Fin k → germRing a)
    (repG : ∀ j, (G j).val = (g j : Germ (𝓝 a) ℂ))
    (kill : ∀ j, p (G j) = 0)
    (f : Cn n → ℂ) (F : germRing a) (repF : F.val = (f : Germ (𝓝 a) ℂ))
    (van : ∀ᶠ z in 𝓝 a, (∀ j, g j z = 0) → f z = 0) : p F = 0 := by
  apply IsNilpotent.eq_zero
  apply nilpotent_iff_mem_prime.mpr
  intro J hJ
  let P := Ideal.comap (p.comp (translateGerm 0 a)) J
  have : P.IsPrime := hJ.comap _
  obtain ⟨S,_,e⟩ := Sheets.primeIdeal P
  obtain ⟨_,Z,_,_,hZ⟩ := S.property
  have translated (u : germRing a) (w : Cn n → ℂ)
      (hu : u.val = (w : Germ (𝓝 a) ℂ)) :
      p u ∈ J ↔ ∀ᶠ z in 𝓝 (0 : Cn n), z ∈ Z → w (z + a) = 0 := by
    have hm : p u ∈ J ↔ translateGerm a 0 u ∈ P := by
      change _ ↔ p (translateGerm 0 a (translateGerm a 0 u)) ∈ J
      rw [SpaceCharts.translate_cancel]
    rw [hm,← e]
    change Germ.LiftRel (fun b c => b → c = 0) S.val (translateGerm a 0 u).val ↔ _
    have et : (translateGerm a 0 u).val =
        ((fun z => w (z + a)) : Germ (𝓝 (0 : Cn n)) ℂ) := by
      rcases u with ⟨_,v,_,rfl⟩
      have h := Germ.coe_eq.mp hu
      have ht : Tendsto (fun z : Cn n => z + a) (𝓝 0) (𝓝 a) := by
        simpa using (show Continuous (fun z : Cn n => z + a) by fun_prop).tendsto (0 : Cn n)
      apply Germ.coe_eq.mpr
      filter_upwards [ht.eventually h] with z hz
      change v (z - 0 + a) = w (z + a)
      rwa [sub_zero]
    rw [← hZ, et]
    rfl
  have H (j) := (translated (G j) (g j) (repG j)).mp (by rw [kill]; exact J.zero_mem)
  have ht : Tendsto (fun z : Cn n => z + a) (𝓝 0) (𝓝 a) := by
    simpa using (show Continuous (fun z : Cn n => z + a) by fun_prop).tendsto (0 : Cn n)
  apply (translated F f repF).mpr
  filter_upwards [eventually_all.mpr H,ht.eventually van] with z hz he
  exact fun h => he (fun j => hz j h)

/-- The residue of a projected germ is its complex value in the
canonical copy of the constants. -/
lemma proj_residue (e : AnalyticChart A.toLocalComplexSheaf n) (x : e.domain)
    (g : germRing (e.coord x)) :
    IsLocalRing.residue (LocalAnalyticRing A x.val) (e.proj x g) =
      constantResidue A x.val (germValue _ g) := by
  obtain ⟨v,_,eval,constants,units,_⟩ := (SpaceCharts.chartAlgebra e x).2
  let c := germValue _ g
  let i : e.domain ⟶ (⊤ : Opens X) := homOfLE le_top
  have ec : constantResidue A x.val c =
      sectionResidue A e.domain x.val x.property (A.scalar e.domain c) := by
    rw [← A.natural i c,residue_res]
    rfl
  rw [ec]
  change IsLocalRing.residue (LocalAnalyticRing A x.val) (e.proj x g) =
    IsLocalRing.residue (LocalAnalyticRing A x.val)
      (germ A.ring.obj e.domain x.val x.property (A.scalar e.domain c))
  rw [← sub_eq_zero,← map_sub,IsLocalRing.residue_eq_zero_iff,
    IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
  apply (units _).mp
  exact (map_sub v (e.proj x g) (germ A.ring.obj e.domain x.val x.property (A.scalar e.domain c))).trans (sub_eq_zero.mpr ((eval g).trans (constants c).symm))

lemma tests_reduced (red : SpaceReduced A) (U : Opens X) : Tests A U Set.univ := by
  intro W _ s t eq
  apply TopCat.Presheaf.section_ext A.ring
  intro z hz
  apply sub_eq_zero.mp
  change (germ A.ring.obj W z hz).hom s - (germ A.ring.obj W z hz).hom t = 0
  rw [← map_sub]
  obtain ⟨n,e,ze⟩ := A.cover z
  let x : e.domain := ⟨z,ze⟩
  obtain ⟨V,f,hf,L,i,j,hl,hs⟩ := SpaceCharts.sectionExtension e x W hz (s-t)
  obtain ⟨hv,he⟩ := hs ⟨z,hl⟩
  change germ A.ring.obj W z hz (s-t) = 0
  rw [he]
  let p : germRing (e.coord x) →+* LocalAnalyticRing A z := e.proj x
  have : IsReduced (LocalAnalyticRing A z) := red z
  let G := fun l => ambientGerm (e.eqn l) e.ambient.isOpen (e.holo l) (e.coord x) (e.inside x)
  refine kill_of_vanish p e.eqn G (fun _ => rfl) (fun l =>
    (e.kernel x _).mpr (Ideal.subset_span (Set.mem_range_self l))) f
    (ambientGerm f V.isOpen hf (e.coord x) hv) rfl ?_
  have hl' : {y : e.domain | y.val ∈ L} ∈ 𝓝 x :=
    (L.isOpen.preimage continuous_subtype_val).mem_nhds hl
  rw [e.embedding.isInducing.nhds_eq_comap x] at hl'
  obtain ⟨B,hB,hsub⟩ := mem_comap.mp hl'
  filter_upwards [hB,e.ambient.isOpen.mem_nhds (e.inside x)] with w hw ha
  intro h
  obtain ⟨y,rfl⟩ : w ∈ Set.range e.coord := by rw [e.image]; exact ⟨ha,h⟩
  have yl : y.val ∈ L := hsub (a := y) hw
  obtain ⟨vy,ey⟩ := hs ⟨y.val,yl⟩
  have zero : sectionResidue A W y.val (j yl) (s-t) = 0 := by
    rw [map_sub,eq _ _ trivial,sub_self]
  change IsLocalRing.residue (LocalAnalyticRing A y.val)
    (germ A.ring.obj W y.val (j yl) (s-t)) = 0 at zero
  rw [ey,proj_residue] at zero
  exact (constantResidue A y.val).injective (zero.trans (map_zero _).symm)

open Asymptotics Set

/-- A squared separator gives a removable product even without specifying
any values of the bounded factor on the zero set. -/
lemma square_zero {v f : Cn n → ℂ} {x : Cn n} {M : ℝ}
    (hv : DifferentiableAt ℂ v x) (h : v x = 0)
    (hf : ∀ᶠ z in 𝓝 x, ‖f z‖ ≤ M) :
    DifferentiableAt ℂ (fun z => v z ^ 2 * f z) x := by
  have h1 : v =o[𝓝 x] (fun _ => (1 : ℝ)) :=
    (isLittleO_one_iff _).mpr (h ▸ hv.continuousAt.tendsto)
  have h2 : v =O[𝓝 x] (fun z => ‖z - x‖) := by
    simpa only [h,sub_zero] using hv.isBigO_sub.norm_right
  have h3 : f =O[𝓝 x] (fun _ => (1 : ℝ)) :=
    isBigO_iff.mpr ⟨M,by simpa using hf⟩
  refine (show HasFDerivAt _ (0 : Cn n →L[ℂ] ℂ) x from ?_).differentiableAt
  rw [hasFDerivAt_iff_isLittleO]
  apply isLittleO_norm_right.mp
  simpa only [h,zero_pow (by decide : 2 ≠ 0),zero_mul,sub_zero,zero_apply,
    sq,one_mul,mul_one] using (h1.mul_isBigO h2).mul_isBigO h3

def AmbientAt (Z : Set (Cn n)) (f : Cn n → ℂ) (x : Cn n) : Prop :=
  ∃ (U : Set (Cn n)) (F : Cn n → ℂ),
    IsOpen U ∧ x ∈ U ∧ HolomorphicOn F U ∧ EqOn F f (U ∩ Z)

def reg (Z : Set (Cn n)) := {x | ∃ m, ReducedRegularAt Z x m}

lemma reg_mem {Z : Set (Cn n)} {x : Cn n} (hx : x ∈ reg Z) : x ∈ Z := by
  obtain ⟨_,h⟩ := hx
  exact h.1

/-- Transfer the squared product to a regular chart, prove holomorphy
there (including at intersections), then lift along the ambient coordinates. -/
lemma weighted_extension {Z V : Set (Cn n)} {v f : Cn n → ℂ} {M : ℝ}
    (o : IsOpen V) (hv : HolomorphicOn v V)
    (bound : ∀ z ∈ V ∩ reg Z, ‖f z‖ ≤ M)
    (loc : ∀ z ∈ V ∩ reg Z, v z ≠ 0 → AmbientAt (V ∩ reg Z) f z)
    (x : Cn n) (hx : x ∈ V ∩ reg Z) :
    AmbientAt (V ∩ reg Z) (fun z => v z ^ 2 * f z) x := by
  obtain ⟨d,hxZ,U,B,p,q,xu,hp,hq,mp,mq,left,right⟩ := hx.2
  have dp := (holomorphicMapIff hp.1).mp hp
  have dq := (holomorphicMapIff hq.1).mp hq
  have qr (w) (hw : w ∈ B) : q w ∈ reg Z :=
    ⟨d,(mq hw).2,U,B,p,q,(mq hw).1,hp,hq,mp,mq,left,right⟩
  let D := B ∩ q ⁻¹' V
  have od : IsOpen D := dq.continuousOn.isOpen_inter_preimage hq.1 o
  let F := fun w => v (q w) ^ 2 * f (q w)
  have df : DifferentiableOn ℂ F D := by
    intro w hw
    have qw := dq.differentiableAt (hq.1.mem_nhds hw.1)
    have vw := ((powerDifferentiable hv).differentiableAt (o.mem_nhds hw.2)).comp w qw
    apply DifferentiableAt.differentiableWithinAt
    by_cases e : v (q w) = 0
    · apply square_zero (f := f ∘ q) (M := M) vw e
      filter_upwards [od.mem_nhds hw] with t ht
      exact bound _ ⟨ht.2,qr _ ht.1⟩
    obtain ⟨L,g,ol,wl,hg,eg⟩ := loc _ ⟨hw.2,qr _ hw.1⟩ e
    have gw := ((powerDifferentiable hg).differentiableAt (ol.mem_nhds wl)).comp w qw
    apply ((vw.pow 2).mul gw).congr_of_eventuallyEq
    filter_upwards [od.mem_nhds hw,qw.continuousAt (ol.mem_nhds wl)] with t ht tl
    exact congrArg (fun a => v (q t) ^ 2 * a) (eg ⟨tl,ht.2,qr t ht.1⟩).symm
  let L := U ∩ p ⁻¹' D
  have ol : IsOpen L := dp.continuousOn.isOpen_inter_preimage hp.1 od
  have xuZ := show x ∈ U ∩ Z from ⟨xu,hxZ⟩
  refine ⟨L,F ∘ p,ol,⟨xu,mp xuZ,show q (p x) ∈ V by rw [left xuZ]; exact hx.1⟩,
    (holomorphicIff ol).mpr (df.comp (dp.mono inter_subset_left) (fun _ h => h.2)),?_⟩
  intro z hz
  change v (q (p z)) ^ 2 * f (q (p z)) = _
  rw [left ⟨hz.1.1,reg_mem hz.2.2⟩]


variable {d : ℕ} {U : Set (Cn n)} {B : Set (Cn d)}
  {p : Cn n → Cn d} {q : Cn d → Cn n}

/-- Pull back germs by a local holomorphic map. -/
noncomputable def precomp (hp : HolomorphicMapOn p U) {x : Cn n} (hx : x ∈ U)
    {y : Cn d} (e : p x = y) : germRing y →+* germRing x :=
  let dp := (holomorphicMapIff hp.1).mp hp
  let t : Tendsto p (𝓝 x) (𝓝 y) := e ▸ (dp.continuousOn.continuousAt (hp.1.mem_nhds hx)).tendsto
  { toFun := fun u => ⟨u.val.compTendsto p t, by
      obtain ⟨f,⟨V,o,k,F⟩,hu⟩ := u.property
      rw [← hu]
      have oo := dp.continuousOn.isOpen_inter_preimage hp.1 o
      exact ⟨f ∘ p,⟨_,oo,⟨hx,show p x ∈ V from e.symm ▸ k⟩,(holomorphicIff oo).mpr
        ((powerDifferentiable F).comp (dp.mono inter_subset_left) (fun _ hz => hz.2))⟩,rfl⟩⟩
    map_zero' := Subtype.ext rfl
    map_one' := Subtype.ext rfl
    map_add' := by
      rintro ⟨_,f,_,rfl⟩ ⟨_,g,_,rfl⟩
      exact Subtype.ext rfl
    map_mul' := by
      rintro ⟨_,f,_,rfl⟩ ⟨_,g,_,rfl⟩
      exact Subtype.ext rfl }

lemma coord_bijective (red : SpaceReduced A)
    (e : AnalyticChart A.toLocalComplexSheaf n) (x : e.domain)
    (hx : e.coord x ∈ U) (hp : HolomorphicMapOn p U) (hq : HolomorphicMapOn q B)
    (mp : MapsTo p (U ∩ range e.coord) B) (mq : MapsTo q B (U ∩ range e.coord))
    (left : LeftInvOn q p (U ∩ range e.coord)) (right : LeftInvOn p q B) :
    Function.Bijective ((e.proj x).comp (precomp hp hx rfl)) := by
  have atx : e.coord x ∈ U ∩ range e.coord := ⟨hx,mem_range_self x⟩
  let P := precomp hp hx rfl
  let Q := precomp hq (mp atx) (left atx)
  let G := fun i => ambientGerm (e.eqn i) e.ambient.isOpen (e.holo i) (e.coord x) (e.inside x)
  have kill : ∀ i, e.proj x (G i) = 0 :=
    fun i => (e.kernel x _).mpr (Ideal.subset_span (mem_range_self i))
  have ker : RingHom.ker (e.proj x) ≤ RingHom.ker Q := by
    rw [show RingHom.ker (e.proj x) = Ideal.span (range G) from Ideal.ext (e.kernel x),
      Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    change Q (G i) = 0
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [hq.1.mem_nhds (mp atx)] with w hw
    have m := (mq hw).2
    rw [e.image] at m
    exact m.2 i
  have qp (u : germRing (p (e.coord x))) : Q (P u) = u := by
    rcases u with ⟨_,f,_,rfl⟩
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [hq.1.mem_nhds (mp atx)] with w hw
    exact congrArg f (right hw)
  constructor
  · intro a b h
    have hh : P a - P b ∈ RingHom.ker (e.proj x) := by
      rw [RingHom.mem_ker,map_sub,sub_eq_zero]
      exact h
    have eq := RingHom.mem_ker.mp (ker hh)
    rwa [map_sub,qp,qp,sub_eq_zero] at eq
  intro t
  obtain ⟨u,rfl⟩ := e.onto x t
  refine ⟨Q u,?_⟩
  change e.proj x (P (Q u)) = e.proj x u
  rw [← sub_eq_zero,← map_sub]
  rcases u with ⟨_,f,hf,rfl⟩
  have : IsReduced (LocalAnalyticRing A x.val) := red _
  let π : germRing (e.coord x) →+* LocalAnalyticRing A x.val := e.proj x
  refine kill_of_vanish π e.eqn G (fun _ => rfl) kill
    (fun z => f (q (p z)) - f z) _ rfl ?_
  filter_upwards [hp.1.mem_nhds hx,e.ambient.isOpen.mem_nhds (e.inside x)] with w hw ha
  intro h
  have m : w ∈ range e.coord := by rw [e.image]; exact ⟨ha,h⟩
  rw [left ⟨hw,m⟩,sub_self]


lemma chart_open (e : AnalyticChart A.toLocalComplexSheaf n)
    (o : IsOpen U) : ∃ W : Opens X, ∃ _i : W ≤ e.domain,
      ∀ y : e.domain, y.val ∈ W ↔ e.coord y ∈ U := by
  let W : Opens X := ⟨Subtype.val '' (e.coord ⁻¹' U),
    e.domain.isOpen.isOpenMap_subtype_val _ (o.preimage e.embedding.continuous)⟩
  refine ⟨W,?_,fun y => ⟨?_,fun h => ⟨y,h,rfl⟩⟩⟩
  · rintro _ ⟨y,_,rfl⟩
    exact y.property
  · rintro ⟨z,hz,eq⟩
    exact (show z = y from Subtype.ext eq) ▸ (show e.coord z ∈ U from hz)

/-- A regular parametrization of the reduced chart image gives a chart
with no equations for the original structure sheaf. -/
lemma regular_of_coord (red : SpaceReduced A)
    (e : AnalyticChart A.toLocalComplexSheaf n) (x : e.domain)
    (regx : ReducedRegularAt (range e.coord) (e.coord x) d) :
    RegularPoint A x.val := by
  obtain ⟨_,U,B,p,q,hx,hp,hq,mp,mq,left,right⟩ := regx
  obtain ⟨W,i,mem⟩ := chart_open A e hp.1
  let j : W → e.domain := fun w => ⟨w.val,i w.property⟩
  let c := e.coord ∘ j
  have hc : IsEmbedding c := e.embedding.comp
    (IsEmbedding.of_comp (f := j) (g := Subtype.val)
      (continuous_subtype_val.subtype_mk _) continuous_subtype_val IsEmbedding.subtypeVal)
  have inside (w : W) : c w ∈ U ∩ range e.coord :=
    ⟨(mem (j w)).mp w.property,mem_range_self (j w)⟩
  have dp := (holomorphicMapIff hp.1).mp hp
  have dq := (holomorphicMapIff hq.1).mp hq
  let t : W → B := fun w => ⟨p (c w),mp (inside w)⟩
  have ht : Continuous t := (dp.continuousOn.comp_continuous hc.continuous
    (fun w => (inside w).1)).subtype_mk _
  have emb : IsEmbedding (p ∘ c) := by
    have u : B.domRestrict q ∘ t = c := funext fun w => left (inside w)
    exact IsEmbedding.subtypeVal.comp (IsEmbedding.of_comp ht dq.continuousOn.domRestrict
      (by rw [u]; exact hc))
  have im : range (p ∘ c) = B := by
    ext z
    constructor
    · rintro ⟨w,rfl⟩
      exact mp (inside w)
    intro hz
    obtain ⟨y,hy⟩ := (mq hz).2
    have yw : y.val ∈ W := (mem y).mpr (hy.symm ▸ (mq hz).1)
    exact ⟨⟨y.val,yw⟩,(congrArg p hy).trans (right hz)⟩
  let π := fun w : W => (e.proj (j w)).comp (precomp hp (inside w).1 rfl)
  have bij (w : W) : Function.Bijective (π w) :=
    coord_bijective A red e (j w) (inside w).1 hp hq mp mq left right
  refine ⟨d,{
    domain := W
    coord := p ∘ c
    embedding := emb
    ambient := ⟨B,hq.1⟩
    count := 0
    eqn := Fin.elim0
    holo := fun l => Fin.elim0 l
    image := by rw [im]; ext; simp
    inside := fun w => mp (inside w)
    proj := π
    onto := fun w => (bij w).2
    kernel := ?_
    constants := ?_
    sections := ?_ },(mem x).mpr hx,rfl⟩
  · intro w g
    simp only [Set.range_eq_empty,Ideal.span_empty,Submodule.mem_bot]
    exact (bij w).1.eq_iff' (map_zero (π w))
  · intro w a g hg
    let r := homOfLE i
    have h := e.constants (j w) a (precomp hp (inside w).1 rfl g) (by
      change g.val.compTendsto p (dp.continuousOn.continuousAt (hp.1.mem_nhds (inside w).1)).tendsto = _
      rw [hg]; rfl)
    refine h.trans ?_
    rw [← A.natural r a,germ_res_apply]
  intro V f hf w hw
  let L : Opens (Cn n) := ⟨U ∩ p ⁻¹' V,
    dp.continuousOn.isOpen_inter_preimage hp.1 V.isOpen⟩
  have H : HolomorphicOn (f ∘ p) L := (holomorphicIff L.isOpen).mpr
    ((powerDifferentiable hf).comp (dp.mono inter_subset_left) (fun _ h => h.2))
  obtain ⟨T,k,s,htw,hs⟩ := e.sections L _ H (j w) ⟨(inside w).1,hw⟩
  let r : T ⊓ W ⟶ T := homOfLE inf_le_left
  refine ⟨T ⊓ W,inf_le_right,A.ring.obj.map r.op s,⟨htw,w.property⟩,fun y => ?_⟩
  obtain ⟨hy,ey⟩ := hs ⟨y.val,y.property.1⟩
  exact ⟨hy.2,(germ_res_apply A.ring.obj r y.val y.property s).trans ey⟩


open Sheets
open private Sheets.zeroLocus from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.PrimeIdeal
open private Sheets.openProduct Sheets.shrink from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.SpecialFibers

lemma graph_chart {Z : Set (Cn n)} (dp : Differentiable ℂ p)
    {x : Cn n} (hx : x ∈ Z) {k : ℕ} (f : Fin k → Cn d → Cn n)
    (h : p x ∈ B) (hf : ∀ j, HolomorphicMapOn (f j) B)
    (he : ∀ z ∈ B, Function.Injective (fun j => f j z) ∧
      range (fun j => f j z) = Z ∩ p ⁻¹' {z}) :
    x ∈ reg Z := by
  obtain ⟨i,hi⟩ : x ∈ range (fun j => f j (p x)) := by rw [(he _ h).2]; exact ⟨hx,rfl⟩
  have o := (hf i).1
  have df (j) := (holomorphicMapIff o).mp (hf j)
  have near : ∀ᶠ y in 𝓝 x, ∀ j, f j (p y) = y → j = i := by
    apply eventually_all.mpr
    intro j
    by_cases e : j = i
    · exact Eventually.of_forall fun _ _ => e
    have ne : f j (p x) ≠ x := fun eq => e ((he _ h).1 (eq.trans hi.symm))
    have ct := ((df j).continuousOn.continuousAt (o.mem_nhds h)).comp (dp x).continuousAt
    filter_upwards [(ct.sub continuousAt_id).eventually_ne (sub_ne_zero.mpr ne)] with y hy
    exact fun eq => (hy (sub_eq_zero.mpr eq)).elim
  obtain ⟨L,sub,ol,xl⟩ := _root_.mem_nhds_iff.mp near
  let V := B ∩ f i ⁻¹' L
  have ov : IsOpen V := (df i).continuousOn.isOpen_inter_preimage o ol
  let T := L ∩ p ⁻¹' V
  have ot : IsOpen T := ol.inter (ov.preimage dp.continuous)
  have mem (w) (hw : w ∈ V) : f i w ∈ Z ∩ p ⁻¹' {w} := by
    rw [← (he _ hw.1).2]
    exact mem_range_self (f := fun j => f j w) i
  refine ⟨d,hx,T,V,p,f i,⟨xl,h,show f i (p x) ∈ L by change f i (p x) = x at hi; rw [hi]; exact xl⟩,
    (holomorphicMapIff ot).mpr dp.differentiableOn,
    (holomorphicMapIff ov).mpr ((df i).mono inter_subset_left),fun _ hy => hy.1.2,
    ?_,?_,fun w hw => (mem w hw).2⟩
  · intro w hw
    have eq : p (f i w) = w := (mem w hw).2
    exact ⟨⟨hw.2,show p (f i w) ∈ V from eq.symm ▸ hw⟩,(mem w hw).1⟩
  intro y hy
  obtain ⟨j,hj⟩ : y ∈ range (fun l => f l (p y)) := by
    rw [(he _ (show p y ∈ V from hy.1.2).1).2]
    exact ⟨hy.2,rfl⟩
  have ji : j = i := sub hy.1.1 j hj
  subst j
  exact hj


open Metric

/-- Analytic continuation along a connected regular set. -/
lemma dense_nonzero {Y L : Set (Cn n)} {f : Cn n → ℂ}
    (conn : IsConnected Y) (regular : Y ⊆ reg Y)
    (_o : IsOpen L) (sub : Y ⊆ L) (hf : HolomorphicOn f L)
    (nonzero : ∃ x ∈ Y, f x ≠ 0) : Y ⊆ closure {x ∈ Y | f x ≠ 0} := by
  let E := {x ∈ Y | f x ≠ 0}
  let T := (closure E)ᶜ
  have closed : closure (Y ∩ T) ∩ Y ⊆ T := by
    rintro x ⟨hx,xy⟩
    obtain ⟨m,_,V,D,a,b,xv,ha,hb,ma,mb,la,lb⟩ := regular xy
    have da := (holomorphicMapIff ha.1).mp ha
    have db := (holomorphicMapIff hb.1).mp hb
    have ax := ma (show x ∈ V ∩ Y from ⟨xv,xy⟩)
    obtain ⟨r,hr,rs⟩ := Metric.isOpen_iff.mp hb.1 (a x) ax
    have ao : IsOpen (V ∩ a ⁻¹' ball (a x) r) :=
      da.continuousOn.isOpen_inter_preimage ha.1 isOpen_ball
    have am : x ∈ V ∩ a ⁻¹' ball (a x) r := ⟨xv,mem_ball_self hr⟩
    obtain ⟨y,⟨yv,ya⟩,yy,yt⟩ := mem_closure_iff.mp hx _ ao am
    let H := ball (a x) r
    have bo : IsOpen (H ∩ b ⁻¹' T) :=
      (db.mono rs).continuousOn.isOpen_inter_preimage isOpen_ball isClosed_closure.isOpen_compl
    have eq : EqOn (f ∘ b) (fun _ => 0) H := by
      refine identityOnDomain isOpen_ball ((convex_ball _ _).isConnected ⟨_,mem_ball_self hr⟩)
        ((holomorphicIff isOpen_ball).mpr ((powerDifferentiable hf).comp (db.mono rs)
          (fun _ h => sub (mb (rs h)).2)))
        ((holomorphicIff isOpen_ball).mpr (differentiableOn_const _)) bo
        ⟨a y,ya,show b (a y) ∈ T by rw [la ⟨yv,yy⟩]; exact yt⟩ inter_subset_left ?_
      intro w hw
      by_contra h
      exact hw.2 (subset_closure (show b w ∈ E from ⟨(mb (rs hw.1)).2,h⟩))
    intro h
    obtain ⟨z,⟨zv,za⟩,zy,zn⟩ := mem_closure_iff.mp h _ ao am
    have hz : f (b (a z)) = 0 := eq za
    rw [la ⟨zv,zy⟩] at hz
    exact zn hz
  intro x hx
  by_contra hn
  obtain ⟨y,hy,ne⟩ := nonzero
  have yt : y ∉ T := fun h => h (subset_closure ⟨hy,ne⟩)
  obtain ⟨z,hz,zt,zc⟩ := conn.isPreconnected T (closure (Y ∩ T))ᶜ
    isClosed_closure.isOpen_compl isClosed_closure.isOpen_compl
    (fun w hw => or_iff_not_imp_left.mpr fun nt hc => nt (closed ⟨hc,hw⟩))
    ⟨x,hx,hn⟩ ⟨y,hy,fun hc => yt (closed ⟨hc,hy⟩)⟩
  exact zc (subset_closure ⟨hz,zt⟩)


/-- Local data on one representative, before returning to the abstract space. -/
structure Piece (n : ℕ) where
  U : Set (Cn n)
  Z : Set (Cn n)
  v : Cn n → ℂ
  δ : Cn n → ℂ
  op : IsOpen U
  origin : 0 ∈ U
  sub : Z ⊆ U
  away : IsOpen (U \ Z)
  hv : HolomorphicOn v U
  hd : HolomorphicOn δ U
  dense : Z ⊆ closure {z ∈ reg Z | v z ≠ 0 ∧ δ z ≠ 0}
  clear : ∀ y ∈ Z, ∀ (f : Cn n → ℂ) (V : Set (Cn n)), IsOpen V → y ∈ V →
    (∃ M : ℝ, ∀ z ∈ V ∩ reg Z, ‖f z‖ ≤ M) →
    (∀ z ∈ V ∩ reg Z, AmbientAt (V ∩ reg Z) f z) →
    AmbientAt (reg Z) (δ * f) y

lemma choose_box {P : Ideal (Rn n)} {b : ProjectionBase P d} (a : ProjectionData b)
    (c : Fin n → ℂ) (t : Rn n) (ht : Ideal.Quotient.mk P t = a.theta)
    (et : t.val = (form b c : Germ (𝓝 (0 : Cn n)) ℂ))
    {k : ℕ} (G : Fin k → Rn n) (hG : Ideal.span (range G) = P)
    {N : Set (Cn n)} (hn : N ∈ 𝓝 (0 : Cn n)) :
    ∃ (r : Trans n d → ℝ) (s : Polyradius d),
      let U := base b ⁻¹' polydisc 0 s ∩ tube b r
      let Z := U ∩ locus (rep ∘ G)
      0 ∈ U ∧ U ⊆ N ∧ Adapted a c (rep ∘ G) r s ∧
        Z ⊆ closure {x ∈ Z | rep (projectionDelta a.Q) (base b x) ≠ 0} := by
  have H := (ordinarySheets a c t ht et G (rep ∘ G) hG (fun i => (rep_eq (G i)).symm)).2
  obtain ⟨ε,he,step⟩ := H
  let r₀ : Trans n d → ℝ := fun _ => ε/2
  obtain ⟨η,hη,K⟩ := step r₀ (fun _ => ⟨half_pos he,half_lt_self he⟩)
  let s₀ : Polyradius d := ⟨fun _ => η/2,fun _ => half_pos hη⟩
  obtain ⟨μ,hμ,small⟩ := specialFibers a c G (rep ∘ G) hG (fun i => (rep_eq (G i)).symm)
    r₀ s₀ (fun _ => half_pos he) (K s₀ (fun _ => half_lt_self hη))
  obtain ⟨ρ,hρ,inside⟩ := Sheets.shrink b hn
  obtain ⟨u,hu,hue⟩ := exists_between (lt_min he (lt_min hμ hρ))
  simp only [lt_min_iff] at hue
  let r : Trans n d → ℝ := fun _ => u
  obtain ⟨τ,hτ,T⟩ := step r (fun _ => ⟨hu,hue.1⟩)
  obtain ⟨w,hw,hwt⟩ := exists_between (lt_min hτ (lt_min hμ hρ))
  simp only [lt_min_iff] at hwt
  let s : Polyradius d := ⟨fun _ => w,fun _ => hw⟩
  refine ⟨r,s,⟨?_,fun i => by simpa [r] using hu⟩,
    inside r s (fun _ => ⟨hu,hue.2.2⟩) (fun _ => hwt.2.2),
    T s (fun _ => hwt.1),(small r s (fun _ => ⟨hu,hue.2.1⟩) (fun _ => hwt.2.1)).1⟩
  exact show base b 0 ∈ polydisc 0 s from fun i => by simpa [base,s] using hw

lemma make_piece (branch : Expected.branchDenominator)
    (P : Ideal (Rn n)) [P.IsPrime] (v : Rn n) (nv : v ∉ P) :
    ∃ D : Piece n, D.v = rep v ∧ ∃ S : AnalyticSetGerm (0 : Cn n),
      RepresentsGerm S D.Z ∧ IsZeroGermOf P S ∧ germVanishingIdeal S = P := by
  obtain ⟨d,b,⟨a⟩⟩ := finiteProjectionAlgebra P
  obtain ⟨c,t,ht,et⟩ := a.linearForm
  obtain ⟨k,G,hG⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (germNoetherian n P)
  obtain ⟨N,o,h0,hv⟩ := v.property.choose_spec.1
  obtain ⟨r,s,hu,us,ha,hd⟩ := choose_box a c t ht et G hG (o.mem_nhds h0)
  let U := base b ⁻¹' polydisc 0 s ∩ tube b r
  let Z := U ∩ locus (rep ∘ G)
  let δ := rep (projectionDelta a.Q) ∘ base b
  let Y := {z ∈ Z | δ z ≠ 0}
  have ou : IsOpen U := Sheets.openProduct b r s
  have H : HolomorphicOn (rep v) U :=
    (holomorphicIff ou).mpr ((powerDifferentiable hv).mono us)
  obtain ⟨S,hs,eq⟩ := Sheets.zeroLocus G hG
  obtain ⟨T,hT,hP⟩ := primeIdeal P
  have st : S = T := hs.unique hT
  have es : germVanishingIdeal S = P := st.symm ▸ hP
  have zs : RepresentsGerm S Z := by
    unfold RepresentsGerm
    rw [eq]
    exact Germ.coe_eq.mpr ((ou.eventually_mem hu).mono fun x hx =>
      propext ⟨fun h => h.2,fun h => ⟨hx,h⟩⟩)
  have nz : ∃ x ∈ Y, rep v x ≠ 0 := by
    by_contra! h
    have z0 : EqOn (rep v) (fun _ => 0) Z :=
      EqOn.of_subset_closure (s := Y) (fun x hx => h x hx)
        ((powerDifferentiable H).continuousOn.mono inter_subset_left)
        continuousOn_const (fun _ h => h.1) hd
    apply nv
    rw [← es]
    change Germ.LiftRel (fun b c => b → c = 0) S.val v.val
    rw [← zs,← rep_eq v]
    exact Eventually.of_forall fun x hx => z0 hx
  have conn : IsConnected Y := by
    convert (coverConnected a c (rep ∘ G) r s ha).2 using 1
    ext x
    simp only [Y,Z,U,δ,mem_ofPred_eq,mem_inter_iff,mem_preimage,Function.comp_apply]
    tauto
  have regs (x) (hx : x ∈ Y) : x ∈ reg Y ∧ x ∈ reg Z := by
    obtain ⟨V,hV,sub,f,hf,e⟩ := (ha.2.2.2.2.2.2.2.2 (base b x) hx.1.1.1 hx.2).2
    refine ⟨graph_chart (base_diff b) hx f hV hf ?_,graph_chart (base_diff b) hx.1 f hV hf e⟩
    intro z hz
    refine ⟨(e z hz).1,(e z hz).2.trans ?_⟩
    exact Set.ext fun w => ⟨fun h => ⟨⟨h.1,show δ w ≠ 0 by
      unfold δ; rw [Function.comp_apply,show base b w = z from h.2]; exact (sub hz).2⟩,h.2⟩,
      fun h => ⟨h.1.1,h.2⟩⟩
  have dense : Z ⊆ closure {z ∈ reg Z | rep v z ≠ 0 ∧ δ z ≠ 0} := by
    apply Subset.trans hd
    apply closure_minimal _ isClosed_closure
    apply (dense_nonzero conn (fun x h => (regs x h).1) ou (fun _ h => h.1.1) H nz).trans
    exact closure_mono (fun x h => ⟨(regs x h.1).2,h.2,h.1.2⟩)
  obtain ⟨hδ,hclear⟩ := branch a c (rep ∘ G) r s ha hd
  have away : IsOpen (U \ Z) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨xu,hx⟩
    have ng : ¬ ∀ i, rep (G i) x = 0 := fun h => hx ⟨xu,h⟩
    obtain ⟨i,hi⟩ := not_forall.mp ng
    have ct := (powerDifferentiable (ha.1 i)).continuousOn.continuousAt (ou.mem_nhds xu)
    filter_upwards [ou.mem_nhds xu,ct.eventually_ne hi] with w hw he
    exact ⟨hw,fun h => he (h.2 i)⟩
  refine ⟨⟨U,Z,rep v,δ,ou,hu,inter_subset_left,away,H,
    (holomorphicIff ou).mpr ((powerDifferentiable hδ).mono inter_subset_left),dense,?_⟩,
    rfl,S,zs,hs,es⟩
  intro y hy f V oV yV bound loc
  obtain ⟨W,F,oW,yW,wv,hF,E⟩ := (hclear y hy).2 f V oV yV bound fun x hx => by
    obtain ⟨L,g,l,xl,hg,e⟩ := loc x hx
    exact ⟨L,g,l,xl,hg,fun z h => e ⟨h.1.1,h.1.2,h.2⟩⟩
  exact ⟨W,F,oW,yW,hF,E⟩


lemma vanish_on {S : AnalyticSetGerm (0 : Cn n)} {Z : Set (Cn n)}
    (hz : RepresentsGerm S Z) {u : Rn n} (hu : u ∈ germVanishingIdeal S) :
    ∀ᶠ z in 𝓝 (0 : Cn n), z ∈ Z → rep u z = 0 := by
  change Germ.LiftRel (fun b c => b → c = 0) S.val u.val at hu
  rw [← hz,← rep_eq u] at hu
  exact hu

lemma rep_prod {ι : Type} (s : Finset ι) (u : ι → Rn n) :
    ∀ᶠ z in 𝓝 (0 : Cn n), rep (∏ i ∈ s, u i) z = ∏ i ∈ s, rep (u i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact Germ.coe_eq.mp (rep_eq (1 : Rn n))
  | @insert i s h ih =>
    rw [Finset.prod_insert h]
    have e : ∀ᶠ z in 𝓝 (0 : Cn n), rep (u i * ∏ j ∈ s, u j) z =
        rep (u i) z * rep (∏ j ∈ s, u j) z := by
      apply Germ.coe_eq.mp
      change _ = (rep (u i) : Germ (𝓝 (0 : Cn n)) ℂ) *
        (rep (∏ j ∈ s, u j) : Germ (𝓝 (0 : Cn n)) ℂ)
      rw [rep_eq,rep_eq,rep_eq]
      rfl
    filter_upwards [e,ih] with z he hz
    rw [Finset.prod_insert h,he,hz]

lemma minimal_separator (I : Ideal (Rn n)) [Fintype I.minimalPrimes]
    (i : I.minimalPrimes) :
    ∃ v : Rn n, v ∉ i.val ∧ ∀ j : I.minimalPrimes, j ≠ i → v ∈ j.val := by
  classical
  let P : I.minimalPrimes → Ideal (Rn n) := Subtype.val
  let T := Finset.univ.erase i
  have h : ¬ (∏ j ∈ T, P j) ≤ i.val := by
    intro le
    obtain ⟨j,hj,hji⟩ := i.property.1.1.prod_le.mp le
    exact (Finset.mem_erase.mp hj).1
      (Subtype.ext (le_antisymm hji (i.property.2 j.property.1 hji)))
  obtain ⟨v,hv,hn⟩ := Set.not_subset.mp h
  refine ⟨v,hn,fun j hj => ?_⟩
  have hjT : j ∈ T := Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩
  have le : (∏ k ∈ T, P k) ≤ P j := by
    rw [← Finset.mul_prod_erase T P hjT]
    exact Ideal.mul_le_left
  exact le hv

lemma cover_minimal {I : Ideal (Rn n)} [Fintype I.minimalPrimes]
    {S : AnalyticSetGerm (0 : Cn n)} {Z : Set (Cn n)}
    (hz : RepresentsGerm S Z) (hi : I ≤ germVanishingIdeal S)
    (B : I.minimalPrimes → AnalyticSetGerm (0 : Cn n))
    (hB : ∀ i, IsZeroGermOf i.val (B i))
    (D : I.minimalPrimes → Set (Cn n)) (hd : ∀ i, RepresentsGerm (B i) (D i)) :
    ∀ᶠ z in 𝓝 (0 : Cn n), z ∈ Z → ∃ i, z ∈ D i := by
  classical
  choose k G hG using fun i : I.minimalPrimes =>
    Submodule.fg_iff_exists_fin_generating_family.mp (germNoetherian n i.val)
  have same (i : I.minimalPrimes) :
      ∀ᶠ z in 𝓝 (0 : Cn n), z ∈ locus (rep ∘ G i) → z ∈ D i := by
    obtain ⟨T,hT,e⟩ := Sheets.zeroLocus (G i) (hG i)
    have eq := (hd i).trans (congrArg Subtype.val ((hB i).unique hT) |>.trans e)
    exact (Germ.coe_eq.mp eq).mono fun _ h => Eq.mpr h
  have van (l : ∀ i, Fin (k i)) :
      ∀ᶠ z in 𝓝 (0 : Cn n), z ∈ Z → ∃ i, rep (G i (l i)) z = 0 := by
    let u := fun i => G i (l i)
    have hu : (∏ i, u i) ∈ I.radical := by
      rw [← I.sInf_minimalPrimes,Submodule.mem_sInf]
      intro J hj
      let j : I.minimalPrimes := ⟨J,hj⟩
      have mem : u j ∈ J := by
        change G j (l j) ∈ j.val
        rw [← hG j]
        exact Ideal.subset_span (mem_range_self _)
      obtain ⟨b,hb⟩ := Finset.dvd_prod_of_mem u (Finset.mem_univ j)
      rw [hb,mul_comm]
      exact J.smul_mem b mem
    obtain ⟨m,hm⟩ := hu
    have eq : ∀ᶠ z in 𝓝 (0 : Cn n),
        rep ((∏ i, u i) ^ m) z = rep (∏ i, u i) z ^ m := by
      apply Germ.coe_eq.mp
      change _ = (rep (∏ i, u i) : Germ (𝓝 (0 : Cn n)) ℂ) ^ m
      rw [rep_eq,rep_eq]
      rfl
    filter_upwards [vanish_on hz (hi hm),eq,rep_prod Finset.univ u] with z he hp hprod
    intro hx
    have H := he hx
    rw [hp,hprod] at H
    obtain ⟨i,_,heq⟩ := Finset.prod_eq_zero_iff.mp (eq_zero_of_pow_eq_zero H)
    exact ⟨i,heq⟩
  filter_upwards [eventually_all.mpr same,eventually_all.mpr van] with z ez vz
  intro zx
  by_contra! no
  have misses (i) : ∃ j, rep (G i j) z ≠ 0 :=
    not_forall.mp (fun h => no i (ez i h))
  choose l hl using misses
  obtain ⟨i,h⟩ := vz l zx
  exact hl i h


structure Family (Z : Set (Cn n)) (ι : Type) where
  D : ι → Piece n
  L : Set (Cn n)
  op : IsOpen L
  origin : 0 ∈ L
  sub : ∀ i, L ⊆ (D i).U
  cover : ∀ z ∈ L, z ∈ Z ↔ ∃ i, z ∈ (D i).Z
  sep : ∀ i j, i ≠ j → ∀ z ∈ L, z ∈ (D j).Z → (D i).v z = 0

lemma family_exists (branch : Expected.branchDenominator) {Z : Set (Cn n)}
    {k : ℕ} (G : Fin k → Rn n) (hz : ∀ᶠ z in 𝓝 (0 : Cn n), z ∈ Z ↔ z ∈ locus (rep ∘ G)) :
    ∃ (ι : Type) (_ : Fintype ι), Nonempty (Family Z ι) := by
  classical
  have : IsNoetherianRing (Rn n) := (isNoetherianRing_iff_ideal_fg _).mpr (germNoetherian n)
  let I := Ideal.span (range G)
  let ι := ↥I.minimalPrimes
  let : Fintype ι := (Ideal.finite_minimalPrimes_of_isNoetherianRing _ I).fintype
  obtain ⟨S,hs,es⟩ := Sheets.zeroLocus (P := I) G rfl
  have zs : RepresentsGerm S Z := (Germ.coe_eq.mpr (hz.mono fun _ h => propext h)).trans es.symm
  choose v nv oth using minimal_separator I
  have ex (i : ι) := @make_piece n branch i.val i.property.1.1 (v i) (nv i)
  choose D hD B hB hi hb using ex
  have cov := cover_minimal zs hs.1 B hi (fun i => (D i).Z) hB
  have rev (i : ι) : ∀ᶠ z in 𝓝 (0 : Cn n), z ∈ (D i).Z → z ∈ Z := by
    have le : B i ≤ S := hs.2 (by
      change I ≤ germVanishingIdeal (B i)
      rw [hb]; exact i.property.1.2)
    change (B i).val ≤ S.val at le
    rw [← hB i,← zs] at le
    exact le
  have sep (i j : ι) : ∀ᶠ z in 𝓝 (0 : Cn n), i ≠ j → z ∈ (D j).Z → (D i).v z = 0 := by
    by_cases h : i = j
    · exact Eventually.of_forall fun _ ne => (ne h).elim
    rw [hD i]
    have m : v i ∈ germVanishingIdeal (B j) := (hb j).symm ▸ oth i j (Ne.symm h)
    exact (vanish_on (hB j) m).mono fun _ he _ => he
  have all := eventually_all.mpr fun i => ((D i).op.eventually_mem (D i).origin).and
    ((rev i).and (eventually_all.mpr (sep i)))
  obtain ⟨L,sub,o,z⟩ := _root_.mem_nhds_iff.mp (cov.and all)
  exact ⟨ι,inferInstance,⟨D,L,o,z,fun i _ h => ((sub h).2 i).1,
    fun _ h => ⟨(sub h).1,fun ⟨i,m⟩ => ((sub h).2 i).2.1 m⟩,
    fun i j ne _ h => ((sub h).2 i).2.2 j ne⟩⟩

lemma centered (z : X) : ∃ n, ∃ e : AnalyticChart A.toLocalComplexSheaf n,
    ∃ hz : z ∈ e.domain, e.coord ⟨z,hz⟩ = 0 := by
  obtain ⟨n,e,hz⟩ := A.cover z
  let a := e.coord ⟨z,hz⟩
  let p := fun w : Cn n => w - a
  let q := fun w : Cn n => w + a
  have dp : Differentiable ℂ p := by unfold p; fun_prop
  have dq : Differentiable ℂ q := by unfold q; fun_prop
  have pq : Function.LeftInverse p q := fun w => add_sub_cancel_right w a
  have qp : Function.LeftInverse q p := fun w => sub_add_cancel w a
  let c := p ∘ e.coord
  let V : Opens (Cn n) := ⟨q ⁻¹' e.ambient,e.ambient.isOpen.preimage dq.continuous⟩
  have hc (x) : c x ∈ V := show q (p (e.coord x)) ∈ e.ambient by rw [qp _]; exact e.inside x
  have hp := (holomorphicMapIff isOpen_univ).mpr dp.differentiableOn
  have hq := (holomorphicMapIff isOpen_univ).mpr dq.differentiableOn
  let P := fun x => precomp hp (mem_univ (e.coord x)) rfl
  let Q := fun x => precomp hq (mem_univ (c x)) (qp (e.coord x))
  have qP (x) (g : germRing (c x)) : Q x (P x g) = g := by
    rcases g with ⟨_,f,_,rfl⟩
    exact Subtype.ext (Germ.coe_eq.mpr (Eventually.of_forall fun w => congrArg f (pq w)))
  have pQ (x) (g : germRing (e.coord x)) : P x (Q x g) = g := by
    rcases g with ⟨_,f,_,rfl⟩
    exact Subtype.ext (Germ.coe_eq.mpr (Eventually.of_forall fun w => congrArg f (qp w)))
  have h (i) : HolomorphicOn (e.eqn i ∘ q) V := (holomorphicIff V.isOpen).mpr
    ((powerDifferentiable (e.holo i)).comp dq.differentiableOn (fun _ m => m))
  refine ⟨n,{
    domain := e.domain
    coord := c
    embedding := (qp.isEmbedding dq.continuous dp.continuous).comp e.embedding
    ambient := V
    count := e.count
    eqn := fun i => e.eqn i ∘ q
    holo := h
    image := ?_
    inside := hc
    proj := fun x => (e.proj x).comp (P x)
    onto := fun x => (e.onto x).comp (fun g => ⟨Q x g,pQ x g⟩)
    kernel := ?_
    constants := ?_
    sections := ?_ },hz,sub_self a⟩
  · ext w
    change w ∈ range c ↔ q w ∈ e.ambient ∧ ∀ i, e.eqn i (q w) = 0
    have im : q w ∈ range e.coord ↔ q w ∈ e.ambient ∧ ∀ i, e.eqn i (q w) = 0 := by rw [e.image]; rfl
    rw [← im]
    exact ⟨by rintro ⟨x,rfl⟩; exact ⟨x,(qp _).symm⟩,
      by rintro ⟨x,hx⟩; exact ⟨x,(congrArg p hx).trans (pq w)⟩⟩
  · intro x g
    let J := Ideal.span (range fun i =>
      ambientGerm (e.eqn i) e.ambient.isOpen (e.holo i) _ (e.inside x))
    have eq : Ideal.comap (P x) J = J.map (Q x) := by
      ext u
      constructor
      · intro m
        exact qP x u ▸ (Ideal.mem_map_of_mem (Q x) (show P x u ∈ J from m))
      intro m
      obtain ⟨v,hv,rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (fun u => ⟨P x u,qP x u⟩)).mp m
      exact show P x (Q x v) ∈ J by rwa [pQ]
    rw [RingHom.comp_apply,e.kernel]
    change g ∈ Ideal.comap (P x) J ↔ _
    rw [eq]
    unfold J
    rw [Ideal.map_span,← Set.range_comp]
    rfl
  · intro x b g hg
    apply e.constants
    change g.val.compTendsto p (dp.continuous.tendsto (e.coord x)) = _
    rw [hg]; rfl
  intro L f hf x hx
  let M : Opens (Cn n) := ⟨p ⁻¹' L,L.isOpen.preimage dp.continuous⟩
  have H : HolomorphicOn (f ∘ p) M := (holomorphicIff M.isOpen).mpr
    ((powerDifferentiable hf).comp dp.differentiableOn (fun _ m => m))
  obtain ⟨W,i,s,m,hW⟩ := e.sections M _ H x hx
  exact ⟨W,i,s,m,fun y => by obtain ⟨hy,ey⟩ := hW y; exact ⟨hy,ey⟩⟩


lemma local_reg {Z Y : Set (Cn n)} {x : Cn n} (h : x ∈ reg Z)
    (eq : ∀ᶠ z in 𝓝 x, z ∈ Z ↔ z ∈ Y) : x ∈ reg Y := by
  obtain ⟨d,xz,U,V,a,b,xu,ha,hb,ma,mb,la,lb⟩ := h
  obtain ⟨W,sub,o,xw⟩ := _root_.mem_nhds_iff.mp eq
  let T := V ∩ b ⁻¹' W
  have da := (holomorphicMapIff ha.1).mp ha
  have db := (holomorphicMapIff hb.1).mp hb
  have ot : IsOpen T := db.continuousOn.isOpen_inter_preimage hb.1 o
  let R := (U ∩ W) ∩ a ⁻¹' T
  have or' : IsOpen R := (da.mono inter_subset_left).continuousOn.isOpen_inter_preimage
    (ha.1.inter o) ot
  have xx : x ∈ U ∩ Z := ⟨xu,xz⟩
  refine ⟨d,(sub xw).mp xz,R,T,a,b,⟨⟨xu,xw⟩,ma xx,show b (a x) ∈ W by rw [la xx]; exact xw⟩,
    (holomorphicMapIff or').mpr (da.mono fun _ h => h.1.1),
    (holomorphicMapIff ot).mpr (db.mono inter_subset_left),fun _ h => h.1.2,?_,
    fun _ h => la ⟨h.1.1.1,(sub h.1.1.2).mpr h.2⟩,fun _ h => lb h.1⟩
  intro y hy
  exact ⟨⟨⟨(mb hy.1).1,hy.2⟩,show a (b y) ∈ T by rw [lb hy.1]; exact hy⟩,
    (sub hy.2).mp (mb hy.1).2⟩

variable {ι : Type} {Z : Set (Cn n)}

def Family.good (F : Family Z ι) : Set (Cn n) :=
  {z ∈ F.L | ∃ i, z ∈ reg (F.D i).Z ∧ (F.D i).v z ≠ 0 ∧ (F.D i).δ z ≠ 0}

lemma Family.inside (F : Family Z ι) {z} (hz : z ∈ F.good) : z ∈ Z := by
  obtain ⟨h,i,r,_⟩ := hz
  exact (F.cover z h).mpr ⟨i,reg_mem r⟩

lemma Family.dense (F : Family Z ι) {z} (h : z ∈ F.L) (hz : z ∈ Z) :
    z ∈ closure F.good := by
  obtain ⟨i,hi⟩ := (F.cover z h).mp hz
  apply _root_.mem_closure_iff.mpr
  intro W o w
  obtain ⟨t,⟨tw,tl⟩,tr⟩ := _root_.mem_closure_iff.mp ((F.D i).dense hi) _ (o.inter F.op) ⟨w,h⟩
  exact ⟨t,tw,tl,i,tr⟩

lemma Family.regular (F : Family Z ι) {z} (h : z ∈ F.L) (i : ι)
    (r : z ∈ reg (F.D i).Z) (ne : (F.D i).v z ≠ 0) : z ∈ reg Z := by
  apply local_reg r
  have ct := (powerDifferentiable (F.D i).hv).continuousOn.continuousAt
    ((F.D i).op.mem_nhds (F.sub i h))
  filter_upwards [F.op.mem_nhds h,ct.eventually_ne ne] with t tl tn
  rw [F.cover t tl]
  refine ⟨fun m => ⟨i,m⟩,?_⟩
  rintro ⟨j,hj⟩
  have e : i = j := by_contra fun n => tn (F.sep i j n t tl hj)
  exact e.symm ▸ hj

def factor (D : Piece n) (z : Cn n) := D.δ z * D.v z ^ 2

lemma factor_holo (D : Piece n) : HolomorphicOn (factor D) D.U :=
  (holomorphicIff D.op).mpr ((powerDifferentiable D.hd).mul
    ((powerDifferentiable D.hv).pow 2))

/-- A branch that misses the germ point contributes the zero lift. On
every incident branch apply the given theorem to the squared product. -/
lemma Family.lift (F : Family Z ι) {y : Cn n} (hy : y ∈ F.L)
    {f : Cn n → ℂ} {V : Set (Cn n)} (o : IsOpen V) (vy : y ∈ V)
    {M : ℝ} (bound : ∀ z ∈ V, ‖f z‖ ≤ M)
    (loc : ∀ z ∈ V ∩ reg Z, AmbientAt (V ∩ reg Z) f z) (i : ι) :
    AmbientAt (reg (F.D i).Z) (factor (F.D i) * f) y := by
  let D := F.D i
  by_cases m : y ∈ D.Z
  · let K := ‖D.v y‖ + 1
    let T := (V ∩ F.L) ∩ {z | ‖D.v z‖ < K}
    have sub : V ∩ F.L ⊆ D.U := fun _ h => F.sub i h.2
    have ot : IsOpen T := ((powerDifferentiable D.hv).continuousOn.mono sub).norm.isOpen_inter_preimage
      (o.inter F.op) (isOpen_Iio (a := K))
    have ty : y ∈ T := ⟨⟨vy,hy⟩,lt_add_one ‖D.v y‖⟩
    have hv : HolomorphicOn D.v T := (holomorphicIff ot).mpr
      ((powerDifferentiable D.hv).mono fun _ h => sub h.1)
    have bnd : ∀ z ∈ T ∩ reg D.Z, ‖f z‖ ≤ M := fun _ h => bound _ h.1.1.1
    have lh : ∀ z ∈ T ∩ reg D.Z, D.v z ≠ 0 → AmbientAt (T ∩ reg D.Z) f z := by
      intro z hz ne
      obtain ⟨W,g,ow,zw,hg,eg⟩ := loc z ⟨hz.1.1.1,F.regular hz.1.1.2 i hz.2 ne⟩
      have hn := ((powerDifferentiable hv).continuousOn.continuousAt (ot.mem_nhds hz.1)).eventually_ne ne
      obtain ⟨L,s,ol,zl⟩ := _root_.mem_nhds_iff.mp hn
      refine ⟨W ∩ L,g,ow.inter ol,⟨zw,zl⟩,(holomorphicIff (ow.inter ol)).mpr
        ((powerDifferentiable hg).mono inter_subset_left),fun t h => ?_⟩
      exact eg ⟨h.1.1,h.2.1.1.1,F.regular h.2.1.1.2 i h.2.2 (s h.1.2)⟩
    obtain ⟨W,g,ow,yw,hg,eg⟩ := D.clear y m (fun z => D.v z ^ 2 * f z) T ot ty
      ⟨K^2*M,fun z hz => by
        rw [norm_mul,norm_pow]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hz.1.2) 2)
          (bnd z hz) (norm_nonneg _) (sq_nonneg _)⟩ (weighted_extension ot hv bnd lh)
    exact ⟨W,g,ow,yw,hg,fun z h => (eg h).trans (mul_assoc _ _ _).symm⟩
  exact ⟨D.U \ D.Z,fun _ => 0,D.away,⟨F.sub i hy,m⟩,(holomorphicIff D.away).mpr
    (differentiableOn_const _),fun _ h => (h.1.2 (reg_mem h.2)).elim⟩


lemma ambient_open (e : AnalyticChart A.toLocalComplexSheaf n) (W : Opens X) :
    ∃ T : Set (Cn n), IsOpen T ∧ ∀ z : e.domain, e.coord z ∈ T ↔ z.val ∈ W := by
  obtain ⟨T,o,h⟩ := e.embedding.isInducing.isOpen_iff.mp
    (W.isOpen.preimage (continuous_subtype_val (p := fun x => x ∈ e.domain)))
  exact ⟨T,o,fun z => Set.ext_iff.mp h z⟩

lemma chart_residue (e : AnalyticChart A.toLocalComplexSheaf n) (z : e.domain)
    {W : Opens X} (m : z.val ∈ W) (s : Scalars A.ring W)
    {L : Opens (Cn n)} {g : Cn n → ℂ} {hg : HolomorphicOn g L} {h : e.coord z ∈ L}
    (eq : germ A.ring.obj W z.val m s =
      e.proj z (ambientGerm g L.isOpen hg (e.coord z) h)) :
    sectionResidue A W z.val m s = constantResidue A z.val (g (e.coord z)) := by
  change IsLocalRing.residue (LocalAnalyticRing A z.val) (germ A.ring.obj W z.val m s) = _
  rw [eq]
  exact proj_residue A e z _

/-- Represent one weak section as a bounded function in the ambient chart.
The arbitrary values off the regular image may be taken to be zero. -/
lemma weak_function (red : SpaceReduced A) (e : AnalyticChart A.toLocalComplexSheaf n)
    (x : e.domain) {V : Opens X} (m : x.val ∈ V) (s : weakSections A V)
    (sing : ¬RegularPoint A x.val) :
    ∃ (T : Set (Cn n)) (f : Cn n → ℂ) (M : ℝ), IsOpen T ∧ e.coord x ∈ T ∧
      (∀ z ∈ T, ‖f z‖ ≤ M) ∧
      (∀ z ∈ T ∩ reg (range e.coord), AmbientAt (T ∩ reg (range e.coord)) f z) ∧
      ∀ y : e.domain, e.coord y ∈ T → ∀ h : y.val ∈ regPart A V,
        sectionResidue A _ y.val h s.val = constantResidue A y.val (f (e.coord y)) := by
  classical
  obtain ⟨W,M,mw,b⟩ := s.property x.val m sing
  obtain ⟨T,o,mem⟩ := ambient_open A e (W ⊓ V)
  let R := {y : e.domain // y.val ∈ W ∧ y.val ∈ regPart A V}
  let c : R → Cn n := fun y => e.coord y.val
  have ci : Function.Injective c := e.embedding.injective.comp Subtype.val_injective
  choose g hg bg using fun y : R => b y.val.val y.property.1 y.property.2
  let f := Function.extend c g (fun _ => (0 : ℂ))
  have val (y : e.domain) (h : e.coord y ∈ T) (r : y.val ∈ regPart A V) :
      sectionResidue A _ y.val r s.val = constantResidue A y.val (f (e.coord y)) := by
    let a : R := ⟨y,((mem y).mp h).1,r⟩
    have eq : f (e.coord y) = g a := ci.extend_apply g _ a
    rw [eq]
    exact hg a
  refine ⟨T,f,max M 0,o,(mem _).mpr ⟨mw,m⟩,?_,?_,val⟩
  · intro z _
    by_cases h : ∃ a, c a = z
    · obtain ⟨a,rfl⟩ := h
      unfold f
      rw [ci.extend_apply]
      exact (bg a).trans (le_max_left _ _)
    unfold f
    rw [Function.extend_apply' _ _ _ h,norm_zero]
    exact le_max_right _ _
  intro z hz
  obtain ⟨y,rfl⟩ := reg_mem hz.2
  have r (w : e.domain) (hw : e.coord w ∈ T ∩ reg (range e.coord)) :
      w.val ∈ regPart A V := by
    obtain ⟨d,hd⟩ := hw.2
    exact ⟨((mem w).mp hw.1).2,regular_of_coord A red e w hd⟩
  obtain ⟨L,F,hF,J,i,j,yj,eq⟩ := SpaceCharts.sectionExtension e y _ (r y hz) s.val
  obtain ⟨O,oo,om⟩ := ambient_open A e J
  have ol := L.isOpen.inter oo
  refine ⟨L ∩ O,F,ol,⟨(eq ⟨y.val,yj⟩).choose,(om y).mpr yj⟩,
    (holomorphicIff ol).mpr ((powerDifferentiable hF).mono inter_subset_left),?_⟩
  intro w hw
  obtain ⟨u,rfl⟩ := reg_mem hw.2.2
  have uj := (om u).mp hw.1.2
  obtain ⟨hL,he⟩ := eq ⟨u.val,uj⟩
  apply (constantResidue A u.val).injective
  exact (chart_residue A e u (j uj) s.val (L := L) (hg := hF) (h := hL) he).symm.trans
    (val u hw.2.1 (r u hw.2))

lemma realize [Fintype ι] (e : AnalyticChart A.toLocalComplexSheaf n)
    (x : e.domain) (V : Opens X) (m : x.val ∈ V)
    (S : ι → Set (Cn n)) (f : ι → Cn n → ℂ)
    (loc : ∀ i, AmbientAt (S i) (f i) (e.coord x)) :
    ∃ (W : Opens X) (_ : x.val ∈ W) (_ : W ≤ V) (i : W ≤ e.domain)
      (s : ι → Scalars A.ring W), ∀ (y : X) (h : y ∈ W) (l : ι),
        e.coord ⟨y,i h⟩ ∈ S l →
        sectionResidue A W y h (s l) = constantResidue A y (f l (e.coord ⟨y,i h⟩)) := by
  choose L g o xl hg eg using loc
  choose U k t xu ht using fun l => e.sections ⟨L l,o l⟩ (g l) (hg l) x (xl l)
  let W := (V ⊓ e.domain) ⊓ ⨅ l, U l
  have j (l) : W ≤ U l := inf_le_right.trans (iInf_le U l)
  have h : x.val ∈ ⨅ l, U l := by
    change x.val ∈ ((⨅ l, U l : Opens X) : Set X)
    rw [Opens.coe_iInf]
    exact mem_iInter.mpr xu
  refine ⟨W,⟨⟨m,x.property⟩,h⟩,inf_le_left.trans inf_le_left,inf_le_left.trans inf_le_right,
    fun l => A.ring.obj.map (homOfLE (j l)).op (t l),?_⟩
  intro y hy l ys
  obtain ⟨yl,eq⟩ := ht l ⟨y,j l hy⟩
  rw [residue_res]
  exact (chart_residue A e ⟨y,k l (j l hy)⟩ (j l hy) (t l) (L := ⟨L l,o l⟩)
    (hg := hg l) (h := yl) eq).trans (congrArg (constantResidue A y) (eg l ⟨yl,ys⟩))


lemma chart_family (branch : Expected.branchDenominator)
    (e : AnalyticChart A.toLocalComplexSheaf n) (x : e.domain) (hx : e.coord x = 0) :
    ∃ (ι : Type) (_ : Fintype ι), Nonempty (Family (range e.coord) ι) := by
  have m : (0 : Cn n) ∈ e.ambient := hx ▸ e.inside x
  let G := fun i => ambientGerm (e.eqn i) e.ambient.isOpen (e.holo i) 0 m
  apply family_exists branch G
  have eq (i) : ∀ᶠ z in 𝓝 (0 : Cn n), rep (G i) z = e.eqn i z :=
    Germ.coe_eq.mp (rep_eq (G i))
  filter_upwards [e.ambient.isOpen.mem_nhds m,eventually_all.mpr eq] with z hz he
  rw [e.image]
  exact ⟨fun h i => (he i).trans (h.2 i),fun h => ⟨hz,fun i => (he i).symm.trans (h i)⟩⟩

def testSet (e : AnalyticChart A.toLocalComplexSheaf n) (F : Family (range e.coord) ι) :
    Set X := {x | ∃ h : x ∈ e.domain, e.coord ⟨x,h⟩ ∈ F.good}

lemma chart_tests (red : SpaceReduced A) (e : AnalyticChart A.toLocalComplexSheaf n)
    (F : Family (range e.coord) ι) (W : Opens X) (i : W ≤ e.domain)
    (sub : ∀ y : X, ∀ h : y ∈ W, e.coord ⟨y,i h⟩ ∈ F.L) :
    Tests A W (testSet A e F) := by
  apply tests_dense A (tests_reduced A red W)
  intro y hy
  apply _root_.mem_closure_iff.mpr
  intro O o yo
  obtain ⟨T,ot,mem⟩ := ambient_open A e ⟨O,o⟩
  let z : e.domain := ⟨y,i hy⟩
  obtain ⟨w,hw,wg⟩ := _root_.mem_closure_iff.mp (F.dense (sub y hy) (mem_range_self z))
    T ot ((mem z).mpr yo)
  obtain ⟨u,rfl⟩ := F.inside wg
  exact ⟨u.val,(mem u).mp hw,u.property,wg⟩

lemma chart_clears [Fintype ι] (red : SpaceReduced A)
    (e : AnalyticChart A.toLocalComplexSheaf n) (x : e.domain) (hx : e.coord x = 0)
    (F : Family (range e.coord) ι) :
    ∃ (U : Opens X) (_ : x.val ∈ U) (h : Scalars A.ring U), Clears A U h := by
  obtain ⟨L,k,mem⟩ := chart_open A e F.op
  have xl : e.coord x ∈ F.L := hx.symm ▸ F.origin
  let g : Bool × ι → Cn n → ℂ := fun l =>
    if l.1 then (F.D l.2).v else factor (F.D l.2)
  have loc (l : Bool × ι) : AmbientAt univ (g l) (e.coord x) := by
    refine ⟨(F.D l.2).U,g l,(F.D l.2).op,F.sub l.2 xl,?_,fun _ _ => rfl⟩
    unfold g
    split
    · exact (F.D l.2).hv
    · exact factor_holo _
  obtain ⟨U,xu,ul,i,s,hs⟩ := realize A e x L ((mem x).mpr xl) (fun _ => univ) g loc
  let v := fun j => s (true,j)
  let δ := fun j => s (false,j)
  have rv (y : X) (h : y ∈ U) (j : ι) :
      sectionResidue A U y h (v j) =
        constantResidue A y ((F.D j).v (e.coord ⟨y,i h⟩)) := hs y h (true,j) trivial
  have rd (y : X) (h : y ∈ U) (j : ι) :
      sectionResidue A U y h (δ j) =
        constantResidue A y (factor (F.D j) (e.coord ⟨y,i h⟩)) := hs y h (false,j) trivial
  have sub (y : X) (h : y ∈ U) : e.coord ⟨y,i h⟩ ∈ F.L :=
    (mem ⟨y,i h⟩).mp (ul h)
  refine ⟨U,xu,_,clears_sum A (chart_tests A red e F U i sub) v δ ?_ ?_⟩
  · rintro y hy ⟨ye,yl,j,r,nv,nd⟩
    refine ⟨j,?_,?_,?_⟩
    · rw [rv]
      exact (map_ne_zero_iff _ (constantResidue A y).injective).mpr nv
    · rw [rd]
      exact (map_ne_zero_iff _ (constantResidue A y).injective).mpr
        (mul_ne_zero nd (pow_ne_zero 2 nv))
    intro l ne
    rw [rv,F.sep l j ne _ yl (reg_mem r),map_zero]
  intro y hy V yv f
  by_cases regy : RegularPoint A y
  · let W := U ⊓ regPart A V
    let j : W ≤ U := inf_le_left
    let t : W ≤ regPart A V := inf_le_right
    refine ⟨W,⟨hy,yv,regy⟩,j,t.trans inf_le_left,fun l =>
      A.ring.obj.map (homOfLE j).op (δ l) * A.ring.obj.map (homOfLE t).op f.val,?_⟩
    intro z hz _ l _
    rw [map_mul,residue_res,residue_res]
  let a : e.domain := ⟨y,i hy⟩
  obtain ⟨T,b,M,o,yt,bound,localb,eq⟩ := weak_function A red e a yv f regy
  obtain ⟨B,_,mb⟩ := chart_open A e o
  obtain ⟨W,yw,j,iw,t,ht⟩ := realize A e a ((U ⊓ V) ⊓ B)
    ⟨⟨hy,yv⟩,(mb a).mpr yt⟩ (fun l => reg (F.D l).Z)
    (fun l => factor (F.D l) * b) (F.lift (sub y hy) o yt bound localb)
  refine ⟨W,yw,j.trans (inf_le_left.trans inf_le_left),
    j.trans (inf_le_left.trans inf_le_right),t,?_⟩
  rintro z hz ⟨ze,zl,l,rz,_,_⟩ m ne
  have em : m = l := by
    by_contra h
    rw [rv,F.sep m l h _ zl (reg_mem rz),map_zero] at ne
    exact ne rfl
  subst m
  have zt := (mb ⟨z,iw hz.1⟩).mp (j hz.1).2
  rw [ht z hz.1 l rz,rd,eq ⟨z,iw hz.1⟩ zt,Pi.mul_apply,map_mul]

end FourVolumes.AN05.Denominator

namespace FourVolumes.AN05
open Denominator

theorem denominator_conditional.{v} (branch : Expected.branchDenominator) :
    Expected.denominator.{v} := by
  intro X A red x
  obtain ⟨n,e,hx,h⟩ := centered A x
  let y : e.domain := ⟨x,hx⟩
  obtain ⟨ι,fin,⟨F⟩⟩ := chart_family A branch e y h
  exact chart_clears A red e y h F

end FourVolumes.AN05

universe v8_closure_04c700926ced7138_u0
theorem _root_.«FourVolumes».«AN05».«denominator» : _root_.«FourVolumes».«AN05».«Expected».«denominator».{v8_closure_04c700926ced7138_u0} :=
  @_root_.«FourVolumes».«AN05».«denominator_conditional».{v8_closure_04c700926ced7138_u0} (@_root_.«FourVolumes».«AN05».«Sheets».«branchDenominator»)
