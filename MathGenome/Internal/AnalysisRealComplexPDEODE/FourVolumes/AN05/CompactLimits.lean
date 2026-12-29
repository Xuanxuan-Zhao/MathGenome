import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.CompactLimits
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.BlockGenerators
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C06_CLOSED_GERMS
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.HoloLimits

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C06_BLOCK_AB
noncomputable section
open CategoryTheory Opposite TopologicalSpace Set Filter Topology
namespace FourVolumes.AN05.CompactLimits
open Operations BlockGenerators CompactSections TopCat.Presheaf

variable {m p : ℕ} {X : TopCat.{0}} {P : TopCat.LocalPredicate (fun _ : X => ℂ)}
  {O : FunctionRingSheaf P} {F : Modules O.ring} {K L : Set X}
  {U V W : Opens X} {e : X → Cn m}

lemma rows (cartan : BlockAB.statement) (he : IsOpenEmbedding e) (ho : BlockGenerators.AnalyticChart e P)
    (hf : coherent F) {a : Cn m} {r : Polyradius m} (hk : e '' K = closedPolydisc a r) :
    IsCompact K ∧ Nonempty (Row O F K) := by
  obtain ⟨d,hd⟩ := cartan.2 a r
  rw [← hk] at hd
  obtain ⟨U,p,s,g⟩ := (cartan.1 d e he O ho F hf K hd).1
  refine ⟨he.isEmbedding.isCompact_iff.mpr (compactProduct hd),⟨U,p,s,g,?_⟩⟩
  rintro L l ⟨n,f,b,t,he',eq,ho'⟩
  obtain ⟨j,hj⟩ := cartan.2 b t
  rw [← eq] at hj
  exact liftRow (O := O) (cartan.1 j) f he' ho' hf hj
    ⟨l.trans g.1,fun D i u x hx => g.2 D i u x (l hx)⟩

variable {v w : Sec O F K} {s t : Sections F U} {h : K ⊆ U}

lemma Rep.shrink (a : Rep O F K v U h s) (i : V ≤ U) (k : K ⊆ V) :
    Rep O F K v V k (restrict F i s) := by
  intro x
  exact (congrArg _ ((underlying F).presheaf.germ_res_apply (homOfLE i) x.val
    (k x.property) s)).trans (a x)

lemma Rep.add (a : Rep O F K v U h s) (b : Rep O F K w U h t) :
    Rep O F K (v+w) U h (s+t) := by
  intro x
  erw [map_add, map_add, map_add, a x, b x]

lemma rep_zero (F : Modules O.ring) (h : K ⊆ U) : Rep O F K 0 U h 0 := by
  intro x
  erw [map_zero,map_zero,map_zero]

lemma Rep.eq (a : Rep O F K v U h s) (b : Rep O F K w U h s) : v = w :=
  section_ext (inverseImage K (underlying F)) ⊤ v w fun x _ => (a x).symm.trans (b x)

lemma Rep.germ (a : Rep O F K v U h s) {k : K ⊆ V} {u : Sections F V}
    (b : Rep O F K v V k u) (x : X) (hx : x ∈ K) :
    (underlying F).presheaf.germ U x (h hx) s =
      (underlying F).presheaf.germ V x (k hx) u :=
  (ConcreteCategory.bijective_of_isIso (inverseImageStalk K (underlying F) ⟨x,hx⟩).hom).1
    ((a ⟨x,hx⟩).trans (b ⟨x,hx⟩).symm)

section
variable [T2Space X] [LocallyCompactSpace X] (hk : IsCompact K)
include hk

lemma projection (F : Modules O.ring) :
    ∃ f : Sec O F K →+ Sections F (inside K), ∀ v U h s, Rep O F K v U h s →
      f v = restrict F (show inside K ≤ U from interior_subset.trans h) s := by
  choose D d u a using (comparison (underlying F) K hk).1
  let f := fun v : Sec O F K => restrict F
    (show inside K ≤ D v from interior_subset.trans (d v)) (u v)
  have eq (v U h s) (b : Rep O F K v U h s) :
      f v = restrict F (show inside K ≤ U from interior_subset.trans h) s := by
    apply section_ext (underlying F)
    intro x hx
    exact ((underlying F).presheaf.germ_res_apply _ x hx (u v)).trans
      ((Rep.germ (O := O) (F := F) (a v) b x (interior_subset hx)).trans
        ((underlying F).presheaf.germ_res_apply _ x hx s).symm)
  refine ⟨⟨⟨f, (eq 0 ⊤ (subset_univ _) 0 (rep_zero F _)).trans (rz F _)⟩,?_⟩,eq⟩
  intro v w
  let i : D v ⊓ D w ≤ D v := inf_le_left
  let j : D v ⊓ D w ≤ D w := inf_le_right
  have k : K ⊆ (D v ⊓ D w : Opens X) := fun _ hx => ⟨d v hx,d w hx⟩
  have b := Rep.shrink (O := O) (F := F) (a v) i k
  have c := Rep.shrink (O := O) (F := F) (a w) j k
  change f (v+w) = f v + f w
  rw [eq _ _ _ _ (b.add c), eq _ _ _ _ b, eq _ _ _ _ c]
  exact map_add (F.val.restrictₛₗ _) _ _
end


variable {R : Row O F K} {b c : ℝ}

lemma Bound.cut {a : Fin p → Scalars O.ring U} (ha : Bound (O := O) a h b)
    (i : V ≤ U) (k : L ⊆ V) (l : L ⊆ K) :
    Bound (O := O) (restrictTuple O.ring i a) k b := by
  refine ⟨ha.1,fun j x hx => ?_⟩
  unfold restrictTuple
  rw [O.res]
  exact ha.2 j x (l hx)

lemma Bound.plus {a d : Fin p → Scalars O.ring U} (ha : Bound (O := O) a h b)
    (hd : Bound (O := O) d h c) : Bound (O := O) (a+d) h (b+c) := by
  refine ⟨add_nonneg ha.1 hd.1,fun j x hx => ?_⟩
  rw [Pi.add_apply,map_add,Pi.add_apply]
  exact (norm_add_le _ _).trans (add_le_add (ha.2 j x hx) (hd.2 j x hx))

lemma Lift.nonneg (a : Lift R v b) : 0 ≤ b := by
  obtain ⟨_,_,_,_,_,ha⟩ := a
  exact ha.1

lemma Lift.plus (a : Lift R v b) (d : Lift R w c) : Lift R (v+w) (b+c) := by
  obtain ⟨U,i,h,a,ra,ba⟩ := a
  obtain ⟨V,j,k,d,rd,bd⟩ := d
  have l : K ⊆ (U ⊓ V : Opens X) := fun _ hx => ⟨h hx,k hx⟩
  have r := (ra.shrink inf_le_left l).add (rd.shrink inf_le_right l)
  rw [familyMap_restrict,familyMap_restrict,← map_add] at r
  exact ⟨_,_,_,_,r,(ba.cut inf_le_left l (Subset.refl _)).plus
    (bd.cut inf_le_right l (Subset.refl _))⟩

lemma Lift.zero (R : Row O F K) : Lift R 0 0 := by
  refine ⟨R.U,le_rfl,R.gen.1,0,?_,le_rfl,?_⟩
  · rw [map_zero]
    exact rep_zero F _
  · simp

lemma scalarFunction (he : IsOpenEmbedding e) (ho : BlockGenerators.AnalyticChart e P)
    (u : Scalars O.ring U) : ∃ g : Cn m → ℂ, DifferentiableOn ℂ g (e '' (U : Set X)) ∧
      ∀ x : U, g (e x.val) = O.eval U u x := by
  obtain ⟨g,d,hg⟩ := (ho U _).mp ((O.image U _).mp ⟨u,rfl⟩)
  exact ⟨g,(holomorphicIff (he.isOpenMap _ U.isOpen)).mp d,hg⟩

lemma fromFunction (he : IsOpenEmbedding e) (ho : BlockGenerators.AnalyticChart e P)
    {g : Cn m → ℂ} (d : DifferentiableOn ℂ g (e '' (U : Set X))) :
    ∃ u : Scalars O.ring U, ∀ x : U, O.eval U u x = g (e x.val) := by
  obtain ⟨u,hu⟩ := (O.image U (fun x => g (e x.val))).mpr ((ho U _).mpr
    ⟨g,(holomorphicIff (he.isOpenMap _ U.isOpen)).mpr d,fun _ => rfl⟩)
  exact ⟨u,congrFun hu⟩

lemma bounded {ι : Type} [Finite ι] (he : IsOpenEmbedding e) (ho : BlockGenerators.AnalyticChart e P)
    (hk : IsCompact K) (ku : K ⊆ U) (a : ι → Scalars O.ring U) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ i (x : X) (hx : x ∈ K), ‖O.eval U (a i) ⟨x,ku hx⟩‖ ≤ b := by
  choose g d hg using fun i => scalarFunction (O := O) he ho (a i)
  choose b hb using fun i => (hk.image he.continuous).exists_bound_of_continuousOn
    ((d i).continuousOn.mono (image_mono ku))
  obtain ⟨B,hB⟩ := (finite_range b).bddAbove
  refine ⟨max B 0,le_max_right _ _,fun i x hx => ?_⟩
  rw [← hg]
  exact (hb i _ (mem_image_of_mem e hx)).trans
    ((hB (mem_range_self i)).trans (le_max_left _ _))

section
variable [T2Space X] [LocallyCompactSpace X]

lemma Lift.scale (hk : IsCompact K) {z : ℂ} {u : Scalars O.ring U}
    (hu : ∀ x, O.eval U u x = z) (a : Rep O F K v U h s)
    (d : Rep O F K w U h (u • s)) (l : Lift R v b) : Lift R w (‖z‖ * b) := by
  obtain ⟨V,i,k,f,r,bf⟩ := l
  obtain ⟨W,t,j,q,eq⟩ := (comparison (underlying F) K hk).2.2 v U h s V k _ a r
  change restrict F j.le s = restrict F q.le (familyMap F R.s i f) at eq
  have y := d.shrink j.le t
  let u' := O.ring.obj.map j.op u
  have es : restrict F j.le (u • s) = u' • restrict F j.le s :=
    F.val.map_smul j.op u s
  rw [es,eq,familyMap_restrict,← map_smul] at y
  refine ⟨_,_,_,_,y,mul_nonneg (norm_nonneg _) bf.1,fun n x hx => ?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,map_mul,Pi.mul_apply,norm_mul,u',O.res,hu]
  exact mul_le_mul_of_nonneg_left ((bf.cut q.le t (Subset.refl _)).2 n x hx) (norm_nonneg _)

lemma hasLift (he : IsOpenEmbedding e) (ho : BlockGenerators.AnalyticChart e P)
    (hk : IsCompact K) (R : Row O F K) (sur : Attaching.SurjectsOn F R.s K)
    (v : Sec O F K) : ∃ b, Lift R v b := by
  obtain ⟨U,h,s,hs⟩ := (comparison (underlying F) K hk).1 v
  obtain ⟨V,i,j,k,l⟩ := sur U h 1 (fun _ => s)
  obtain ⟨a,ha⟩ := l 0
  obtain ⟨b,hb⟩ := bounded (O := O) he ho hk k a
  exact ⟨b,V,i,k,a,ha.symm ▸ Rep.shrink (O := O) (F := F) hs j k,hb⟩


lemma level (he : IsOpenEmbedding e) (ho : BlockGenerators.AnalyticChart e P)
    (hk : IsCompact K) (R : Row O F K) (sur : Attaching.SurjectsOn F R.s K)
    (hc : 0 < c) : ∃ A : Level O F K, A.row = R ∧ A.c = c := by
  let S (v : Sec O F K) := {b | ∃ t, Lift R v t ∧ b = c * t}
  let p (v : Sec O F K) := sInf (S v)
  have lb (v) : 0 ∈ lowerBounds (S v) := by
    rintro _ ⟨t,l,rfl⟩
    exact mul_nonneg hc.le l.nonneg
  have gl (v) : IsGLB (S v) (p v) := by
    obtain ⟨b,l⟩ := hasLift he ho hk R sur v
    exact isGLB_csInf ⟨c*b,b,l,rfl⟩ ⟨0,lb v⟩
  have pos (v) := (gl v).2 (lb v)
  have upper {v t} (l : Lift R v t) : p v ≤ c*t := (gl v).1 ⟨t,l,rfl⟩
  have zero : p 0 = 0 := le_antisymm (by simpa using upper (Lift.zero R)) (pos _)
  have scale {U : Opens X} {h : K ⊆ U} {s : Sections F U} {v w : Sec O F K}
      {z : ℂ} {u : Scalars O.ring U} (hu : ∀ x, O.eval U u x = z)
      (a : Rep O F K v U h s) (d : Rep O F K w U h (u • s)) :
      p w ≤ ‖z‖ * p v := by
    apply ((gl v).mul_left (norm_nonneg z)).2
    rintro _ ⟨_,⟨t,l,rfl⟩,rfl⟩
    change p w ≤ ‖z‖ * (c*t)
    rw [mul_left_comm]
    exact upper (Lift.scale hk hu a d l)
  obtain ⟨f,hf⟩ := projection hk F
  refine ⟨⟨R,c,hc,p,gl,pos,zero,?_,?_,f,hf⟩,rfl,rfl⟩
  · intro v w
    by_contra! h
    let ε := (p (v+w) - (p v + p w)) / 2
    have he' : 0 < ε := half_pos (sub_pos.mpr h)
    obtain ⟨_,⟨b,u,rfl⟩,_,hb⟩ := (gl v).exists_between (lt_add_of_pos_right _ he')
    obtain ⟨_,⟨d,t,rfl⟩,_,hd⟩ := (gl w).exists_between (lt_add_of_pos_right _ he')
    have k := upper (u.plus t)
    rw [mul_add] at k
    dsimp [ε] at hb hd
    linarith
  · intro z U h u hu s v w a d
    apply le_antisymm (scale hu a d)
    by_cases hz : z = 0
    · simpa [hz] using pos w
    obtain ⟨t,ht⟩ := fromFunction (O := O) (U := U) he ho
      (g := fun _ => z⁻¹) (differentiableOn_const _)
    have tu : t*u = 1 := by
      apply O.inj
      ext x
      simp [ht,hu,hz]
    have a' : Rep O F K v U h (t • (u • s)) := by rwa [← mul_smul,tu,one_smul]
    have k := scale ht d a'
    rw [norm_inv,inv_mul_eq_div,le_div_iff₀ (norm_pos_iff.mpr hz),mul_comm] at k
    exact k
end

open Metric in
lemma approximate {a : Cn m} {r : Polyradius m} {D : Set (Cn m)} {g : Cn m → ℂ}
    (hk : IsCompact (closedPolydisc a r)) (hd : IsOpen D) (l : closedPolydisc a r ⊆ D)
    (hg : DifferentiableOn ℂ g D) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : Cn m → ℂ, Differentiable ℂ f ∧ ∀ x ∈ closedPolydisc a r, ‖g x - f x‖ ≤ ε := by
  obtain ⟨δ,hδ,h⟩ := hk.exists_thickening_subset_open hd l
  let t : Polyradius m := ⟨fun j => δ/2 + r.val j,fun j => add_pos (half_pos hδ) (r.property j)⟩
  have ht : closedPolydisc a t ⊆ D := by
    intro z hz
    have H (i : Fin m) : z i ∈ thickening δ (closedBall (a i) (r.val i)) := by
      rw [thickening_closedBall hδ (r.property i).le,mem_ball,dist_eq_norm]
      exact (hz i).trans_lt (add_lt_add_left (half_lt_self hδ) _)
    choose y hy dy using fun i => mem_thickening_iff.mp (H i)
    exact h (mem_thickening_iff.mpr ⟨y,fun i => by
      simpa [mem_closedBall,dist_eq_norm] using hy i,(dist_pi_lt_iff hδ).mpr dy⟩)
  have sep : SeparatelyHolomorphicOn g D := by
    refine ⟨hd, fun x hx j => ?_⟩
    have h' : Function.update x j (x j) ∈ D := by simpa using hx
    exact (hg.differentiableAt (hd.mem_nhds h')).comp _
      (hasDerivAt_update x j (x j)).differentiableAt
  obtain ⟨_,_,c,_,_,hu⟩ := (productCauchy ht hg.continuousOn sep).2
  obtain ⟨s,hs⟩ := (tendstoUniformlyOn_iff.mp
    (hu r fun j => lt_add_of_pos_left _ (half_pos hδ)) ε hε).exists
  refine ⟨fun z => ∑ α ∈ s, c α * multiPow (z-a) α,?_,fun x hx => ?_⟩
  · simp only [multiPow,Pi.sub_apply]
    fun_prop
  · simpa only [dist_eq_norm] using (hs x hx).le

lemma transition (he : IsOpenEmbedding e) (ho : BlockGenerators.AnalyticChart e P)
    (hk : IsCompact K) (R : Row O F K) (T : Row O F L)
    (kl : K ⊆ L) (sur : Attaching.SurjectsOn F R.s K) :
    ∃ (C : ℝ) (_ : 0 < C) (W : Opens X) (_ : K ⊆ W) (i : W ≤ R.U) (j : W ≤ T.U),
      ∀ (V : Opens X) (k : V ≤ W) (D : Set X) (_d : D ⊆ K) (h : D ⊆ V)
        (a : Fin T.p → Scalars O.ring V) (b : ℝ), Bound (O := O) a h b →
        ∃ f, familyMap F R.s (k.trans i) f = familyMap F T.s (k.trans j) a ∧
          Bound (O := O) f h (C*b) := by
  obtain ⟨W,i,j,t,hg⟩ := sur T.U (kl.trans T.gen.1) T.p T.s
  choose M hm using hg
  obtain ⟨B,hB,mb⟩ := bounded (O := O) he ho hk t
    (fun ij : Fin T.p × Fin R.p => M ij.1 ij.2)
  refine ⟨T.p * B + 1,by positivity,W,t,i,j,?_⟩
  intro V k D d h a b ba
  let N := fun n => restrictTuple O.ring k (M n)
  have eq (n) : familyMap F R.s (k.trans i) (N n) = restrict F (k.trans j) (T.s n) := by
    unfold N
    rw [← familyMap_restrict F R.s i k,hm,rr]
  refine ⟨∑ n, a n • N n,?_,mul_nonneg (by positivity) ba.1,fun l x hx => ?_⟩
  · rw [map_sum]
    exact Finset.sum_congr rfl fun n _ => (map_smul _ _ _).trans (congrArg _ (eq n))
  · simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,map_mul,Pi.mul_apply]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => b * B)
      (fun n _ => ?_)).trans ?_)
    · rw [norm_mul]
      apply mul_le_mul (ba.2 n x hx) _ (norm_nonneg _) ba.1
      unfold N restrictTuple
      rw [O.res]
      exact mb (n,l) x (d hx)
    · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      have := ba.1
      nlinarith [show (T.p : ℝ) * (b*B) = T.p * B * b by ring]

lemma Level.upper (A : Level O F K) {v b} (l : Lift A.row v b) : A.p v ≤ A.c*b :=
  (A.infimum v).1 ⟨b,l,rfl⟩

lemma Level.small (A : Level O F K) {v b} (l : A.p v < A.c*b) :
    ∃ t, Lift A.row v t ∧ t < b := by
  obtain ⟨_,⟨t,h,rfl⟩,_,lt⟩ := (A.infimum v).exists_between l
  exact ⟨t,h,lt_of_mul_lt_mul_left lt A.pos.le⟩

lemma Bound.mono {a : Fin p → Scalars O.ring U} (ha : Bound (O := O) a h b)
    (l : b ≤ c) : Bound (O := O) a h c :=
  ⟨ha.1.trans l,fun j x hx => (ha.2 j x hx).trans l⟩

lemma Rep.sub (a : Rep O F K v U h s) (d : Rep O F K w U h t) :
    Rep O F K (v-w) U h (s-t) := by
  intro x
  erw [map_sub,map_sub,map_sub,a x,d x]

section
variable [T2Space X] [LocallyCompactSpace X]

lemma restriction (hk : IsCompact K) (B : Level O F L) (l : K ⊆ interior L) :
    ∃ r : Sec O F L →+ Sec O F K, ∀ v, Rep O F K (r v) (inside L) l (B.toOpen v) := by
  choose f hf using fun v => ((comparison (underlying F) K hk).2.1
    (inside L) l (B.toOpen v)).exists
  have rep (v) : Rep O F K (f v) (inside L) l (B.toOpen v) := hf v
  refine ⟨⟨⟨f,?_⟩,?_⟩,rep⟩
  · apply (rep 0).eq
    rw [map_zero]
    exact rep_zero F _
  · intro v w
    apply (rep (v+w)).eq
    rw [map_add]
    exact (rep v).add (rep w)

lemma step (he : IsOpenEmbedding e) (ho : BlockGenerators.AnalyticChart e P)
    (hk : IsCompact K) (hl : IsCompact L) (l : K ⊆ interior L)
    {a : Cn m} {ρ : Polyradius m} (disc : e '' K = closedPolydisc a ρ)
    (A : Level O F K) (T : Row O F L) (sl : Attaching.SurjectsOn F T.s L) :
    ∃ B : Level O F L, Nonempty (Step A B l) := by
  have kl : K ⊆ L := l.trans interior_subset
  have sur := A.row.lift K (Subset.refl _) ⟨m,e,a,ρ,he,disc,ho⟩
  obtain ⟨C,hC,W,t,i,j,tr⟩ := transition he ho hk A.row T kl sur
  have pc := A.pos
  have ts := T.lift K kl ⟨m,e,a,ρ,he,disc,ho⟩

  obtain ⟨B,rfl,bc⟩ := level he ho hl T sl (mul_pos pc hC)
  obtain ⟨r,hr⟩ := restriction hk B l
  have res (v : Sec O F L) (U : Opens X) (h : L ⊆ U) (s : Sections F U)
      (hs : Rep O F L v U h s) : Rep O F K (r v) U (kl.trans h) s := by
    have y := hr v
    rw [B.agrees v U h s hs] at y
    intro x
    exact (congrArg _ ((underlying F).presheaf.germ_res_apply
      (homOfLE (show inside L ≤ U from interior_subset.trans h)) x.val
      (l x.property) s).symm).trans (y x)
  have est (v : Sec O F K) (U : Opens X) (h : K ⊆ U) (k : U ≤ B.row.U)
      (u : Fin B.row.p → Scalars O.ring U) (b : ℝ)
      (hs : Rep O F K v U h (familyMap F B.row.s k u)) (hb : Bound (O := O) u h b) :
      A.p v ≤ B.c*b := by
    have z : K ⊆ (U ⊓ W : Opens X) := fun _ hx => ⟨h hx,t hx⟩
    obtain ⟨f,eq,bf⟩ := tr _ inf_le_right K (Subset.refl _) z _ b
      (hb.cut inf_le_left z (Subset.refl _))
    have y := hs.shrink inf_le_left z
    rw [familyMap_restrict,← eq] at y
    rw [bc,mul_assoc]
    exact A.upper ⟨_,_,_,_,y,bf⟩
  refine ⟨B,⟨r,hr,?_,?_,?_⟩⟩
  · intro v
    apply (B.infimum v).2
    rintro _ ⟨b,⟨U,k,h,u,hs,hb⟩,rfl⟩
    exact est _ _ _ k u b (res v U h _ hs) ⟨hb.1,fun n x hx => hb.2 n x (kl hx)⟩
  · intro v ε hε
    obtain ⟨U,h,s,hs⟩ := (comparison (underlying F) K hk).1 v
    obtain ⟨V,k,g,d,hf⟩ := ts U h 1 (fun _ => s)
    obtain ⟨u,hu⟩ := hf 0
    have rep := Rep.shrink (O := O) (F := F) hs g d
    rw [← hu] at rep
    obtain ⟨δ,hδ,hd⟩ := exists_between (div_pos hε B.pos)
    choose G dg eg using fun n => scalarFunction (O := O) he ho (u n)
    have hD : closedPolydisc a ρ ⊆ e '' (V : Set X) := disc ▸ image_mono d
    choose f df ef using fun n => approximate (disc ▸ hk.image he.continuous)
      (he.isOpenMap _ V.isOpen) hD (dg n) hδ
    choose b eb using fun n => fromFunction (O := O) (U := B.row.U) he ho
      (df n).differentiableOn
    obtain ⟨w,hw,_⟩ := (comparison (underlying F) L hl).2.1 B.row.U B.row.gen.1
      (familyMap F B.row.s le_rfl b)
    have y := (res w _ _ _ hw).shrink k d
    rw [familyMap_restrict] at y
    have sub := rep.sub y
    rw [← map_sub] at sub
    refine ⟨w,lt_of_le_of_lt (est _ _ _ k _ δ sub ⟨hδ.le,?_⟩)
      ((lt_div_iff₀' B.pos).mp hd)⟩
    intro n x hx
    rw [Pi.sub_apply,map_sub,Pi.sub_apply]
    unfold restrictTuple
    rw [O.res,eb,← eg]
    exact ef n _ (disc ▸ mem_image_of_mem e hx)
  · intro v s hv ε hε
    let k : inside K ≤ inside L := interior_subset.trans l
    have ar (w) : A.toOpen (r w) = restrict F k (B.toOpen w) := A.agrees _ _ _ _ (hr w)
    filter_upwards [hv (ε/C) (div_pos hε hC)] with n hn
    obtain ⟨u,hu,bu⟩ := hn
    have d : inside K ≤ W := interior_subset.trans t
    obtain ⟨f,eq,bf⟩ := tr _ d (interior K) interior_subset (Subset.refl _)
      _ _ (bu.cut k (Subset.refl _) k)
    refine ⟨f,?_,bf.mono (le_of_eq (mul_div_cancel₀ ε hC.ne'))⟩
    rw [eq,← familyMap_restrict F B.row.s (show inside L ≤ B.row.U from
      interior_subset.trans B.row.gen.1) k,hu,Function.comp_apply,ar]
    exact map_sub (F.val.restrictₛₗ _) _ _
end

lemma sumUniform (he : IsOpenEmbedding e) (ho : BlockGenerators.AnalyticChart e P)
    (u : ℕ → Scalars O.ring U) {b : ℕ → ℝ} (hb : Summable b)
    (hu : ∀ n x, ‖O.eval U (u n) x‖ ≤ b n) :
    ∃ a : Scalars O.ring U, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ x, ‖O.eval U ((∑ i ∈ Finset.range n, u i) - a) x‖ ≤ ε := by
  choose g d hg using fun n => scalarFunction (O := O) he ho (u n)
  let D := e '' (U : Set X)
  have op : IsOpen D := he.isOpenMap _ U.isOpen
  have H := tendstoUniformlyOn_tsum (f := g) (s := D) hb (by
    rintro n _ ⟨x,hx,rfl⟩
    rw [hg n ⟨x,hx⟩]
    exact hu n _)
  have hol : HolomorphicOn (fun x => ∑' n, g n x) D :=
    (holomorphicLimit (F := fun t : Finset ℕ => fun x => ∑ i ∈ t, g i x)
      (p := atTop) op (fun t => (holomorphicIff op).mpr
        (DifferentiableOn.fun_sum fun n _ => d n)) (by
          intro K _ s hs
          filter_upwards [H s hs] with t ht x _
          exact ht x.val x.property)).1
  obtain ⟨a,ha⟩ := fromFunction (O := O) (U := U) he ho ((holomorphicIff op).mp hol)
  refine ⟨a,fun ε hε => ?_⟩
  filter_upwards [tendsto_finset_range.eventually (Metric.tendstoUniformlyOn_iff.mp H ε hε)]
    with n hn x
  rw [map_sub,Pi.sub_apply,ha,map_sum,Finset.sum_apply,norm_sub_rev]
  have k := hn (e x.val) (mem_image_of_mem e x.property)
  simpa only [dist_eq_norm,hg] using k.le

lemma sumTuple (he : IsOpenEmbedding e) (ho : BlockGenerators.AnalyticChart e P)
    (u : ℕ → Fin p → Scalars O.ring U) {b : ℕ → ℝ} (hb : Summable b)
    (hu : ∀ n, Bound (O := O) (u n) (K := (U : Set X)) (Subset.refl _) (b n)) :
    ∃ a : Fin p → Scalars O.ring U, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      Bound (O := O) ((∑ i ∈ Finset.range n, u i) - a) (K := (U : Set X)) (Subset.refl _) ε := by
  choose a ha using fun j => sumUniform (O := O) he ho (fun i => u i j) hb
    (fun n x => (hu n).2 j x.val x.property)
  refine ⟨a,fun ε hε => ?_⟩
  filter_upwards [eventually_all.mpr (fun j => ha j ε hε)] with n hn
  refine ⟨hε.le,fun j x hx => ?_⟩
  rw [Pi.sub_apply,Finset.sum_apply]
  exact hn j _

variable {A : Level O F K}
abbrev Level.map (A : Level O F K) :=
  familyMap F A.row.s (show inside K ≤ A.row.U from interior_subset.trans A.row.gen.1)

lemma openLift (A : Level O F K) (lt : A.p v < A.c*b) :
    ∃ u, A.map u = A.toOpen v ∧
      Bound (O := O) u (K := interior K) (V := inside K) (Subset.refl _) b := by
  obtain ⟨t,⟨U,i,h,a,r,ba⟩,ht⟩ := A.small lt
  have k : inside K ≤ U := interior_subset.trans h
  refine ⟨restrictTuple O.ring k a,?_,(ba.cut k (Subset.refl _) interior_subset).mono ht.le⟩
  rw [A.agrees _ _ _ _ r,familyMap_restrict]

lemma limitExists (he : IsOpenEmbedding e) (ho : BlockGenerators.AnalyticChart e P)
    {v : ℕ → Sec O F K} (hv : Cauchy A v) : ∃ s, Converges A v s := by
  let b := fun n : ℕ => (1/2 : ℝ)^n
  have hb : Summable b := summable_geometric_two
  choose N hN using fun n => hv (A.c * b n) (mul_pos A.pos (by unfold b; positivity))
  let M (n : ℕ) := n + (Finset.range (n+1)).sup N
  have mn (n) : N n ≤ M n := (Finset.le_sup (f := N)
    (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans (Nat.le_add_left _ _)
  have mx (n) : N n ≤ M (n+1) := (Finset.le_sup (f := N)
    (Finset.mem_range.mpr (show n < n+1+1 by omega))).trans (Nat.le_add_left _ _)
  choose u eu bu using fun n => openLift A (hN n _ (mx n) _ (mn n))
  obtain ⟨a,ha⟩ := sumTuple (O := O) (U := inside K) he ho u hb bu
  have tel (n : ℕ) : A.map (∑ i ∈ Finset.range n, u i) =
      A.toOpen (v (M n)) - A.toOpen (v (M 0)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,map_add,ih,eu,map_sub]
      abel
  refine ⟨A.toOpen (v (M 0)) + A.map a,fun ε hε => ?_⟩
  obtain ⟨J,hJ⟩ := hv (A.c * (ε/2)) (mul_pos A.pos (half_pos hε))
  obtain ⟨n,hn,hb'⟩ := ((eventually_ge_atTop J).and (ha _ (half_pos hε))).exists
  filter_upwards [eventually_ge_atTop J] with m hm
  obtain ⟨f,ef,bf⟩ := openLift A (hJ m hm (M n) (hn.trans (Nat.le_add_right _ _)))
  refine ⟨f + ((∑ i ∈ Finset.range n, u i) - a),?_,
    (bf.plus hb').mono (le_of_eq (add_halves ε))⟩
  change A.map _ = _
  rw [map_add,ef,map_sub,map_sub,tel]
  abel

/-- Germ relations described using a common open representative of the tuple. -/
def localRelations (he : IsOpenEmbedding e) (ho : BlockGenerators.AnalyticChart e P)
    (F : Modules O.ring) (s : Fin p → Sections F U) (x : X) (hx : x ∈ U) :
    Submodule (germRing (e x)) (Fin p → germRing (e x)) where
  carrier := {v | ∃ (V : Opens X) (i : V ≤ U) (_ : x ∈ V)
    (a : Fin p → Scalars O.ring V) (g : Fin p → Cn m → ℂ),
      familyMap F s i a = 0 ∧ (∀ j, (g j : Germ (𝓝 (e x)) ℂ) = (v j).val) ∧
      ∀ j (y : V), g j (e y.val) = O.eval V (a j) y}
  zero_mem' := by
    refine ⟨U,le_rfl,hx,0,fun _ _ => 0,map_zero _,fun _ => rfl,?_⟩
    simp
  add_mem' := by
    rintro v w ⟨V,i,hv,a,g,ha,hg,eg⟩ ⟨W,j,hw,b,f,hb,hf,ef⟩
    let l : V ⊓ W ≤ V := inf_le_left
    let k : V ⊓ W ≤ W := inf_le_right
    refine ⟨V ⊓ W,l.trans i,⟨hv,hw⟩,restrictTuple O.ring l a + restrictTuple O.ring k b,
      fun n z => g n z + f n z,?_,?_,?_⟩
    · rw [map_add,← familyMap_restrict F s i l,← familyMap_restrict F s j k,ha,hb,rz,rz,zero_add]
    · intro n
      change (g n : Germ (𝓝 (e x)) ℂ) + (f n : Germ (𝓝 (e x)) ℂ) =
        (v n).val + (w n).val
      rw [hg,hf]
    · intro n y
      rw [Pi.add_apply,map_add,Pi.add_apply]
      unfold restrictTuple
      rw [O.res,O.res,← eg,← ef]
      rfl
  smul_mem' := by
    rintro z v ⟨V,i,hv,a,g,ha,hg,eg⟩
    obtain ⟨f,⟨D,op,hd,hf⟩,ez⟩ := z.property
    let W : Opens X := V ⊓ ⟨e ⁻¹' D,op.preimage he.continuous⟩
    have k : W ≤ V := inf_le_left
    have d : e '' (W : Set X) ⊆ D := by rintro _ ⟨y,hy,rfl⟩; exact hy.2
    obtain ⟨b,eb⟩ := fromFunction (O := O) he ho (((holomorphicIff op).mp hf).mono d)
    refine ⟨W,k.trans i,⟨hv,hd⟩,b • restrictTuple O.ring k a,
      fun n y => f y * g n y,?_,?_,?_⟩
    · rw [map_smul,← familyMap_restrict F s i k,ha,rz,smul_zero]
    · intro n
      change (f : Germ (𝓝 (e x)) ℂ) * (g n : Germ (𝓝 (e x)) ℂ) =
        z.val * (v n).val
      rw [ez,hg]
    · intro n y
      rw [Pi.smul_apply,smul_eq_mul,map_mul,Pi.mul_apply,eb]
      unfold restrictTuple
      rw [O.res,← eg]
      rfl

lemma closedRow (he : IsOpenEmbedding e) (ho : BlockGenerators.AnalyticChart e P)
    (F : Modules O.ring) (s : Fin p → Sections F U) (i : V ≤ U)
    (a : Fin p → Scalars O.ring V) (b : ℕ → Fin p → Scalars O.ring V)
    (hb : ∀ n, familyMap F s i (b n) = 0)
    (conv : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ j x, ‖O.eval V (a j) x - O.eval V (b n j) x‖ ≤ ε) :
    familyMap F s i a = 0 := by
  choose g dg eg using fun j => scalarFunction (O := O) he ho (a j)
  choose f df ef using fun n j => scalarFunction (O := O) he ho (b n j)
  have op := he.isOpenMap _ V.isOpen
  have unif (j) : TendstoUniformlyOn (fun n => f n j) (g j) atTop (e '' (V : Set X)) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [conv _ (half_pos hε)] with n hn y hy
    obtain ⟨z,hz,rfl⟩ := hy
    rw [dist_eq_norm,eg j ⟨z,hz⟩,ef n j ⟨z,hz⟩]
    exact (hn j _).trans_lt (half_lt_self hε)
  apply section_ext (underlying F)
  intro x hx
  have ex := mem_image_of_mem e (show x ∈ (V : Set X) from hx)
  have hol (n j) := (holomorphicIff op).mpr (df n j)
  let M := localRelations he ho F s x (i hx)
  have mem (n) : ∃ u ∈ M, ∀ j, (f n j : Germ (𝓝 (e x)) ℂ) = (u j).val := by
    let u : Fin p → germRing (e x) :=
      fun j => ⟨_,f n j,⟨_,op,ex,hol n j⟩,rfl⟩
    exact ⟨u,⟨V,i,hx,b n,f n,hb n,fun _ => rfl,ef n⟩,fun _ => rfl⟩
  obtain ⟨_,u,⟨W,k,hw,c,t,hc,ht,et⟩,hu⟩ := closedGerms M f g op ex hol mem unif
  have eq (j) : ∀ᶠ y in 𝓝 x, g j (e y) = t j (e y) :=
    (he.continuous.tendsto x).eventually (Germ.coe_eq.mp ((hu j).trans (ht j).symm))
  obtain ⟨D,sub,od,xd⟩ := mem_nhds_iff.mp (eventually_all.mpr eq)
  let Z : Opens X := V ⊓ W ⊓ ⟨D,od⟩
  have xz : x ∈ Z := ⟨⟨hx,hw⟩,xd⟩
  have l : Z ≤ V := inf_le_left.trans inf_le_left
  have r : Z ≤ W := inf_le_left.trans inf_le_right
  have same : restrictTuple O.ring l a = restrictTuple O.ring r c := by
    funext j
    apply O.inj
    funext y
    unfold restrictTuple
    rw [O.res,O.res,← eg,← et]
    exact sub y.property.2 j
  have zero : restrict F l (familyMap F s i a) = restrict F l 0 := by
    rw [familyMap_restrict,same,← familyMap_restrict F s k r,hc,rz,rz]
  exact ((underlying F).presheaf.germ_res_apply (homOfLE l) x xz _).symm.trans
    ((congrArg (fun z : Sections F Z => (underlying F).presheaf.germ Z x xz z) zero).trans
      ((underlying F).presheaf.germ_res_apply (homOfLE l) x xz _))

lemma limitUnique (he : IsOpenEmbedding e) (ho : BlockGenerators.AnalyticChart e P)
    {v : ℕ → Sec O F K} {s t : Sections F (inside K)}
    (hs : Converges A v s) (ht : Converges A v t) : s = t := by
  have small (ε : ℝ) (hε : 0 < ε) :
      ∃ u, A.map u = s - t ∧
        ∀ j x, ‖O.eval (inside K) (u j) x‖ ≤ ε := by
    obtain ⟨n,⟨a,ea,ba⟩,b,eb,bb⟩ := ((hs _ (half_pos hε)).and (ht _ (half_pos hε))).exists
    refine ⟨b-a,?_,fun j x => ?_⟩
    · unfold Level.map
      rw [map_sub,ea,eb]
      abel
    · rw [Pi.sub_apply,map_sub,Pi.sub_apply]
      exact (norm_sub_le _ _).trans ((add_le_add (bb.2 j x.val x.property)
        (ba.2 j x.val x.property)).trans (add_halves ε).le)
  obtain ⟨a,ea,_⟩ := small 1 one_pos
  let b := fun n : ℕ => (1/2 : ℝ)^n
  choose u eu bu using fun n => small (b n) (by unfold b; positivity)
  apply sub_eq_zero.mp
  rw [← ea]
  apply closedRow he ho F A.row.s _ a (fun n => a - u n)
  · intro n
    change A.map (a - u n) = 0
    rw [map_sub,ea,eu,sub_self]
  · intro ε hε
    have tend : Tendsto b atTop (𝓝 0) := summable_geometric_two.tendsto_atTop_zero
    filter_upwards [tend.eventually (gt_mem_nhds hε)] with n hn j x
    rw [Pi.sub_apply,map_sub,Pi.sub_apply,sub_sub_cancel]
    exact (bu n j x).trans hn.le

theorem construct_conditional (cartan : BlockAB.statement) : statement := by
  intro m X e he P O ho F hf a r K disc h _
  let : T2Space X := he.isEmbedding.t2Space
  let : LocallyCompactSpace X := he.locallyCompactSpace
  have data (n : ℕ) := rows (O := O) cartan he ho hf (disc n)
  let R := fun n => Classical.choice (data n).2
  have sur (n) := (R n).lift (K n) (Subset.refl _) ⟨m,e,a,r n,he,disc n,ho⟩
  obtain ⟨A₀,_⟩ := level he ho (data 0).1 (R 0) (sur 0) one_pos
  choose next hn using fun n (A : Level O F (K n)) =>
    step he ho (data n).1 (data (n+1)).1 (h n) (disc n) A (R (n+1)) (sur (n+1))
  let A : ∀ n, Level O F (K n) := Nat.rec (motive := fun n => Level O F (K n)) A₀ next
  refine ⟨A,fun n => hn n (A n),?_⟩
  intro j v hv
  obtain ⟨s,hs⟩ := limitExists he ho hv
  exact ⟨s,hs,fun t ht => limitUnique he ho ht hs⟩

end FourVolumes.AN05.CompactLimits

theorem _root_.«FourVolumes».«AN05».«CompactLimits».«construct» : _root_.«FourVolumes».«AN05».«CompactLimits».«statement» :=
  @_root_.«FourVolumes».«AN05».«CompactLimits».«construct_conditional» (@_root_.«FourVolumes».«AN05».«BlockAB».«cartan»)
