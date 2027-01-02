import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CutExteriorClass
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CapFrameChange
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CutExteriorCap
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Tubes
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.KernelDuality
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.ConeSwitch
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.PreferredBasis
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.TOP08.ConeSwitch
open SimpleMaps KernelSpec Preferred KernelGeneratorsSpec
open scoped MonoidAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {G : Type} [Group G] {B D E W F : Chains G} {k : ℤ}

theorem exactIff (D : Chains G) (i : ℤ) :
    ExactAt D i ↔ Subsingleton (homology D (i+1)) := by
  rw [homology, Submodule.Quotient.subsingleton_iff, LinearMap.range_eq_top]
  constructor
  · intro h x
    obtain ⟨y,hy⟩ := h x.val ((out_zero D i _).mp x.property)
    exact ⟨y,Subtype.ext hy⟩
  · intro h x hx
    obtain ⟨y,hy⟩ := h (⟨x,(out_zero D i _).mpr hx⟩ : cycles D (i+1))
    exact ⟨y,congrArg Subtype.val hy⟩

def first (s : Seq D W F)
    (flat : ∀ i x y, W.d i (s.e (i+1) (x,y)) = s.e i (D.d i x,0)) : Map W D :=
  ⟨fun i => LinearMap.fst _ _ _ ∘ₗ (s.e i).symm.toLinearMap, by
    intro i z
    obtain ⟨⟨x,y⟩,rfl⟩ := (s.e (i+1)).surjective z
    simp [flat]⟩

def left (s : Seq D W F) : Map D W :=
  ⟨fun i => (s.e i).toLinearMap ∘ₗ LinearMap.inl _ _ _, s.inc⟩

theorem splitD (_hk : 2 ≤ k) (s : Seq D W F)
    (flat : ∀ i x y, W.d i (s.e (i+1) (x,y)) = s.e i (D.d i x,0))
    (p : Dual (2*k+1) B E) (f : Map W E) (hf : Equivalence f)
    (hb : Below B k) (hd : Below D (k+1)) : SplitAway D (k+1) := by
  obtain ⟨g,hg,_⟩ := hf
  intro i hi
  by_cases h : i+1 < k+1
  · exact bottom hd i h
  have a : LocalSplit E i := dualSplit p (i := 2*k-i-1) (by omega) (bottom hb _ (by omega))
  apply transfer (left s) (first s flat) _ (transfer f g hg a)
  exact ⟨fun _ => 0, by intro j x; simp [comp,identity,left,first]⟩

open private stableMiddle from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.PreferredBasis

def middleIso (r : Retraction D k) (i : ℤ) :
    LinearMap.range (r.p (i+1)) ≃ₗ[ℤ[G]] homology D (i+1) := by
  let Z := cycles D (i+1)
  let A := LinearMap.range (r.p (i+1))
  let R := LinearMap.range (intoCycles D (i+1))
  have le : A ≤ Z := by
    rintro _ ⟨x,rfl⟩
    exact (out_zero D i _).mpr (r.cycle i x)
  let f := R.mkQ ∘ₗ Submodule.inclusion le
  apply LinearEquiv.ofBijective f
  constructor
  · apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    obtain ⟨y,hy⟩ := Submodule.Quotient.mk_eq_zero R |>.mp hx
    apply Subtype.ext
    exact (Submodule.disjoint_def.mp (r.split i).2 _ x.property ⟨y,congrArg Subtype.val hy⟩)
  · intro x
    obtain ⟨z,rfl⟩ := R.mkQ_surjective x
    refine ⟨⟨_,z.val,rfl⟩,?_⟩
    apply (Submodule.Quotient.eq R).mpr
    refine ⟨-r.s (i+1) z.val,Subtype.ext ?_⟩
    change D.d (i+1) (-r.s (i+1) z.val) = r.p (i+1) z.val - z.val
    have h := r.hom i z.val
    rw [(out_zero D i _).mp z.property,map_zero,add_zero] at h
    rw [map_neg]
    apply eq_sub_of_add_eq
    conv_lhs => rhs; rw [← h]
    abel

variable {P : Type} [AddCommGroup P] [Module ℤ[G] P] {i j n : ℤ}

structure Model (D : Chains G) (i : ℤ) (P : Type) [AddCommGroup P] [Module ℤ[G] P] where
  inc : P →ₗ[ℤ[G]] D.V (i+1)
  proj : D.V (i+1) →ₗ[ℤ[G]] P
  section_eq : ∀ x, proj (inc x) = x
  cycle : ∀ x, D.d i (inc x) = 0
  kill : ∀ x, proj (D.d (i+1) x) = 0
  low : D.V i →ₗ[ℤ[G]] D.V (i+1)
  high : D.V (i+1) →ₗ[ℤ[G]] D.V (i+1+1)
  hom : ∀ x, inc (proj x) + D.d (i+1) (high x) + low (D.d i x) = x

theorem Model.transport (a : Model W i P) (f : Map W E) (hf : Equivalence f) :
    Nonempty (Model E i P) := by
  obtain ⟨g,⟨u,hu⟩,⟨v,hv⟩⟩ := hf
  refine ⟨⟨f.app _ ∘ₗ a.inc, a.proj ∘ₗ g.app _, ?_, ?_, ?_,
    f.app _ ∘ₗ a.low ∘ₗ g.app _ + v i, f.app _ ∘ₗ a.high ∘ₗ g.app _ + v (i+1), ?_⟩⟩
  · intro x
    have h := congrArg a.proj (hu i (a.inc x))
    simp only [identity,comp,LinearMap.id_apply,LinearMap.comp_apply,a.cycle,map_zero,
      add_zero,map_add,a.kill,a.section_eq] at h
    exact h.symm
  · intro x
    simp [f.comm,a.cycle]
  · intro x
    simp [← g.comm,a.kill]
  · intro x
    have h := hv i x
    change x = f.app _ (g.app _ x) + _ + _ at h
    simp only [LinearMap.add_apply,LinearMap.comp_apply,map_add,f.comm,← g.comm]
    conv_rhs => rw [h,← a.hom (g.app _ x),map_add,map_add]
    abel

open Quadratic
theorem represent {a b : ℕ} (σ : Fin a ≃ Fin b)
    (l : (Fin a → ℤ[G]) →ₗ[ℤ[G]] ℤ[G]) :
    ∃ y : Fin b → ℤ[G], ∀ x, evalAt σ x y = l x := by
  refine ⟨fun j => bar (l (Pi.single (σ.symm j) 1)), fun x => ?_⟩
  have hx : x = ∑ i, x i • (Pi.single i 1 : Fin a → ℤ[G]) := by
    ext1 j
    simp [Pi.single_apply]
  conv_rhs => rw [hx,map_sum]
  simp [evalAt]

theorem dualHomology (p : Dual n E B) (h : i+1+(j+1) = n) (a : Model E i P) :
    ConjugateDual G P (homology B (j+1)) := by
  let σ := p.index (i+1) (j+1) h
  let R := LinearMap.range (intoCycles B (j+1))
  let q := R.mkQ
  choose rep hr using R.mkQ_surjective
  let l (x : homology B (j+1)) : P →ₗ[ℤ[G]] ℤ[G] :=
    { toFun := fun y => evalAt σ (a.inc y) (rep x).val
      map_add' := by intro y z; simp [evalAt,add_mul,Finset.sum_add_distrib]
      map_smul' := by intro r y; simp [evalAt,Finset.mul_sum,mul_assoc] }
  have well (x : cycles B (j+1)) (y : P) :
      l (q x) y = evalAt σ (a.inc y) x.val := by
    obtain ⟨w,hw⟩ := (Submodule.Quotient.eq R).mp (hr (q x))
    have e : B.d (j+1) w = (rep (q x)).val - x.val := congrArg Subtype.val hw
    have t := p.adj i (j+1) (by omega) (a.inc y) w
    rw [a.cycle,e] at t
    apply sub_eq_zero.mp
    simpa [l,σ,evalAt,mul_sub,Finset.sum_sub_distrib] using t.symm
  let L : homology B (j+1) →+ (P →ₗ[ℤ[G]] ℤ[G]) := by
    refine ⟨⟨l,?_⟩,?_⟩
    · ext1 y
      simpa [evalAt,q] using well 0 y
    · intro x z
      ext1 y
      have t := well (rep x + rep z) y
      rw [map_add,show q (rep x) = x from hr x,show q (rep z) = z from hr z] at t
      simpa [l,evalAt,mul_add,Finset.sum_add_distrib] using t
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro x hx
    let y := (rep x).val
    have cy := (out_zero B j y).mp (rep x).property
    let τ := p.index i (j+1+1) (by omega)
    have he : B.d (j+1) (adjoint τ σ a.low y) = y := by
      apply eval_ext σ
      intro z
      rw [← p.adj i (j+1) (by omega),adjoint_eval]
      have e : evalAt σ (a.inc (a.proj z)) y = 0 := DFunLike.congr_fun hx (a.proj z)
      have d : evalAt σ (E.d (i+1) (a.high z)) y = 0 := by
        rw [p.adj (i+1) j (by omega),cy]
        simp [evalAt]
      have plus (u v : E.V (i+1)) :
          evalAt σ (u+v) y = evalAt σ u y + evalAt σ v y := by
        simp [evalAt,add_mul,Finset.sum_add_distrib]
      conv_rhs => rw [← a.hom z,plus,plus,e,d,zero_add,zero_add]
    rw [← hr x]
    exact (Submodule.Quotient.mk_eq_zero R).mpr ⟨_,Subtype.ext he⟩
  have sur : Function.Surjective L := by
    intro φ
    obtain ⟨y,hy⟩ := represent σ (φ.comp a.proj)
    have cy : B.d j y = 0 := by
      apply eval_ext (p.index (i+1+1) j (by omega))
      intro z
      rw [← p.adj (i+1) j (by omega),hy]
      simp [a.kill,evalAt]
    refine ⟨q ⟨y,(out_zero B j _).mpr cy⟩,?_⟩
    apply LinearMap.ext
    intro z
    exact (well _ z).trans ((hy _).trans (by simp [a.section_eq]))
  refine ⟨AddEquiv.ofBijective L ⟨inj,sur⟩,?_⟩
  intro r x y
  have t := well (r • rep x) y
  rw [map_smul,show q (rep x) = x from hr x] at t
  change l (r • x) y = l x y * bar r
  rw [t]
  simp [l,evalAt,bar_mul,Finset.sum_mul,mul_assoc]

section
variable (s : Seq D W F)
    (flat : ∀ i x y, W.d i (s.e (i+1) (x,y)) = s.e i (D.d i x,0))
    (r : Retraction D k)

include flat r in
theorem wHom (i : ℤ) (x : D.V (i+1)) (y : F.V (i+1)) :
    s.e (i+1) (r.p (i+1) x,y) +
      W.d (i+1) (((left s).app _ ∘ₗ r.s (i+1) ∘ₗ (first s flat).app _) (s.e (i+1) (x,y))) +
      ((left s).app _ ∘ₗ r.s i ∘ₗ (first s flat).app _) (W.d i (s.e (i+1) (x,y))) =
    s.e (i+1) (x,y) := by
  simp [left,first,flat,← map_add,Prod.mk_add_mk,r.hom]

include flat r in
theorem midModel (i : ℤ) (hz : ∀ y : F.V (i+1), y = 0) :
    Nonempty (Model W i (homology D (i+1))) := by
  let e := middleIso r i
  refine ⟨⟨(left s).app _ ∘ₗ (LinearMap.range (r.p (i+1))).subtype ∘ₗ e.symm.toLinearMap,
    e.toLinearMap ∘ₗ (r.p (i+1)).rangeRestrict ∘ₗ (first s flat).app _, ?_, ?_, ?_,
    (left s).app _ ∘ₗ r.s i ∘ₗ (first s flat).app _,
    (left s).app _ ∘ₗ r.s (i+1) ∘ₗ (first s flat).app _, ?_⟩⟩
  · intro x
    obtain ⟨⟨_,z,rfl⟩,rfl⟩ := e.surjective x
    simp [left,first,LinearMap.codRestrict_apply,Subtype.ext_iff,r.idem]
  · intro x
    obtain ⟨⟨_,z,rfl⟩,rfl⟩ := e.surjective x
    simp [left,flat,r.cycle]
  · intro x
    obtain ⟨⟨u,v⟩,rfl⟩ := (s.e (i+1+1)).surjective x
    simp only [LinearMap.comp_apply, ← (first s flat).comm]
    have hz (v : D.V (i+1+1)) : (r.p (i+1)).rangeRestrict (D.d (i+1) v) = 0 := Subtype.ext (r.kill _ _)
    rw [hz,map_zero]
  · intro z
    obtain ⟨⟨x,y⟩,rfl⟩ := (s.e (i+1)).surjective z
    rw [hz y]
    simpa [left,first] using wHom s flat r i x 0

include flat r in
theorem topModel (i : ℤ) (hi : i+1 ≠ k) :
    Nonempty (Model W i (F.V (i+1))) := by
  refine ⟨⟨(s.e _).toLinearMap ∘ₗ LinearMap.inr _ _ _, s.quot.app _, ?_, ?_, ?_,
    (left s).app _ ∘ₗ r.s i ∘ₗ (first s flat).app _,
    (left s).app _ ∘ₗ r.s (i+1) ∘ₗ (first s flat).app _, ?_⟩⟩
  · intro x; simp [Seq.quot]
  · intro x; simp [flat]
  · intro x
    obtain ⟨⟨u,v⟩,rfl⟩ := (s.e (i+1+1)).surjective x
    simp [flat,Seq.quot]
  · intro z
    obtain ⟨⟨x,y⟩,rfl⟩ := (s.e (i+1)).surjective z
    simpa [Seq.quot,r.away _ hi] using wHom s flat r i x y
end

theorem dualFree {m : ℕ} (h : ConjugateDual G (Fin m → ℤ[G]) P) :
    Nonempty (P ≃ₗ[ℤ[G]] (Fin m → ℤ[G])) := by
  obtain ⟨e,he⟩ := h
  let f : P →ₗ[ℤ[G]] (Fin m → ℤ[G]) :=
    { toFun := fun x j => bar (e x (Pi.single j 1))
      map_add' := by intro x y; ext1 j; simp
      map_smul' := by intro r x; ext1 j; simp [he,bar_mul] }
  have formula (x : P) (y : Fin m → ℤ[G]) :
      evalAt (Equiv.refl _) y (f x) = e x y := by
    have hy : y = ∑ i, y i • (Pi.single i 1 : Fin m → ℤ[G]) := by
      ext1 j; simp [Pi.single_apply]
    conv_rhs => rw [hy,map_sum]
    simp [evalAt,f]
  refine ⟨LinearEquiv.ofBijective f ⟨?_,?_⟩⟩
  · intro x y hxy
    apply e.injective
    apply LinearMap.ext; intro z
    rw [← formula,← formula,hxy]
  · intro y
    let l : (Fin m → ℤ[G]) →ₗ[ℤ[G]] ℤ[G] :=
      { toFun := fun x => evalAt (Equiv.refl _) x y
        map_add' := by intro x z; simp [evalAt,add_mul,Finset.sum_add_distrib]
        map_smul' := by intro r x; simp [evalAt,Finset.mul_sum,mul_assoc] }
    refine ⟨e.symm l,eval_ext (Equiv.refl _) (fun z => ?_)⟩
    rw [formula,e.apply_symm_apply]
    rfl

theorem truncationProof : truncation := by
  intro G _ B D k m hk hb hd ht
  obtain ⟨F,W,E,s,p,f,hF,hm,flat,t⟩ := ht
  have hf := (torsionExistsIff f).mp ⟨_,t⟩
  have h := splitD hk s flat p f hf
    (fun i hi => (exactIff _ _).mpr (hb _ hi))
    (fun i hi => (exactIff _ _).mpr (hd _ (by omega)))
  obtain ⟨r⟩ := retract h
  have top (i j : ℤ) (hi : i+1 ≠ k+1) (he : i+1+(j+1) = 2*k+1) :
      ConjugateDual G (F.V (i+1)) (homology B (j+1)) := by
    obtain ⟨a⟩ := topModel s flat r i hi
    exact dualHomology p.swap he (a.transport f hf).some
  refine ⟨concentratedOfSplit h,?_,?_,?_,?_⟩
  · have u := stableMiddle h k _ (r.split k).1 (r.split k).2
    obtain ⟨a,b,⟨e⟩⟩ := u
    exact ⟨a,b,⟨((middleIso r k).symm.prodCongr (LinearEquiv.refl _ _)).trans e⟩⟩
  · intro j hj hj'
    obtain ⟨l,rfl⟩ : ∃ l : ℤ, j = l+1 := ⟨j-1,by omega⟩
    obtain ⟨e,_⟩ := top (2*k-l-1) l (by omega) (by omega)
    constructor
    intro x y
    apply e.injective
    apply LinearMap.ext; intro z
    rw [hF.zero _ (by omega) z,map_zero,map_zero]
  · obtain ⟨a⟩ := midModel s flat r k (hF.zero _ (by omega))
    have hh := dualHomology p.swap (j := k-1) (by omega) (a.transport f hf).some
    rw [sub_add_cancel] at hh
    exact hh
  · have hh := top 0 (2*k-1) (by omega) (by omega)
    apply dualFree
    unfold Chains.V at hh
    rw [zero_add,hm,sub_add_cancel] at hh
    exact hh

open private shiftExists from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SimpleMaps
open private idZero from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Kernel

/-- Split off a suspended free vertex complex. The correction to a lift
is in the D block, hence the resulting equivalence has zero torsion. -/
theorem splitVertices {N : Chains G} (s : Seq D W N) (v : Map F N) (hv : torsion v 0) (hF : Stalk F 1)
    (hd : Subsingleton (homology D 0)) :
    ∃ (T : Chains G) (q : Seq D T F) (f : Map T W),
      (∀ i x y, T.d i (q.e (i+1) (x,y)) = q.e i (D.d i x,0)) ∧
      torsion f 0 ∧ ∀ i x y, ((s.e i).symm (f.app i (q.e i (x,y)))).2 = v.app i y := by
  let c (i : ℤ) := LinearMap.fst _ _ _ ∘ₗ (s.e i).symm.toLinearMap ∘ₗ W.d i ∘ₗ
    (s.e (i+1)).toLinearMap ∘ₗ LinearMap.inr _ _ _ ∘ₗ v.app (i+1)
  have hc (i : ℤ) y : W.d i (s.e (i+1) (0,v.app (i+1) y)) = s.e i (c i y,0) := by
    apply (s.e i).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    exact Prod.ext rfl ((s.proj i 0 _).trans (by rw [v.comm,hF.diff,map_zero]))
  have mem (i : ℤ) (x : F.V (i+1)) : c i x ∈ LinearMap.range (D.d i) := by
    by_cases hi : i+1 = 1
    · obtain ⟨j,rfl⟩ : ∃ j : ℤ, i = j+1 := ⟨i-1,by omega⟩
      have h := W.dd j (s.e (j+1+1) (0,v.app (j+1+1) x))
      rw [hc,s.inc,← map_zero (s.e j),(s.e j).injective.eq_iff] at h
      have hz : Subsingleton (homology D (j+1)) := by rw [show j+1 = 0 by omega]; exact hd
      exact (exactIff D j).mpr hz _ (congrArg Prod.fst h)
    · rw [hF.zero _ hi x,map_zero]
      exact Submodule.zero_mem _
  have lift (i : ℤ) : ∃ a : F.V (i+1) →ₗ[ℤ[G]] D.V (i+1), ∀ y, D.d i (a y) = c i y := by
    obtain ⟨a,ha⟩ := Module.projective_lifting_property (D.d i).rangeRestrict
      ((c i).codRestrict _ (mem i)) (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩)
    exact ⟨a,fun y => congrArg Subtype.val (DFunLike.congr_fun ha y)⟩
  choose b hb using lift
  obtain ⟨a,ha⟩ := shiftExists (fun i => F.V i →ₗ[ℤ[G]] D.V i) b
  obtain ⟨T,q,flat⟩ := sumWithStalk D hF
  let u := fun i => (s.e i).toLinearMap ∘ₗ
    ((LinearMap.fst _ _ _ - a i ∘ₗ LinearMap.snd _ _ _).prod (v.app i ∘ₗ LinearMap.snd _ _ _)) ∘ₗ
    (q.e i).symm.toLinearMap
  have hu (i : ℤ) x y : u i (q.e i (x,y)) = s.e i (x - a i y,v.app i y) := by simp [u]
  have comm (i : ℤ) x : W.d i (u (i+1) x) = u i (T.d i x) := by
    obtain ⟨⟨z,y⟩,rfl⟩ := (q.e (i+1)).surjective x
    rw [hu,flat,hu,ha,show (z - b i y,v.app (i+1) y) = (z - b i y,0) + (0,v.app (i+1) y) by simp,
      map_add,map_add,s.inc,hc,← map_add]
    simp [hb]
  let f : Map T W := ⟨u,comm⟩
  have hp (i : ℤ) x y : ((s.e i).symm (f.app i (q.e i (x,y)))).2 = v.app i y := by simp [f,hu]
  refine ⟨T,q,f,flat,?_,hp⟩
  simpa using triangular q s (identity D) f v
    (by intro i x; simp [f,hu,identity]) hp (idZero D) hv

open KernelDualitySpec
open private succAll from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SimpleMaps
variable {A C R J L T I : Chains G}

/-- Switch the two cones before passing to homology. The projection
discards precisely the two copies of R paired by the identity. -/
theorem switch (g : Map C R) (h : Map A C) (q : Map A R)
    (d : Fiber g D) (j : Fiber q J) (l : CoFiber h L)
    (nat : Homotopic (comp g h) q) :
    ∃ (u : Map J D) (T : Chains G) (t : CoFiber u T) (p : Map T L),
      torsion p 0 ∧ ∀ i y x v a,
        p.app (i+1) (t.e i (d.e (i+1) (y,x),j.e i (v,a))) = l.e i (x,a) := by
  obtain ⟨H,hh⟩ := nat
  let b := fun i => (d.e i).toLinearMap ∘ₗ
    ((LinearMap.fst _ _ _ + H i ∘ₗ LinearMap.snd _ _ _).prod
      (h.app i ∘ₗ LinearMap.snd _ _ _)) ∘ₗ (j.e i).symm.toLinearMap
  have be (i : ℤ) v a : b i (j.e i (v,a)) = d.e i (v + H i a,h.app i a) := by simp [b]
  have comm (i : ℤ) z : D.d i (b (i+1) z) = b i (J.d i z) := by
    obtain ⟨⟨v,a⟩,rfl⟩ := (j.e (i+1)).surjective z
    rw [be,d.bd,j.bd,be,h.comm,hh,map_add]
    simp only [comp,LinearMap.comp_apply,(d.e i).injective.eq_iff,Prod.mk.injEq]
    exact ⟨by abel,trivial⟩
  let u : Map J D := ⟨b,comm⟩
  obtain ⟨T,⟨t⟩⟩ := KernelDuality.cofiber_exists u
  obtain ⟨I,⟨c⟩⟩ := Kernel.existsFiberProof (identity R)
  obtain ⟨e,he⟩ := shiftExists (fun i => (I.V i × L.V i) ≃ₗ[ℤ[G]] T.V i)
    (fun i => ((c.e (i+1)).symm.prodCongr (l.e i).symm).trans
      ((LinearEquiv.prodProdProdComm _ _ _ _ _).trans
        (((d.e (i+1)).prodCongr (j.e i)).trans (t.e i))))
  have eq (i : ℤ) y v x a : e (i+1) (c.e (i+1) (y,v),l.e i (x,a)) =
      t.e i (d.e (i+1) (y,x),j.e i (v,a)) := by simp [he]
  have std : ∀ i, Standard (e i) := by
    apply succAll
    intro i
    obtain ⟨α,ay,av⟩ := c.basis (i+1)
    obtain ⟨β,bx,ba⟩ := l.basis i
    obtain ⟨γ,gy,gx⟩ := d.basis (i+1)
    obtain ⟨δ,dv,da⟩ := j.basis i
    obtain ⟨ε,el,er⟩ := t.basis i
    refine ⟨(Equiv.sumCongr α.symm β.symm).trans ((Equiv.sumSumSumComm _ _ _ _).trans
      ((Equiv.sumCongr γ δ).trans ε)),?_,?_⟩
    · intro z
      obtain ⟨w,rfl⟩ := α.surjective z
      rw [← show l.e i (0,0) = 0 from map_zero _]
      cases w with
      | inl w => rw [← ay,eq,gy,show j.e i (0,0) = 0 from map_zero _,el]; simp
      | inr w => rw [← av,eq,dv,show d.e (i+1) (0,0) = 0 from map_zero _,er]; simp
    · intro z
      obtain ⟨w,rfl⟩ := β.surjective z
      rw [← show c.e (i+1) (0,0) = 0 from map_zero _]
      cases w with
      | inl w => rw [← bx,eq,gx,show j.e i (0,0) = 0 from map_zero _,el]; simp
      | inr w => rw [← ba,eq,da,show d.e (i+1) (0,0) = 0 from map_zero _,er]; simp
  have bd (i : ℤ) y v x a :
      T.d (i+1) (e (i+1+1) (c.e (i+1+1) (y,v),l.e (i+1) (x,a))) =
        e (i+1) (c.e (i+1) (-(R.d (i+1+1) y + g.app (i+1+1) x) - (v + H (i+1) a),
          R.d (i+1) v + q.app (i+1) a),L.d (i+1) (l.e (i+1) (x,a))) := by
    rw [eq,t.bd,l.bd,eq,d.bd,j.bd,← map_neg]
    simp only [u,be,← map_sub,Prod.mk_sub_mk,Prod.neg_mk,neg_neg]
  have inc : ∀ i x, T.d i (e (i+1) (x,0)) = e i (I.d i x,0) := by
    apply succAll
    intro i x
    obtain ⟨⟨y,v⟩,rfl⟩ := (c.e (i+1+1)).surjective x
    rw [← show l.e (i+1) (0,0) = 0 from map_zero _,bd,c.bd]
    simp [identity,sub_eq_add_neg,add_comm,show l.e (i+1) (0,0) = 0 from map_zero _]
  have proj : ∀ i x y, ((e i).symm (T.d i (e (i+1) (x,y)))).2 = L.d i y := by
    apply succAll
    intro i x y
    obtain ⟨⟨z,v⟩,rfl⟩ := (c.e (i+1+1)).surjective x
    obtain ⟨⟨w,a⟩,rfl⟩ := (l.e (i+1)).surjective y
    rw [bd,LinearEquiv.symm_apply_apply]
  let s : Seq I T L := ⟨e,std,inc,proj⟩
  refine ⟨u,T,t,s.quot,Kernel.deletionProof _ (idZero R) c s,?_⟩
  intro i y x v a
  rw [← eq]
  simp [s,Seq.quot]


theorem cofiberSequence (u : Map (Kernel.desuspend J) D) (t : CoFiber u T) :
    Nonempty (Seq D T J) := by
  obtain ⟨e,he⟩ := shiftExists (fun i => (D.V i × J.V i) ≃ₗ[ℤ[G]] T.V i) t.e
  refine ⟨⟨e,?_,?_,?_⟩⟩
  · apply succAll
    intro i
    rw [he]
    exact t.basis i
  · apply succAll
    intro i x
    rw [he,he,t.bd]
    simp
  · apply succAll
    intro i x y
    rw [he,he,t.bd,LinearEquiv.symm_apply_apply]
    simp [Kernel.desuspend]

theorem triangleOfTransfer {m : ℕ} (g : Map C R) (h : Map A C) (q : Map A R)
    (d : Fiber g D) (j : Fiber q (Kernel.desuspend J)) (l : CoFiber h L)
    (nat : Homotopic (comp g h) q) (v : Map F J) (hv : torsion v 0)
    (hF : Stalk F 1) (hm : F.r 1 = m) (hd : Subsingleton (homology D 0))
    (p : Dual (2*k+1) B E) (w : Map L E) (hw : torsion w 0) :
    Triangle B D k m := by
  obtain ⟨u,T,t,b,hb,_⟩ := switch g h q d j l nat
  obtain ⟨s⟩ := cofiberSequence u t
  obtain ⟨W,r,f,flat,hf,_⟩ := splitVertices s v hv hF hd
  refine ⟨F,W,E,r,p,comp w (comp b f),hF,hm,flat,?_⟩
  simpa using chainCompositionProof _ _ _ _ (chainCompositionProof _ _ _ _ hf hb) hw


open private shiftedFiber suspend unshift from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Tubes
open private joinRows joinBasis from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SimpleMaps

private def rotate (X Y Z U : Type) :
    ((X ⊕ Y ⊕ Z) ⊕ U) ≃ ((Y ⊕ U) ⊕ (X ⊕ Z)) where
  toFun
    | .inl (.inl x) => .inr (.inl x)
    | .inl (.inr (.inl y)) => .inl (.inl y)
    | .inl (.inr (.inr z)) => .inr (.inr z)
    | .inr a => .inl (.inr a)
  invFun
    | .inr (.inl x) => .inl (.inl x)
    | .inl (.inl y) => .inl (.inr (.inl y))
    | .inr (.inr z) => .inl (.inr (.inr z))
    | .inl (.inr a) => .inr a
  left_inv := by rintro ((_|(_|_))|_) <;> rfl
  right_inv := by rintro ((_|_)|(_|_)) <;> rfl

theorem vertexCone {Q : Chains G} (s : Seq Q A R) (hQ : Stalk Q 0) :
    ∃ (J F : Chains G) (_ : Fiber s.quot (Kernel.desuspend J)) (v : Map F J),
      torsion v 0 ∧ Stalk F 1 ∧ F.r 1 = Q.r 0 := by
  obtain ⟨J,⟨j⟩⟩ := shiftedFiber s.quot
  obtain ⟨F,t,ht,dt⟩ := suspend Q
  obtain ⟨b,hb⟩ := shiftExists (fun i => F.V i →ₗ[ℤ[G]] J.V i)
    (fun i => (j.e i).toLinearMap ∘ₗ LinearMap.inr _ _ _ ∘ₗ
      (s.e i).toLinearMap ∘ₗ LinearMap.inl _ _ _ ∘ₗ (t i).symm.toLinearMap)
  have be (i : ℤ) z : b (i+1) (t i z) = j.e i (0,s.e i (z,0)) := by rw [hb]; simp
  have comm : ∀ i x, J.d i (b (i+1) x) = b i (F.d i x) := by
    apply succAll
    intro i x
    obtain ⟨z,rfl⟩ := (t (i+1)).surjective x
    rw [be,unshift j,dt,be,s.inc]
    simp [Seq.quot,← map_neg]
  let v : Map F J := ⟨b,comm⟩
  have rank (i : ℤ) : F.r (i+1) = Q.r i := Fin.equiv_iff_eq.mp ⟨(ht i).choose.symm⟩
  refine ⟨J,F,j,v,?_,?_,rank 0⟩
  case refine_2 =>
    intro i hi
    obtain ⟨k,rfl⟩ : ∃ k : ℤ, i = k+1 := ⟨i-1,by omega⟩
    rw [rank,hQ _ (by omega)]
  obtain ⟨P,p,M,m,hm⟩ := idZero F
  obtain ⟨N,n,K,k,hk⟩ := idZero R
  let e (i : ℤ) : (J.V (i+1) × F.V i) ≃ₗ[ℤ[G]] (P.V (i+1) × N.V (i+1)) :=
    let a := fun x : J.V (i+1) => (j.e i).symm x
    let c := fun x : J.V (i+1) => (s.e i).symm (a x).2
    let d := fun x : P.V (i+1) => (p.e i).symm x
    let f := fun x : N.V (i+1) => (n.e i).symm x
    { toFun := fun x => (p.e i (t i (c x.1).1,x.2), n.e i ((a x.1).1,(c x.1).2))
      invFun := fun x => (j.e i ((f x.2).1,s.e i ((t i).symm (d x.1).1,(f x.2).2)),(d x.1).2)
      left_inv := by rintro ⟨x,y⟩; simp [a,c,d,f]
      right_inv := by rintro ⟨x,y⟩; simp [a,c,d,f]
      map_add' := by intro x y; simp [a,c,Prod.mk_add_mk,← map_add]; simp
      map_smul' := by intro r x; simp only [a,c,Prod.smul_fst,Prod.smul_snd,map_smul,Prod.smul_mk]; rw [← Prod.smul_mk,← Prod.smul_mk,map_smul,map_smul]; rfl }
  have eq (i : ℤ) y z x a : e i (j.e i (y,s.e i (z,x)),a) =
      (p.e i (t i z,a),n.e i (y,x)) := by simp [e]
  have inv (i : ℤ) y z x a : (e i).symm (p.e i (t i z,a),n.e i (y,x)) =
      (j.e i (y,s.e i (z,x)),a) := (e i).symm_apply_eq.mpr (eq i y z x a).symm
  refine KernelDuality.filtered v M K m k hm hk (fun _ => 0) e ?_
    (fun i => (e i).symm) (by simp) ?_
  · intro i
    obtain ⟨α,al,ar⟩ := j.basis i
    obtain ⟨β,bl,br⟩ := s.basis i
    obtain ⟨γ,gl,gr⟩ := p.basis i
    obtain ⟨δ,dl,dr⟩ := n.basis i
    obtain ⟨τ,ht'⟩ := ht i
    obtain ⟨jl,jr⟩ := joinBasis (G := G) (finSumFinEquiv : Fin (P.r (i+1)) ⊕
      Fin (N.r (i+1)) ≃ Fin (P.r (i+1) + N.r (i+1)))
    let σ := (Equiv.sumCongr (α.symm.trans (Equiv.sumCongr (Equiv.refl _) β.symm))
      (Equiv.refl _)).trans ((rotate _ _ _ _).trans
        ((Equiv.sumCongr ((Equiv.sumCongr τ (Equiv.refl _)).trans γ) δ).trans finSumFinEquiv))
    have sz : s.e i (0,0) = 0 := map_zero _
    have jz : j.e i (0,0) = 0 := map_zero _
    have pz : p.e i (0,0) = 0 := map_zero _
    have nz : n.e i (0,0) = 0 := map_zero _
    refine ⟨σ,?_,?_⟩
    · intro w
      obtain ⟨z,rfl⟩ := α.surjective w
      rw [LinearEquiv.trans_apply]
      cases z with
      | inl y =>
        rw [← al,← sz,eq,map_zero,pz,dl,jr]
        simp [σ,rotate]
      | inr z =>
        obtain ⟨x,rfl⟩ := β.surjective z
        rw [← ar]
        cases x with
        | inl x => rw [← bl,eq,ht',gl,nz,jl]; simp [σ,rotate]
        | inr x => rw [← br,eq,map_zero,pz,dr,jr]; simp [σ,rotate]
    · intro w
      rw [LinearEquiv.trans_apply,← jz,← sz,eq,map_zero,gr,nz,jl]
      simp [σ,rotate]
  · intro i u w
    obtain ⟨⟨z,a⟩,rfl⟩ := (p.e (i+1)).surjective u
    obtain ⟨z,rfl⟩ := (t (i+1)).surjective z
    obtain ⟨⟨y,x⟩,rfl⟩ := (n.e (i+1)).surjective w
    let r := ((s.e i).symm (A.d i (s.e (i+1) (z,x)))).1
    refine ⟨p.e i (t i (-r) + a,-F.d i a),?_,?_⟩
    · intro hw
      have hz : (y,x) = (0,0) := (n.e (i+1)).injective (hw.trans (map_zero _).symm)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hz
      simp [r,s.inc,p.boundary,identity,dt]
    obtain ⟨a',rfl⟩ := (t i).surjective a
    have hr : A.d i (s.e (i+1) (z,x)) = s.e i (r,R.d i x) := by
      apply (s.e i).symm.injective
      rw [LinearEquiv.symm_apply_apply]
      exact Prod.ext rfl (s.proj i z x)
    rw [inv,n.boundary,← map_add,inv]
    change (J.d _ _ + b _ _, -F.d _ _) = _
    simp only [LinearMap.fst_apply,LinearMap.snd_apply]
    rw [unshift j,be,hr,← map_add]
    simp only [Seq.quot,identity,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,LinearMap.snd_apply,LinearMap.id_apply,Prod.mk_add_mk,add_zero,← map_neg,← map_add,Prod.neg_mk]

theorem coneSwitch {Q : Chains G} (s : Seq Q A R) (hQ : Stalk Q 0)
    (g : Map C R) (h : Map A C) (d : Fiber g D) (l : CoFiber h L)
    (nat : Homotopic (comp g h) s.quot) (hd : Subsingleton (homology D 0))
    (p : Dual (2*k+1) B E) (w : Map L E) (hw : torsion w 0) :
    Triangle B D k (Q.r 0) := by
  obtain ⟨J,F,j,v,hv,hF,hm⟩ := vertexCone s hQ
  exact triangleOfTransfer g h s.quot d j l nat v hv hF hm hd p w hw


theorem comparisonOfTransfer {Q : Chains G} (s : Seq Q A R) (hQ : Stalk Q 0)
    (g : Map C R) (h : Map A C) (d : Fiber g D) (l : CoFiber h L)
    (nat : Homotopic (comp g h) s.quot) (p : Dual (2*k+1) B E)
    (w : Map L E) (hw : torsion w 0) (hk : 2 ≤ k)
    (hd : ∀ i, i ≤ k → Subsingleton (homology D i))
    (hb : ∀ i, i < k → Subsingleton (homology B i)) :
    Triangle B D k (Q.r 0) ∧ Groups B D k (Q.r 0) := by
  have tr := coneSwitch s hQ g h d l nat (hd 0 (by omega)) p w hw
  exact ⟨tr,truncationProof hk hb hd tr⟩


section Signs
open SmoothPD.Adjoint
variable {d : ℕ}

/-- Remove the cap signs by a signed diagonal change of basis. -/
theorem unsigned (p : SmoothPDSpec.Dual d B T) :
    ∃ (E : Chains G) (_ : Dual d B E) (f : Map T E), torsion f 0 := by
  let E : Chains G := {
    r := T.r
    bounded := T.bounded
    d := fun i => sign ((d : ℤ)-i) • T.d i
    dd := by intro i x; simp only [LinearMap.smul_apply,map_zsmul,T.dd,smul_zero] }
  let δ := fun i : ℤ => ((d : ℤ)-i+1)/2
  let f : Map T E := {
    app := fun i => sign (δ i) • (LinearMap.id : T.V i →ₗ[ℤ[G]] T.V i)
    comm := by
      intro i x
      change sign ((d : ℤ)-i) • T.d i (sign (δ (i+1)) • x) = sign (δ i) • T.d i x
      rw [map_zsmul,smul_smul,SmoothPD.Adjoint.sign_mul]
      have he : (d : ℤ)-i = δ i + δ (i+1) := by unfold δ; omega
      rw [he,add_assoc,← SmoothPD.Adjoint.sign_mul,← SmoothPD.Adjoint.sign_mul,sign_sq,mul_one] }
  refine ⟨E,⟨p.index,?_⟩,f,?_⟩
  · intro i j h x y
    let σ := p.index i (j+1) (by omega)
    let τ := p.index (i+1) j (by omega)
    have aux (z : T.V j) (u : B.V (i+1)) :
        KernelDuality.ev τ z u = bar (evalAt τ u z) := by
      simp only [KernelDuality.ev,evalAt,map_sum,bar_mul,bar_bar]
      rfl
    have aux' (z : T.V (j+1)) (u : B.V i) :
        KernelDuality.ev σ z u = bar (evalAt σ u z) := by
      simp only [KernelDuality.ev,evalAt,map_sum,bar_mul,bar_bar]
      rfl
    have he := KernelDuality.ev_d p i j (by omega) y x
    have hh : KernelDuality.ev τ (E.d j y) x = KernelDuality.ev σ y (B.d i x) := by
      change KernelDuality.ev τ (sign ((d : ℤ)-j) • T.d j y) x = _
      have sc (r : ℤ) z : KernelDuality.ev τ (r • z) x = r • KernelDuality.ev τ z x := by
        simp only [KernelDuality.ev,Pi.smul_apply,smul_mul_assoc,Finset.smul_sum]
      rw [sc,he,show (d : ℤ)-j = i+1 by omega,smul_smul,sign_sq,one_smul]
    rw [aux,aux'] at hh
    exact bar.injective hh.symm
  · apply KernelDuality.signed_simple
    intro i
    refine ⟨Equiv.refl _,fun _ => δ i,?_⟩
    apply LinearMap.ext
    intro x
    funext j
    exact (KernelDuality.signed_app (Equiv.refl _) (fun _ => δ i) x j).symm

theorem comparisonSigned {Q : Chains G} (s : Seq Q A R) (hQ : Stalk Q 0)
    (g : Map C R) (h : Map A C) (b : Fiber g D) (l : CoFiber h L)
    (nat : Homotopic (comp g h) s.quot) (p : SmoothPDSpec.Dual d B T)
    (w : Map L T) (hw : torsion w 0) (hk : 2 ≤ k) (he : (d : ℤ) = 2*k+1)
    (hd : ∀ i, i ≤ k → Subsingleton (homology D i))
    (hb : ∀ i, i < k → Subsingleton (homology B i)) :
    Triangle B D k (Q.r 0) ∧ Groups B D k (Q.r 0) := by
  obtain ⟨E,P,f,hf⟩ := unsigned p
  rw [he] at P
  exact comparisonOfTransfer s hQ g h b l nat P (comp f w)
    (by simpa using chainCompositionProof _ _ _ _ hw hf) hk hd hb

end Signs

section Target
open P202.Cellular P202Specs.Topology P202.Topology
open KTheoryFoundations.RelativeObstructionStages Set
open DeckSpec JointTopology.Homotopy TubeModels
open TubeModelsSpec (Labels Orient)
open HCover.Spec SubgroupCover SimpleMaps.GeometryRows SimpleMaps.Transport
set_option maxHeartbeats 2400000
variable {Y : Type} [TopologicalSpace Y] [CWStructure Y] {b : Y}
  {A Q N : Subcomplex Y} {ω : Orient}

/-- Extend a prescribed enumeration's lifts, without changing them on any surviving cell. -/
theorem extendSelection (l : Choices (ContinuousMap.id Y) b N)
    (hp : P202Specs.Topology.Covering (endpoint (⊥ : Subgroup (Pi1 Y b)))) :
    ∃ s : Selection b, Valid s ∧ ∀ n c z,
      ((l n c).val z).val.2 = s n (fun u => characteristic Y n c.val u) z := by
  classical
  obtain ⟨s,hs⟩ := selection b hp
  let disk (n : ℕ) (c : RelCell N n) := fun u => characteristic Y n c.val u
  let w (n : ℕ) (c : RelCell N n) : C(Disk n,Total b) :=
    ⟨fun z => ((l n c).val z).val.2,continuous_snd.comp
      (continuous_subtype_val.comp (l n c).val.continuous)⟩
  let t : Selection b := fun n f =>
    if h : ∃ c, disk n c = f then w n h.choose else s n f
  refine ⟨t,?_,?_⟩
  · intro n f hf z
    dsimp only [t]
    split
    next h =>
      refine (congrFun h.choose_spec z).symm.trans ?_
      exact ((l n h.choose).property z).symm.trans (((l n h.choose).val z).property)
    next => exact hs n f hf z
  · intro n c z
    have h : ∃ a, disk n a = disk n c := ⟨c,rfl⟩
    change w n c z = t n (disk n c) z
    rw [show t n (disk n c) = w n h.choose from dite_eq_left h]
    have he : h.choose = c := Subtype.ext (DeckChains.cell_inj (congrFun h.choose_spec))
    rw [he]

theorem vertexRank {m : ℕ} {U : Chains (Pi1 Y b)} {a : Labels Y b U}
    (L : Listing Q.carrier a) (hq : Q.carrier ⊆ skeleton Y 0)
    (v : Fin m → Y) (hv : Function.Injective v) (eq : Q.carrier = range v) :
    Stalk U 0 ∧ U.r 0 = m := by
  constructor
  · intro i hi
    rcases lt_or_gt_of_ne hi with hn|hn
    · exact L.neg _ hn
    obtain ⟨n,rfl⟩ : ∃ n : ℕ, i = ↑n := ⟨i.toNat,by omega⟩
    apply Nat.eq_zero_of_not_pos
    intro h
    let c := L.cells n ⟨0,h⟩
    exact (TubeLocalKernels.onlyVertices hq n (by omega)).false
      ⟨c.val,(DeckChains.cell_mem Q c.val (origin n)).mpr c.property⟩
  · let f : Active Q.carrier 0 → Q := fun c =>
      ⟨interiorMap Y 0 c.val (origin 0),c.property⟩
    have inj : Function.Injective f := by
      intro x y h
      apply Subtype.ext
      apply DeckChains.cell_inj
      intro z
      rw [Subsingleton.elim z (interiorInclusion 0 (origin 0))]
      exact congrArg Subtype.val h
    have sur : Function.Surjective f := by
      intro y
      obtain ⟨c,hc⟩ := TubeLocalKernels.atVertex (hq y.property)
      have h : interiorMap Y 0 c.val (origin 0) = y.val := hc _
      exact ⟨⟨c.val,h.symm ▸ y.property⟩,Subtype.ext h⟩
    have e : Fin m ≃ Q := Equiv.ofBijective
      (fun i => (⟨v i,by rw [eq]; exact mem_range_self i⟩ : Q))
      ⟨fun _ _ h => hv (congrArg Subtype.val h),by
        intro y
        obtain ⟨i,hi⟩ := (show y.val ∈ range v by rw [← eq]; exact y.property)
        exact ⟨i,Subtype.ext hi⟩⟩
    exact Fin.equiv_iff_eq.mp ⟨((L.cells 0).trans (Equiv.ofBijective f ⟨inj,sur⟩)).trans e.symm⟩

variable {R : Chains (Pi1 Y b)} {l : Choices (ContinuousMap.id Y) b N}
    [cwR : CWStructure (IdSpace b)] {P : Frame (ContinuousMap.id Y) b N ω l}

def targetLabels (e : Enumeration P R) : Labels Y b R :=
  fun n j z => (characteristic Y n (e.index n j).val z,((l n (e.index n j)).val z).val.2)

def targetBook (e : Enumeration P R) : Book ω N.carrierᶜ (targetLabels e) :=
  ⟨Y,ContinuousMap.id Y,ContinuousMap.id Y,N,whole N,l,P,e,fun _ _ _ => rfl⟩

variable [ConnectedSpace Y] [Finite (Σ n, Cell Y n)]

theorem targetQuotient {m : ℕ} (e : Enumeration P R)
    (sep : Disjoint Q.carrier A.carrier) (hN : N.carrier = Q.carrier ∪ A.carrier)
    (hq : Q.carrier ⊆ skeleton Y 0) (v : Fin m → Y)
    (hv : Function.Injective v) (eq : Q.carrier = range v) :
    ∃ (U K : Chains (Pi1 Y b)) (s : Seq U K R)
      (a : Choices (ContinuousMap.id Y) b A) (_ : CWStructure (IdSpace b))
      (M : Frame (ContinuousMap.id Y) b A ω a) (d : Enumeration M K),
      Stalk U 0 ∧ U.r 0 = m ∧ Push (targetBook d) (targetBook (cwR := cwR) e) id s.quot := by
  have hp := ((IndexGeometry.TOP08.Covering.cw Y).2.2.2 b).2.1.1
  obtain ⟨σ,hσ,hl⟩ := extendSelection l hp
  have he : Aligned σ id (targetLabels e) := fun n j z => hl n (e.index n j) z
  obtain ⟨a,ha⟩ := selectedChoices (ContinuousMap.id Y) A hp hσ
  obtain ⟨W,w⟩ := DeckChains.frames (ContinuousMap.id Y) b hp
  letI := W
  obtain ⟨M⟩ := w A ω a
  obtain ⟨K,⟨d⟩⟩ := enumerate M
  have hd : Aligned σ id (targetLabels d) := fun n j z => ha n (d.index n j) z
  obtain ⟨T,ht,hc⟩ := part hσ ω (h := ContinuousMap.id Y) (fun _ _ h => h) Q Q
    (fun _ h => h)
  obtain ⟨Z⟩ := partRecord ht hc
  have hr := vertexRank Z.dst.list hq v hv eq
  have hx : Disjoint (range Z.dst.i) N.carrierᶜ := by
    rw [Z.cod,hN]
    exact disjoint_left.mpr fun _ h hn => hn (Or.inl h)
  obtain ⟨u,hu⟩ := horizontal Z.dst (targetBook d) id Z.target (fun _ => rfl)
    (by change _ ⊆ range (id : Y → Y); simp) (fun x _ => Z.cod.le (mem_range_self x))
  obtain ⟨r,hr'⟩ := horizontal (targetBook d) (targetBook (cwR := cwR) e) id
    (fun _ => rfl) (fun _ => rfl) (by exact Subset.rfl)
    (fun x h => fun hx => h (by rw [hN]; exact Or.inr hx))
  obtain ⟨s,_,_,pr⟩ := sequenceOf Z.dst (targetBook d) (targetBook (cwR := cwR) e)
    (by
      rw [hN]
      ext x
      simp only [mem_compl_iff,mem_union]
      have h : x ∈ Q.carrier → x ∉ A.carrier := fun h => disjoint_left.mp sep h
      tauto)
    (by rw [Z.cod] at hx; exact hx) hx Z.aligned.2 hd he hu hr'
  have hs : s.quot = r := by
    exact (show ∀ f g : Map K R, f.app = g.app → f = g from by rintro ⟨_,_⟩ ⟨_,_⟩ h; congr 1) _ _
      (funext fun i => LinearMap.ext (pr i))
  exact ⟨_,_,s,a,W,M,d,hr.1,hr.2,hs.symm ▸ hr'⟩

end Target

section Suspension
open Subdivision (initial initialComp initialCone forgetExact)
variable {U V X Y : Chains G}

structure Suspension (U X : Chains G) where
  e : ∀ i, U.V i ≃ₗ[ℤ[G]] X.V (i+1)
  basis : ∀ i, ∃ σ : Fin (U.r i) ≃ Fin (X.r (i+1)),
    ∀ j, e i (Pi.single j 1) = Pi.single (σ j) 1
  bd : ∀ i x, X.d (i+1) (e (i+1) x) = e i (-U.d i x)

theorem suspensionExists (U : Chains G) : ∃ X, Nonempty (Suspension U X) := by
  obtain ⟨X,e,b,h⟩ := suspend U
  exact ⟨X,⟨⟨e,b,h⟩⟩⟩

namespace Suspension
variable (a : Suspension U X) (b : Suspension V Y)
include a b in
theorem lift (f : Map U V) :
    ∃ g : Map X Y, ∀ i x, g.app (i+1) (a.e i x) = b.e i (f.app i x) := by
  obtain ⟨w,hw⟩ := shiftExists (fun i => X.V i →ₗ[ℤ[G]] Y.V i)
    (fun i => (b.e i).toLinearMap ∘ₗ f.app i ∘ₗ (a.e i).symm.toLinearMap)
  have eq (i : ℤ) x : w (i+1) (a.e i x) = b.e i (f.app i x) := by rw [hw]; simp
  refine ⟨⟨w,?_⟩,eq⟩
  apply succAll
  intro i x
  obtain ⟨x,rfl⟩ := (a.e (i+1)).surjective x
  rw [eq,b.bd,a.bd,eq,f.comm,map_neg (f.app i)]

include a in
theorem liftHom {f : Map U U} {g : Map X X}
    (h : ∀ i x, g.app (i+1) (a.e i x) = a.e i (f.app i x))
    (hf : Homotopic f (identity U)) : Homotopic g (identity X) := by
  obtain ⟨s,hs⟩ := hf
  obtain ⟨w,hw⟩ := shiftExists (fun i => X.V i →ₗ[ℤ[G]] X.V (i+1))
    (fun i => (a.e (i+1)).toLinearMap ∘ₗ (-s i) ∘ₗ (a.e i).symm.toLinearMap)
  have eq (i : ℤ) x : w (i+1) (a.e i x) = a.e (i+1) (-s i x) := by rw [hw]; simp
  refine ⟨w,?_⟩
  apply succAll
  intro i x
  obtain ⟨x,rfl⟩ := (a.e (i+1)).surjective x
  rw [h,eq,a.bd,a.bd,eq,map_neg (U.d _),map_neg (s _),neg_neg,neg_neg,← map_add,← map_add,← hs]
  rfl

include a in
theorem coneSeq {f : Map U V} (l : Fiber f (Kernel.desuspend L)) :
    ∃ s : Seq V L X, ∀ i y x, s.e (i+1) (y,a.e i x) = l.e i (y,x) := by
  obtain ⟨e,he⟩ := shiftExists (fun i => (V.V i × X.V i) ≃ₗ[ℤ[G]] L.V i)
    (fun i => ((LinearEquiv.refl _ _).prodCongr (a.e i).symm).trans (l.e i))
  have eq (i : ℤ) y x : e (i+1) (y,a.e i x) = l.e i (y,x) := by rw [he]; simp
  refine ⟨⟨e,?_,?_,?_⟩,eq⟩
  · apply succAll
    intro i
    obtain ⟨σ,hs⟩ := a.basis i
    obtain ⟨τ,hl,hr⟩ := l.basis i
    refine ⟨(Equiv.sumCongr (Equiv.refl _) σ.symm).trans τ,?_,?_⟩
    · intro j
      rw [← map_zero (a.e i),eq,hl]; rfl
    · intro j
      obtain ⟨k,rfl⟩ := σ.surjective j
      rw [← hs,eq,hr]; simp
  · apply succAll
    intro i y
    have ez (n : ℤ) (z : V.V (n+1)) : e (n+1) (z,0) = l.e n (z,0) := by simpa using eq n z 0
    rw [ez,unshift l,ez]
    simp
  · apply succAll
    intro i y z
    obtain ⟨x,rfl⟩ := (a.e (i+1)).surjective z
    rw [eq,unshift l,a.bd,← eq,LinearEquiv.symm_apply_apply]

end Suspension

variable {C' D' : Chains G}

theorem coneMap {f : Map U C} {g : Map V D}
    (l : Fiber f (Kernel.desuspend L)) (r : Fiber g (Kernel.desuspend T))
    (h : Map U V) (k : Map C D)
    (sq : Homotopic (comp k f) (comp g h)) :
    ∃ (w : Map L T) (H : ∀ i, U.V i →ₗ[ℤ[G]] D.V (i+1)),
      ∀ i y x, w.app (i+1) (l.e i (y,x)) = r.e i (k.app (i+1) y - H i x,h.app i x) := by
  obtain ⟨H,hH⟩ := sq
  obtain ⟨w,hw⟩ := shiftExists (fun i => L.V i →ₗ[ℤ[G]] T.V i)
    (fun i => (r.e i).toLinearMap ∘ₗ
      ((k.app (i+1) ∘ₗ LinearMap.fst _ _ _ - H i ∘ₗ LinearMap.snd _ _ _).prod
        (h.app i ∘ₗ LinearMap.snd _ _ _)) ∘ₗ (l.e i).symm.toLinearMap)
  have eq (i : ℤ) y x : w (i+1) (l.e i (y,x)) = r.e i (k.app (i+1) y - H i x,h.app i x) := by
    rw [hw]; simp
  refine ⟨⟨w,?_⟩,H,eq⟩
  apply succAll
  intro i z
  obtain ⟨⟨y,x⟩,rfl⟩ := (l.e (i+1)).surjective z
  have he := hH i x
  change g.app _ (h.app _ x) = k.app _ (f.app _ x) + _ + _ at he
  rw [eq,unshift r,unshift l,eq,map_sub,he,k.comm,h.comm,map_add,map_neg,map_neg]
  congr 2
  abel

theorem coneTorsion {f : Map U C} {g : Map V D}
    (l : Fiber f (Kernel.desuspend L)) (r : Fiber g (Kernel.desuspend T))
    (h : Map U V) (k : Map C D)
    (sq : Homotopic (comp k f) (comp g h))
    (a : Suspension U X) (b : Suspension V Y) (t : Map X Y)
    (ht : ∀ i x, t.app (i+1) (a.e i x) = b.e i (h.app i x))
    {z : Wh G} (hz : torsion t z) (hk : torsion k 0) :
    ∃ w : Map L T, torsion w z := by
  obtain ⟨w,H,hw⟩ := coneMap l r h k sq
  obtain ⟨s,hs⟩ := a.coneSeq l
  obtain ⟨s',hs'⟩ := b.coneSeq r
  refine ⟨w,?_⟩
  rw [← zero_add z]
  refine triangular s s' k w t ?_ ?_ hk hz
  · apply succAll
    intro i y
    rw [← map_zero (a.e i),hs,hw,← map_zero (b.e i),hs']
    simp
  · apply succAll
    intro i y x
    obtain ⟨x,rfl⟩ := (a.e i).surjective x
    rw [hs,hw,← hs',LinearEquiv.symm_apply_apply,ht]

theorem identityCone (U : Chains G) :
    ∃ (L : Chains G) (_ : Fiber (identity U) (Kernel.desuspend L)), torsion (initial L) 0 := by
  obtain ⟨K,c,S,p,h⟩ := idZero U
  let a : Fiber (identity U) (Kernel.desuspend (forgetExact K)) := {
    e := c.e
    basis := c.basis
    bd := by
      intro i y x
      change -(K.d (i+1) (c.e (i+1) (y,x))) = _
      erw [c.boundary i y x,← map_neg,Prod.neg_mk,neg_neg]
      rfl }
  exact ⟨_,a,K,initialCone K,S,p,h⟩

theorem Suspension.simple (a : Suspension U X) (b : Suspension V Y)
    (f : Map U V) (hf : torsion f 0) (t : Map X Y)
    (ht : ∀ i x, t.app (i+1) (a.e i x) = b.e i (f.app i x)) : torsion t 0 := by
  obtain ⟨g,hg,hh⟩ := (torsionExistsIff f).mp ⟨_,hf⟩
  obtain ⟨u,hu⟩ := b.lift a g
  have h : Equivalence t := by
    refine ⟨u,a.liftHom ?_ hg,b.liftHom ?_ hh⟩ <;>
      intro i x <;> simp only [comp,LinearMap.comp_apply,ht,hu]
  obtain ⟨z,hz⟩ := (torsionExistsIff t).mpr h
  obtain ⟨L,l,hl⟩ := identityCone U
  obtain ⟨T,r,hr⟩ := identityCone V
  obtain ⟨w,hw⟩ := coneTorsion l r f f (by exact ⟨fun _ => 0,by intros; simp [comp,identity]⟩)
    a b t ht hz hf
  have e := chainCompositionProof _ _ _ _ hl hw
  rw [initialComp,add_zero] at e
  exact (torsionUnique e hr) ▸ hz
end Suspension

section Caps
variable {U V X Y Q : Chains G} {d : ℕ} {m : ℕ}

theorem verticesUnderCap (s : Seq Q A R) (hq : Stalk Q 0) (a : Map U A)
    (ha : torsion a 0) :
    ∃ (J F : Chains G) (_ : Fiber (comp s.quot a) (Kernel.desuspend J)) (v : Map F J),
      torsion v 0 ∧ Stalk F 1 ∧ F.r 1 = Q.r 0 := by
  obtain ⟨T,F,t,v,hv,hF,hm⟩ := vertexCone s hq
  obtain ⟨J,⟨j⟩⟩ := shiftedFiber (comp s.quot a)
  obtain ⟨X,⟨x⟩⟩ := suspensionExists U
  obtain ⟨Y,⟨y⟩⟩ := suspensionExists A
  obtain ⟨w,hw⟩ := x.lift y a
  obtain ⟨f,hf⟩ := coneTorsion j t a (identity R)
    ⟨fun _ => 0,by intros; simp [comp,identity]⟩ x y w hw (x.simple y a ha w hw) (idZero R)
  obtain ⟨g,hg,hg'⟩ := (torsionExistsIff f).mp ⟨_,hf⟩
  refine ⟨J,F,j,comp g v,?_,hF,hm⟩
  simpa using chainCompositionProof _ _ _ _ hv (chainInverseProof f g hg hg' hf)

theorem changeD (a : Map D C) (ha : torsion a 0) (h : Triangle B C k m) :
    Triangle B D k m := by
  obtain ⟨F,W,E,s,p,t,hF,hm,flat,ht⟩ := h
  obtain ⟨L,q,bd⟩ := sumWithStalk D hF
  let z := fun i => (s.e i).toLinearMap ∘ₗ
    ((a.app i).prodMap LinearMap.id) ∘ₗ (q.e i).symm.toLinearMap
  have hz (i : ℤ) x y : z i (q.e i (x,y)) = s.e i (a.app i x,y) := by simp [z]
  have comm (i : ℤ) x : W.d i (z (i+1) x) = z i (L.d i x) := by
    obtain ⟨⟨u,v⟩,rfl⟩ := (q.e (i+1)).surjective x
    rw [hz,flat,bd,hz,a.comm]
  let f : Map L W := ⟨z,comm⟩
  have hf : torsion f 0 := by
    simpa using triangular q s a f (identity F) (fun i x => hz i x 0)
      (by intro i x y; simp [f,hz,identity]) ha (idZero F)
  exact ⟨F,L,E,q,p,comp t f,hF,hm,bd,by simpa using chainCompositionProof _ _ _ _ hf ht⟩

/-- The two cap maps are used in their forward directions. The homotopy
compares the relative push of the exterior cap with the projected target cap. -/
theorem comparisonCaps (s : Seq Q A R) (hq : Stalk Q 0)
    (f : Map X Y) (g : Map C R) (b : Fiber f B) (r : Fiber g D)
    (p : SmoothPDSpec.Dual d X V) (q : SmoothPDSpec.Dual d Y U)
    (a : Map U A) (c : Map V C) (ha : torsion a 0) (hc : torsion c 0)
    (nat : ∀ u, Pull p q f u → Homotopic (comp (comp g c) u) (comp s.quot a))
    (hk : 2 ≤ k) (he : (d : ℤ) = 2*k+1)
    (hd : ∀ i, i ≤ k → Subsingleton (homology D i))
    (hb : ∀ i, i < k → Subsingleton (homology B i)) :
    Triangle B D k (Q.r 0) ∧ Groups B D k (Q.r 0) := by
  obtain ⟨u,L,T,l,P,w,hu,hw,_⟩ := KernelDuality.dualModel f b p q
  obtain ⟨E,p',t,ht⟩ := unsigned P
  rw [he] at p'
  obtain ⟨J,F,j,v,hv,hF,hm⟩ := verticesUnderCap s hq a ha
  obtain ⟨H,⟨i⟩⟩ := Kernel.existsFiberProof (comp g c)
  have hf := KernelDuality.forward_simple c g r i hc
  obtain ⟨z,hz,hz'⟩ := (torsionExistsIff _).mp ⟨_,hf⟩
  have hz0 := chainInverseProof _ _ hz hz' hf
  have below : Below D (k+1) := fun n hn => (exactIff D n).mpr (hd _ (by omega))
  have zero : Subsingleton (homology H 0) := by
    have e := transfer _ z hz (bottom below (-1) (by omega))
    exact (exactIff H (-1)).mp e.exactAt
  have tr := triangleOfTransfer (comp g c) u _ i j l (nat u hu) v hv hF hm zero p'
    (comp t w) (by simpa using chainCompositionProof _ _ _ _ hw ht)
  have tr' := changeD z hz0 tr
  exact ⟨tr',truncationProof hk hb hd tr'⟩

end Caps

section CapTracks
open KernelDuality.Faces
open SmoothCapTorsion (row_apply)
variable {n : ℕ} {U : Chains G}

/-- Track the actual map under a change of diagonal table. This keeps
the homotopy required by the cone comparison, including the degree zero row. -/
theorem tableHomotopy (p : SmoothPDSpec.Dual n C U)
    (lo : ∀ i, i < 0 → C.r i = 0) (hi : ∀ i, i < 0 → D.r i = 0)
    (f g : Map U D) {m l : Table n C D} {a : Table (n+1) C D}
    (hf : ∀ (i j : ℕ) (e : i+j=n) x y, f.app j (Pi.single (p.index i j (by omega) x) 1) y =
      l i j e x y)
    (hg : ∀ (i j : ℕ) (e : i+j=n) x y, g.app j (Pi.single (p.index i j (by omega) x) 1) y =
      m i j e x y)
    (h : Change m l a) : Homotopic f g := by
  choose H hH using KernelDuality.Faces.realize p a
  refine ⟨H,?_⟩
  intro i
  suffices g.app (i+1) = f.app (i+1) + D.d (i+1) ∘ₗ H (i+1) + H i ∘ₗ U.d i by
    intro z; rw [this]; rfl
  apply SmoothPD.Adjoint.extRows
  intro x y
  have pos : 0 ≤ i+1 := by
    by_contra! e
    have := hi _ e
    have := y.isLt
    omega
  have ub : i+1 ≤ n := by
    by_contra! e
    have := lo (n-(i+1)) (by omega)
    have := ((p.index (n-(i+1)) (i+1) (by omega)).symm x).isLt
    omega
  obtain ⟨r,hr⟩ : ∃ r : ℕ, (r : ℤ) + (i+1) = n := ⟨(n-(i+1)).toNat,by omega⟩
  obtain ⟨s,hs⟩ : ∃ s : ℕ, i+1 = (s : ℤ) := ⟨(i+1).toNat,by omega⟩
  have e : r+s=n := by omega
  obtain ⟨x,rfl⟩ := (p.index r (i+1) hr).surjective x
  obtain ⟨y,rfl⟩ := (finCongr (congrArg D.r hs.symm)).surjective y
  simp only [LinearMap.add_apply,LinearMap.comp_apply,Pi.add_apply,finCongr_apply]
  have dh := indexed (D := D) p (fun j => D.d j ∘ₗ H j) hs e x y
  simp only [LinearMap.comp_apply] at dh
  rw [indexed p g.app hs e x y,indexed p f.app hs e x y,dh,hg _ _ e,hf _ _ e,h]
  congr 1
  · congr 1
    rw [row_apply,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have v := hH s r (s+1) (by omega) rfl x j
    change H s (Pi.single (p.index r s (by omega) x) 1) j = _ at v
    rw [v,smul_mul_assoc]
  · rw [row_apply,← Equiv.sum_comp (p.index (r+1) i (by omega))]
    apply Finset.sum_congr rfl
    intro j _
    erw [p.diff r i hr x j,hH i (r+1) s (by omega) hs j y]
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,← pow_add]
    have even : Even ((((r : ℤ)+1)%2).toNat + (r+1)) := by rw [Nat.even_iff]; omega
    rw [even.neg_one_pow,one_smul]

end CapTracks

section ReadComparison
open KernelDuality.Faces CapSection.Reversed CapSectionSpec
open P202.Cellular P202Specs.Topology JointTopology.Homotopy DeckSpec
open CategoryTheory JointTopology.CellComparison SimpleMaps.Transport
open KTheoryFoundations.EquivariantPrismChainsSpec
open LocalSpec
set_option maxHeartbeats 3000000

variable {X Y : TopCat.{0}} [CWStructure X] [CWStructure Y]
    {φ : X ⟶ Y} {b : Y} {S : Subcomplex X} {T : Subcomplex Y}
    {ω : TubeModelsSpec.Orient} {l : Choices φ.hom b S} {r : Choices (ContinuousMap.id Y) b T}
    [CWStructure (DeckSpec.Space φ.hom b)] [CWStructure (IdSpace b)]
    {P : Frame φ.hom b S ω l} {Q : Frame (ContinuousMap.id Y) b T ω r}
    {M N : Chains (Pi1 Y b)}

def TrackOver (φ : X ⟶ Y) (b : Y) (S : Set X) {N : Chains (Pi1 Y b)}
    (u v : Read (DeckSpec.Space φ.hom b) N) : Prop :=
  ∃ H : Track (DeckSpec.Space φ.hom b) N, Between u v H ∧
    (∀ i j, Good (X := X) (Y := Y) S (component (H i) j)) ∧
    (∀ i j, Good (X := X) (Y := Y) S (component (u i) j)) ∧
    (∀ i j, Good (X := X) (Y := Y) S (component (v i) j))

/-- Retain the cellular layer map itself in the comparison with singular push. -/
theorem cellularTrack (m : Enumeration P M) (d : Enumeration Q N) (p : Map M N)
    (F : CellularMap (DeckSpec.Space φ.hom b) (IdSpace b))
    (hF : Set.MapsTo F.map P.B.carrier Q.B.carrier)
    (base : ∀ x, (F.map x).val = (φ x.val.1,x.val.2)) (hp : Realizes m d p F hF) :
    TrackOver φ b S.carrier (along φ d)
      (through (X := X) (Y := Y) p (read (X := X) (Y := Y) m)) := by
  have equiv (g : Pi1 Y b) x :
      F.map ((P.action.act g).map x) = (Q.action.act g).map (F.map x) := by
    rw [P.acts,Q.acts]
    apply Subtype.ext
    rw [base]
    change _ = ((F.map x).val.1,_)
    rw [base]
    rfl
  obtain ⟨R,H,hr,eH⟩ := DeckChains.cellular_factor P.action Q.action (MonoidHom.id _)
    F hF P.cmp Q.cmp equiv
  obtain ⟨_,L,eL⟩ := CapSection.transportPush P.cmp Q.cmp F.map hF equiv
  let J := Homotopy.ofEq (Category.assoc P.cmp.e.hom (continuousPush P.B Q.B F.map hF) Q.cmp.e.inv).symm
  let K := L.trans ((J.trans H).compLeft P.cmp.e.inv)
  have eK (g : Pi1 Y b) i j :
      (leftS P.action g).f i ≫ K.hom i j = K.hom i j ≫ leftC Q.action g j := by
    simp only [K,J,Homotopy.trans_hom,Homotopy.compLeft_hom,Homotopy.ofEq_hom,Pi.zero_apply,
      zero_add,Preadditive.comp_add,Preadditive.add_comp,eL]
    congr 1
    erw [← Category.assoc,P.cmp.backward,Category.assoc,eH]
    rfl
  have eq (i : ℕ) x : p.app i (coord m i x) = coord d i (R.f i x) := by
    rw [hr]; exact hp i x
  have genEq (i : ℕ) (x : DualCells.S (DeckSpec.Space φ.hom b) i) :
      (continuousPush P.B Q.B F.map hF).f i (gen P x) =
        gen Q (SmoothCapTorsion.post (upMap (X := X) (Y := Y) φ.hom b) x) := by
    have h := congrArg (fun j => j.f i (Finsupp.single x (1 : ℤ)))
      (P202Specs.RelativeSingularChains.projection_map
        (P202Specs.SingularChains.chainFunctor ℤ ℤ) (continuousPair P.B Q.B F.map hF))
    change (continuousPush P.B Q.B F.map hF).f i (gen P x) =
      Singular.π (Z b) Q.B.carrier i
        (Finsupp.mapDomain (CapSection.Reversed.post (n := i) (TopCat.ofHom F.map))
          (Finsupp.single x 1)) at h
    rw [Finsupp.mapDomain_single] at h
    have ef : F.map = upMap (X := X) (Y := Y) φ.hom b :=
      ContinuousMap.ext fun z => Subtype.ext (base z)
    exact h.trans (by rw [ef]; rfl)
  have ea (i : ℕ) x : along φ d i x = pushTest P Q d F.map hF i x :=
    congrArg (fun z => coord d i (Q.cmp.e.inv.f i z)) (genEq i x).symm
  let W := backTest P Q d F.map hF R K
  refine ⟨W,⟨?_,?_⟩,?_,?_,?_⟩
  · intro j
    funext x
    simp only [KernelDuality.Faces.component,Pi.add_apply,ea]
    exact congrFun (equationZero P Q m d F.map hF p R eq K x) j
  · intro i j
    funext x
    have h := congrFun (equation P Q m d F.map hF p R eq K x) j
    simp only [Pi.add_apply,testDiff,Finset.sum_apply,Pi.smul_apply] at h
    simp only [KernelDuality.Faces.component,Pi.add_apply,ea]
    exact h
  · intro i j
    exact ⟨fun x hx => congrFun (test_zero P Q d _ x hx) j,
      fun _ _ _ h => congrFun (test_equiv P Q d _ (fun g => eK g i (i+1)) _ _ _ h) j⟩
  · intro i j
    constructor
    · intro x hx
      unfold KernelDuality.Faces.component
      rw [ea,pushTest,test_zero P Q d _ x hx]; rfl
    · intro x y g h
      apply (read_good (X := Y) (Y := Y) d i j).2
      exact fun z => congrArg (upMap (X := X) (Y := Y) φ.hom b) (h z)
  · intro i j
    constructor
    · intro x hx
      change p.app i (mainTest P m i x) j = 0
      rw [mainTest,test_zero P P m _ x hx,map_zero]; rfl
    · intro x y g h
      change p.app i (mainTest P m i y) j = _ * p.app i (mainTest P m i x) j
      rw [mainTest,test_equiv P P m _ (fun z => P.cmp.backward z i) x y g h,map_smul]
      rfl


theorem rowTrack (m : Enumeration P M) (d : Enumeration Q N) (p : Map M N)
    (a : ∀ n, Rows b S n →ₗ[ℤ[Pi1 Y b]] Rows b T n)
    (hp : inducedRows P Q φ.hom a)
    (he : ∀ (n : ℕ) i j, p.app n (Pi.single i 1) j =
      a n (Finsupp.single (m.index n i) 1) (d.index n j)) :
    TrackOver φ b S.carrier (along φ d)
      (relabel p (KernelDuality.Faces.read (X := X) (Y := Y) m)) := by
  obtain ⟨⟨F,hF,base,eq⟩,_⟩ := hp
  exact cellularTrack (φ := φ) m d p F hF base (realizeEntries m d p a F hF eq he)

end ReadComparison

section Naturality
open KernelDuality.Faces DualCells LocalSpec
open P202.Cellular P202Specs.Topology JointTopology.Homotopy DeckSpec
open CategoryTheory
set_option maxHeartbeats 2400000

variable {X Y : TopCat.{0}} [CWStructure Y] [ConnectedSpace Y]
    {φ : X ⟶ Y} {b : Y} {n : ℕ}
    {M N : Chains (Pi1 Y b)} {A B' : Set X}

theorem twoTracks {u u' : Read (DeckSpec.Space φ.hom b) M}
    {v v' : Read (DeckSpec.Space φ.hom b) N}
    (hu : TrackOver φ b A u u') (hv : TrackOver φ b B' v v')
    (h₁ : Comm v) (h₂ : Comm u')
    (w : ZChain (DeckSpec.Space φ.hom b) n)
    (hw : SmoothPDSpec.push (down (X := X) (Y := Y) φ.hom b) n w ∈
      PDSpec.cycles (X := X) B' n) :
    ∃ a, Change (entries w u v) (entries w u' v') a := by
  obtain ⟨J,hJ,gJ,_,gU⟩ := hu
  obtain ⟨K,hK,gK,gV,_⟩ := hv
  have h := front_change w hJ h₁
    (fun i j e x y => stokes (gJ i x) (gV j y) (.inr Set.Subset.rfl) w e hw)
  have r := back_change w hK h₂
    (fun i j e x y => stokes (gU i x) (gK j y) (.inr Set.Subset.rfl) w e hw)
  exact ⟨_,h.trans r⟩

theorem commonTable {m l r : Table n C D} {a b : Table (n+1) C D}
    (h : Change m l a) (k : Change m r b) :
    ∃ t, Change r l t := by
  refine ⟨fun i j e x y => a i j e x y - b i j e x y,?_⟩
  intro i j e x y
  have he := (h i j e x y).symm.trans (k i j e x y)
  simp only [sub_mul,mul_sub,Finset.sum_sub_distrib,smul_sub]
  rw [← sub_eq_iff_eq_add.mpr (sub_eq_iff_eq_add.mpr he)]
  abel

open P202Specs.SingularChains (boundary)
open SmoothPDSpec (push)

theorem boundaryTable {Z : Type} [TopologicalSpace Z]
    (u : Read Z C) (v : Read Z D) (hu : Comm u) (hv : Comm v)
    (w : ZChain Z (n+1)) (p q : ℕ) (e : p+q=n) j k :
    entries (boundary ℤ ℤ (TopCat.of Z) n w) u v p q e j k =
      (-1 : ℤ)^p • (∑ t : Fin (D.r (q+1)), entries w u v p (q+1) (by omega) j t *
        D.d q (Pi.single t 1) k) +
      ∑ t : Fin (C.r (p+1)), DeckSpec.bar (C.d p (Pi.single t 1) j) * entries w u v (p+1) q (by omega) t k := by
  subst n
  unfold entries
  rw [← pair_boundary,← hu,← hv,pair_d_left,pair_d_right,add_comm]

theorem projectedChange (u : Read (IdSpace b) M) (v : Read (IdSpace b) N)
    (hu : Comm u) (hv : Comm v) (R S : Set Y)
    (gu : ∀ i j, Good (X := Y) (Y := Y) (f := ContinuousMap.id Y) (b := b)
      S (KernelDuality.Faces.component (u i) j))
    (gv : ∀ i j, Good (X := Y) (Y := Y) (f := ContinuousMap.id Y) (b := b)
      R (KernelDuality.Faces.component (v i) j))
    (w z : ZChain (IdSpace b) n) (c : ZChain (IdSpace b) (n+1))
    (hc : Singular.π Y R n (push (down (X := Y) (Y := Y) (ContinuousMap.id Y) b) n
      (w-z- (show ZChain (IdSpace b) n from boundary ℤ ℤ (TopCat.of (IdSpace b)) n c))) = 0) :
    Change (entries w u v) (entries z u v) (entries c u v) := by
  intro i j e x y
  let L : ZChain (IdSpace b) n →ₗ[ℤ] RingOf (Pi1 Y b) :=
    Finsupp.llift _ ℤ ℤ _ fun s => DeckSpec.bar (u i (DualCells.front e s) x) *
      v j (DualCells.back e s) y
  have h : L (w-z- (show ZChain (IdSpace b) n from boundary ℤ ℤ (TopCat.of (IdSpace b)) n c)) = 0 :=
    descend (gu i x) (gv j y) (.inr Set.Subset.rfl) e _ hc
  rw [map_sub,map_sub,sub_eq_zero] at h
  have ht (a) : L a = entries a u v i j e x y := rfl
  rw [ht,ht,ht,boundaryTable u v hu hv] at h
  rw [sub_eq_iff_eq_add.mp h]
  abel


def preRead (φ : X ⟶ Y) (b : Y) (u : Read (IdSpace b) M) :
    Read (DeckSpec.Space φ.hom b) M := fun i x =>
  u i (SmoothCapTorsion.post (upMap (X := X) (Y := Y) φ.hom b) x)

theorem naturality (u : Read (IdSpace b) M) (v t : Read (IdSpace b) N)
    (a : Read (DeckSpec.Space φ.hom b) M) (d : Read (DeckSpec.Space φ.hom b) N)
    (hu : Comm u) (hv : Comm v) (ha : Comm a) (hl : Comm (preRead φ b v))
    (fa : TrackOver φ b A (preRead φ b u) a) (fd : TrackOver φ b B' (preRead φ b v) d)
    (R S : Set Y) (gu : ∀ i j, Good (X := Y) (Y := Y) (f := ContinuousMap.id Y) (b := b)
      S (KernelDuality.Faces.component (u i) j))
    (gv : ∀ i j, Good (X := Y) (Y := Y) (f := ContinuousMap.id Y) (b := b)
      R (KernelDuality.Faces.component (v i) j))
    (O : Set Y) (ft : TrackOver (𝟙 Y) b O v t)
    (w : ZChain (DeckSpec.Space φ.hom b) n)
    (z : ZChain (IdSpace b) n) (c : ZChain (IdSpace b) (n+1))
    (hw : push (down (X := X) (Y := Y) φ.hom b) n w ∈ PDSpec.cycles (X := X) B' n)
    (hz : push (down (X := Y) (Y := Y) (ContinuousMap.id Y) b) n z ∈ PDSpec.cycles (X := Y) O n)
    (hc : Singular.π Y R n (push (down (X := Y) (Y := Y) (ContinuousMap.id Y) b) n
      ((show ZChain (IdSpace b) n from push (upMap (X := X) (Y := Y) φ.hom b) n w)-z- (show ZChain (IdSpace b) n from boundary ℤ ℤ (TopCat.of (IdSpace b)) n c))) = 0) :
    ∃ h, Change (entries z u t) (entries w a d) h := by
  obtain ⟨_,h⟩ := twoTracks fa fd hl ha w hw
  obtain ⟨K,hK,gK,_,_⟩ := ft
  have l := projectedChange u v hu hv R S gu gv _ z c hc
  have r := back_change z hK hu
    (fun i j e x y => stokes (gu i x) (gK j y) (.inr Set.Subset.rfl) z e hz)
  have eq : entries (push (upMap (X := X) (Y := Y) φ.hom b) n w) u v =
      entries w (preRead φ b u) (preRead φ b v) := by
    funext i j e x y
    exact pair_map _ w e (KernelDuality.Faces.component (u i) x) (KernelDuality.Faces.component (v j) y)
  rw [eq] at l
  exact commonTable h (l.trans r)


theorem projectedFilling (R : Set Y) (w z : ZChain (IdSpace b) n)
    (x y : TubeTarget.Cy R n)
    (hx : push (down (X := Y) (Y := Y) (ContinuousMap.id Y) b) n w = x.val)
    (hy : push (down (X := Y) (Y := Y) (ContinuousMap.id Y) b) n z = y.val)
    (h : PDSpec.cls x = PDSpec.cls y) :
    ∃ c : ZChain (IdSpace b) (n+1),
      Singular.π Y R n (push (down (X := Y) (Y := Y) (ContinuousMap.id Y) b) n
        (w-z- (show ZChain (IdSpace b) n from boundary ℤ ℤ (TopCat.of (IdSpace b)) n c))) = 0 := by
  obtain ⟨a,ha⟩ := (TubeTarget.cls_eq x y).mp h
  obtain ⟨l,rfl⟩ := (show Function.Surjective (Singular.π Y R (n+1)) from FlagCap.proj_surj R _) a
  obtain ⟨c,hc⟩ := KernelDuality.liftChain (X := Y) (Y := Y) (ContinuousMap.id Y) b l
  let F := down (X := Y) (Y := Y) (ContinuousMap.id Y) b
  change push F (n+1) c = l at hc
  have ed : push F n (boundary ℤ ℤ (TopCat.of (IdSpace b)) n c) =
      boundary ℤ ℤ Y n l := (TubeTarget.abs_d F n c).symm.trans
        (congrArg (fun a => boundary ℤ ℤ Y n a) hc)
  refine ⟨c,?_⟩
  erw [map_sub,map_sub,ed,map_sub,hx,hy,map_sub,TubeTarget.proj_d,ha,sub_self]

end Naturality

section MatrixComparison
open KernelDuality.Faces DualCells
open SmoothCapTorsion (row_apply)
variable {U V X Y Q : Chains G} {n : ℕ}
    {Z W : Type} [TopologicalSpace Z] [TopologicalSpace W]

theorem comparisonTables (s : Seq Q A R) (hq : Stalk Q 0)
    (f : Map X Y) (g : Map C R) (b : Fiber f B) (r : Fiber g D)
    (p : SmoothPDSpec.Dual n X V) (q : SmoothPDSpec.Dual n Y U)
    (lo : ∀ i, i < 0 → Y.r i = 0) (hi : ∀ i, i < 0 → R.r i = 0)
    (w : ZChain Z n) (z : ZChain W n)
    (x : Read Z X) (y : Read W Y) (v : Read Z C) (t : Read W A)
    (hc : KernelDuality.Faces.Simple p (entries w x v)) (ha : KernelDuality.Faces.Simple q (entries z y t))
    (hn : ∃ h, Change (entries z y (relabel s.quot t)) (entries w (relabel f x) (relabel g v)) h)
    (hk : 2 ≤ k) (he : (n : ℤ) = 2*k+1)
    (hd : ∀ i, i ≤ k → Subsingleton (homology D i))
    (hb : ∀ i, i < k → Subsingleton (homology B i)) :
    Triangle B D k (Q.r 0) ∧ Groups B D k (Q.r 0) := by
  obtain ⟨c,tc,ec⟩ := hc
  obtain ⟨a,ta,ea⟩ := ha
  obtain ⟨h,hh⟩ := hn
  refine comparisonCaps s hq f g b r p q a c ta tc ?_ hk he hd hb
  intro u hu
  refine tableHomotopy q lo hi (comp (comp g c) u) (comp s.quot a) ?_ ?_ hh
  · intro i j e l m
    have hrow := KernelDuality.pushedEntries p q f g u c hu w i j (by omega)
      (fun a => x i (front e a)) (fun a => v j (back e a)) (ec i j e) l m
    exact hrow
  · intro i j e l m
    change s.quot.app j (a.app j (Pi.single (q.index i j (by omega) l) 1)) m = _
    rw [row_apply (s.quot.app j)]
    simp only [ea i j e,entries,relabel,KernelDuality.Faces.pair,KernelDuality.Faces.component,Finsupp.sum,Finset.sum_mul,smul_mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ _
    rw [row_apply (s.quot.app j),Finset.mul_sum,Finset.smul_sum]
    simp only [mul_assoc]
end MatrixComparison

section Assembly
open KernelDuality.Faces DualCells
open P202.Cellular P202Specs.Topology JointTopology.Homotopy DeckSpec
open CategoryTheory KTheoryFoundations.EquivariantPrismChainsSpec
open KTheoryFoundations.RelativeObstructionStages
set_option maxHeartbeats 3000000

theorem identityRead {Y : TopCat.{0}} (b : Y) {M : Chains (Pi1 Y b)}
    (u : Read (IdSpace b) M) : preRead (𝟙 Y) b u = u := by
  funext i s
  have h : SmoothCapTorsion.post (upMap (X := Y) (Y := Y) (ContinuousMap.id Y) b) s = s := by
    change (TopCat.toSSet.map (𝟙 (TopCat.of (IdSpace b)))).app _ s = _
    rw [TopCat.toSSet.map_id]
    rfl
  exact congrArg (u i) h

theorem quotientTrack {Y : TopCat.{0}} [cy : CWStructure Y] {b : Y}
    {S T : Subcomplex Y} {ω : TubeModelsSpec.Orient}
    {l : Choices (ContinuousMap.id Y) b S} {r : Choices (ContinuousMap.id Y) b T}
    (c d : CWStructure (IdSpace b))
    {P : @Frame Y _ _ Y _ (ContinuousMap.id Y) b S ω l c}
    {Q : @Frame Y _ _ Y _ (ContinuousMap.id Y) b T ω r d}
    {M N : Chains (Pi1 Y b)}
    (m : CapFrameChangeSpec.Basis (X := Y) (Y := Y) c P M)
    (t : CapFrameChangeSpec.Basis (X := Y) (Y := Y) d Q N) (p : Map M N)
    (hp : TubeModels.Push (targetBook (cwR := c) m) (targetBook (cwR := d) t) id p) :
    TrackOver (𝟙 Y) b S.carrier
      (CapFrameChangeSpec.value (X := Y) (Y := Y) d t)
      (relabel p (CapFrameChangeSpec.value (X := Y) (Y := Y) c m)) := by
  obtain ⟨F,hF,e,he⟩ := hp
  rw [← identityRead (Y := Y) b (M := N) (CapFrameChangeSpec.value (X := Y) (Y := Y) d t)]
  exact @cellularTrack Y Y cy cy (𝟙 Y) b S T ω l r c d P Q M N m t p F hF e he


open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open NormalSpec NormalMapSpec CoreSpec TubeSpec TubeSpec.Conclusion
open HRel.Spec C1_2.Spec
open SmoothPDSpec (push)

theorem comparisonProof : comparison := by
  intro Y ty cy conn finiteY X ξ k m hk hm A Q z hz sep sk P a v iv hq hi g h hg deg
    J ht hbd T
  letI := T.cw
  intro finiteM U S V hu hs hv b ω B D δ σ absMap relMap hd hb
  letI cv := subcomplexCWStructure V
  obtain ⟨R,O,hR,hO,_,_,l₀,r₀,c₀,d₀,P₀,Q₀,e₀,t₀,rows₀,ir₀,he₀,_⟩ := absMap
  obtain ⟨L,N,hL,hN,_,_,l₁,r₁,c₁,d₁,P₁,Q₁,e₁,t₁,rows₁,ir₁,he₁,_⟩ := relMap
  have emptyR : R.carrier = ∅ := hR
  let F := h.comp (inclusion V)
  let φ : TopCat.of V ⟶ TopCat.of Y := TopCat.ofHom F
  let n := 2*k+1
  obtain ⟨x,y,ey,hx,xN,yN,exN,eyN,eN⟩ :=
    CutExteriorClass.projected hk hm A Q z sep sk P a v iv hq hi g h hg deg
      J ht hbd T finiteM U S V hu hs hv L N hL hN
  obtain ⟨w,hw⟩ := KernelDuality.liftChain (X := TopCat.of V) (Y := TopCat.of Y) F b x.val
  obtain ⟨u,hu'⟩ := KernelDuality.liftChain (X := TopCat.of Y) (Y := TopCat.of Y)
    (ContinuousMap.id Y) b y.val
  obtain ⟨Z,K,s,l₂,d₂,Q₂,t₂,st,rk,hquot⟩ :=
    targetQuotient (cwR := d₁) (A := A) (Q := Q) (N := N) t₁ sep hN sk v iv hq
  obtain ⟨C,⟨p⟩⟩ := SmoothPD.Adjoint.dualExists n B.src
  obtain ⟨W,⟨q⟩⟩ := SmoothPD.Adjoint.dualExists n B.dst
  have capV := CapFrameChange.independent (X := TopCat.of V) (Y := TopCat.of Y)
    L n F b R emptyR ω x w hw
    (CutExteriorCap.simple hk hm A Q z hz sep sk P a v iv hq hi g h hg deg
      J ht hbd T finiteM U S V hu hs hv L hL x hx b w hw R emptyR ω)
    l₀ l₁ c₀ c₁ P₀ P₁ e₀ e₁ p
  have capY := CapFrameChange.independent (X := TopCat.of Y) (Y := TopCat.of Y)
    A n (ContinuousMap.id Y) b O hO ω y u hu'
    (by
      intro a₀ a₂ c P' Q' M' C' V' m' t' E'
      exact cover_simple (X := TopCat.of Y) (Y := TopCat.of Y) A n z (ContinuousMap.id Y)
        b hz O A (.inl ⟨hO,rfl⟩) ω a₀ a₂ P' Q' m' t' E' u y ey hu')
    r₀ l₂ d₀ d₂ Q₀ Q₂ t₀ t₂ q
  have fa := @rowTrack (TopCat.of V) (TopCat.of Y) cv cy φ b R O ω l₀ r₀ c₀ d₀
    P₀ Q₀ B.src B.dst e₀ t₀ B.chain rows₀ ir₀ he₀
  have fd := @rowTrack (TopCat.of V) (TopCat.of Y) cv cy φ b L N ω l₁ r₁ c₁ d₁
    P₁ Q₁ D.src D.dst e₁ t₁ D.chain rows₁ ir₁ he₁
  have ft := @quotientTrack (TopCat.of Y) cy b A N ω l₂ r₁ d₂ d₁ Q₂ Q₁
    K D.dst t₂ t₁ s.quot hquot
  have ed := push_lift (X := TopCat.of V) (Y := TopCat.of Y) F b w
  erw [hw] at ed
  obtain ⟨c,hc⟩ := projectedFilling (Y := TopCat.of Y) (b := b) N.carrier
    (push (upMap (X := TopCat.of V) (Y := TopCat.of Y) F b) n w) u xN yN
    (ed.trans exN.symm) (hu'.trans eyN.symm) eN
  let x₀ : Read (DeckSpec.Space F b) B.src :=
    CapFrameChangeSpec.value (X := TopCat.of V) (Y := TopCat.of Y) c₀ e₀
  let x₁ : Read (DeckSpec.Space F b) D.src :=
    CapFrameChangeSpec.value (X := TopCat.of V) (Y := TopCat.of Y) c₁ e₁
  let y₀ : Read (IdSpace b) B.dst :=
    CapFrameChangeSpec.value (X := TopCat.of Y) (Y := TopCat.of Y) d₀ t₀
  let y₁ : Read (IdSpace b) D.dst :=
    CapFrameChangeSpec.value (X := TopCat.of Y) (Y := TopCat.of Y) d₁ t₁
  let y₂ : Read (IdSpace b) K :=
    CapFrameChangeSpec.value (X := TopCat.of Y) (Y := TopCat.of Y) d₂ t₂
  have hx₀ := @read_comm (TopCat.of V) (TopCat.of Y) cv b R ω F l₀ c₀ P₀ B.src e₀
  have hy₀ := @read_comm (TopCat.of Y) (TopCat.of Y) cy b O ω (ContinuousMap.id Y) r₀ d₀ Q₀ B.dst t₀
  have hy₁ := @read_comm (TopCat.of Y) (TopCat.of Y) cy b N ω (ContinuousMap.id Y) r₁ d₁ Q₁ D.dst t₁
  have gy₀ := @read_good (TopCat.of Y) (TopCat.of Y) cy b O ω (ContinuousMap.id Y) r₀ d₀ Q₀ B.dst t₀
  have gy₁ := @read_good (TopCat.of Y) (TopCat.of Y) cy b N ω (ContinuousMap.id Y) r₁ d₁ Q₁ D.dst t₁
  have hpre : Comm (preRead φ b y₁) := by
    intro i j
    funext σ
    exact congrFun (hy₁ i j) (SmoothCapTorsion.post
      (upMap (X := TopCat.of V) (Y := TopCat.of Y) F b) σ)
  have hn := naturality (φ := φ) (b := b) (A := R.carrier) (B' := L.carrier)
    y₀ y₁ (relabel s.quot y₂) (relabel B.chain x₀) (relabel D.chain x₁)
    hy₀ hy₁ (through_comm B.chain hx₀) hpre fa fd N.carrier O.carrier gy₀ gy₁ A.carrier ft
    w u c (by erw [hw]; exact x.property) (by erw [hu']; exact y.property) hc
  rw [← rk]
  exact comparisonTables s st B.chain D.chain B.model D.model p q
    (by letI := d₀; exact t₀.negative) (by letI := d₁; exact t₁.negative)
    w u x₀ y₀ x₁ y₂ capV capY hn (k := k) (by omega) (by dsimp [n]) hd hb

end Assembly
end IndexGeometry.TOP08.ConeSwitch
