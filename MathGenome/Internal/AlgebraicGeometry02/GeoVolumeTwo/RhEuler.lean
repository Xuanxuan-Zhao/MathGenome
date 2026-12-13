import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RhEuler
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RhLength
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RhOpen
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RhLattices

noncomputable section
namespace GeoVolumeTwo.RhEuler
open RH RhAffine RhAffine.Torus RhOpen.Bands Module
attribute [local instance] scalars complexMod RhOpen.Bands.tower
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {M N : ModD} {C : TorusConnection}
abbrev T (M : ModD) := lineAction M E

def lf (M : ModD) : Submodule ℂ M where
  carrier := {x | ∃ U : Submodule ℂ M, FiniteDimensional ℂ U ∧ x ∈ U ∧
    ∀ y ∈ U, T M y ∈ U}
  zero_mem' := ⟨⊥,inferInstance,Submodule.zero_mem _,by simp⟩
  add_mem' := by
    rintro x y ⟨U,hU,hx,u⟩ ⟨V,hV,hy,v⟩
    refine ⟨U ⊔ V,inferInstance,Submodule.mem_sup.mpr ⟨_,hx,_,hy,rfl⟩,?_⟩
    intro w hw
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hw
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨_,u a ha,_,v b hb,rfl⟩
  smul_mem' := by
    rintro c x ⟨U,hU,hx,u⟩
    exact ⟨U,hU,U.smul_mem c hx,u⟩

lemma step {x : M} (μ : ℂ) (h : T M x - μ • x ∈ lf M) : x ∈ lf M := by
  obtain ⟨U,hU,hu,u⟩ := h
  refine ⟨U ⊔ Submodule.span ℂ {x},inferInstance,
    Submodule.mem_sup_right (Submodule.subset_span rfl),?_⟩
  intro y hy
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hb
  rw [map_add,map_smul]
  refine Submodule.add_mem _ (Submodule.mem_sup_left (u _ ha)) (Submodule.smul_mem _ _ ?_)
  exact Submodule.mem_sup.mpr ⟨_,hu,_,Submodule.mem_span_singleton.mpr ⟨μ,rfl⟩,
    sub_add_cancel _ _⟩

lemma torsion_lf (x : M) (n : ℕ) (h : z^n • x = 0) : x ∈ lf M := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero,one_smul] at h
    rw [h]
    exact (lf M).zero_mem
  | succ n ih =>
    apply step (RhLength.weight n)
    apply ih
    rw [smul_sub]
    change z^n • (E • x) - lineAction M (z^n) (RhLength.weight n • x) = 0
    rw [map_smul]
    change z^n • (E • x) - RhLength.weight n • (z^n • x) = 0
    have e := congrArg (fun t : LineD => t • x) (dz_pow n)
    change (partialZ * z^(n+1)) • x = _ at e
    simp only [mul_smul,h,smul_zero,add_smul] at e
    rw [RhLength.weight,neg_smul,sub_neg_eq_add]
    change _ + algebraMap ℂ LineD ((n : ℂ)+1) • (z^n • x) = _
    rw [map_add,map_natCast,map_one,E,← mul_smul,← mul_assoc,← pow_succ,mul_smul]
    simpa only [add_smul] using e.symm

lemma decompose {V : Type} [AddCommGroup V] [Module ℂ V] (g : End ℂ V)
    (U : Submodule ℂ V) [FiniteDimensional ℂ U] (hu : ∀ y ∈ U, g y ∈ U)
    (P : Submodule ℂ V) (hp : ∀ μ y, y ∈ U → y ∈ g.maxGenEigenspace μ → y ∈ P) :
    U ≤ P := by
  let t : End ℂ U := g.restrict hu
  have le : (⊤ : Submodule ℂ U) ≤ P.comap U.subtype := by
    rw [← t.iSup_maxGenEigenspace_eq_top]
    apply iSup_le
    intro μ x hx
    have h := shift_gen t g U.subtype 0 (fun y => by simp; rfl) μ x hx
    rw [Int.cast_zero,add_zero] at h
    exact hp μ _ x.property h
  exact fun x hx => le (show (⟨x,hx⟩ : U) ∈ ⊤ from trivial)

lemma lift_lf {V : Type} [AddCommGroup V] [Module ℂ V] (g : End ℂ V)
    (f : M →ₗ[ℂ] V) (hf : ∀ x, f (T M x) = g (f x))
    (hk : ∀ x, f x = 0 → x ∈ lf M) (x : M)
    (U : Submodule ℂ V) [FiniteDimensional ℂ U] (hx : f x ∈ U)
    (hu : ∀ y ∈ U, g y ∈ U) : x ∈ lf M := by
  have aux (μ : ℂ) (y : M) (hy : f y ∈ g.maxGenEigenspace μ) : y ∈ lf M := by
    obtain ⟨n,hn⟩ := (End.mem_maxGenEigenspace _ _ _).mp hy
    clear hy
    induction n generalizing y with
    | zero => exact hk y (by simpa using hn)
    | succ n ih =>
      apply step μ
      apply ih
      rw [pow_succ,End.mul_apply] at hn
      simpa only [map_sub,map_smul,hf,LinearMap.sub_apply,LinearMap.smul_apply,
        End.one_apply] using hn
  let W := U ⊓ LinearMap.range f
  have hw : ∀ y ∈ W, g y ∈ W := by
    rintro _ ⟨h, y,rfl⟩
    exact ⟨hu _ h,_,hf y⟩
  have le := decompose g W hw ((lf M).map f) (by
    rintro μ _ ⟨_,y,rfl⟩ hy
    exact ⟨y,aux μ y hy,rfl⟩)
  obtain ⟨y,hy,e⟩ := le (show f x ∈ W from ⟨hx,x,rfl⟩)
  simpa using (lf M).add_mem (hk (x-y) (by rw [map_sub,e,sub_self])) hy


def actMap (a : Action M C) : M →ₗ[ℂ] C.V where
  __ := a.r
  map_smul' := a.c

lemma actEuler (a : Action M C) (x : M) :
    actMap a (T M x) = RhLattices.Eu C.toGenericConnection (actMap a x) := by
  change a.r ((z * partialZ) • x) = Z • C.nabla (a.r x)
  rw [mul_smul,a.coord,a.d]

lemma regular_lf (h : Restriction M C) (r : RegularSingular C.toGenericConnection) :
    EulerFinite M := by
  obtain ⟨f,c,u,d,m,k,_⟩ := h
  let a : Action M C := ⟨f,c,u,d,m,k⟩
  let B : RhOpen.Conn := ⟨C,r⟩
  intro x
  have := cyclic_finite B (f x) (m x)
  refine lift_lf (euler B) (actMap a) (actEuler a) ?_ x (cyclic B (f x))
    (Submodule.subset_span ⟨0,by simp; rfl⟩) (cyclic_stable B _)
  intro y hy
  obtain ⟨n,hn⟩ := (k y).mp hy
  exact torsion_lf y n hn

def lin (f : M →ₗ[LineD] N) : M →ₗ[ℂ] N where
  __ := f.toAddMonoidHom
  map_smul' c x := f.map_smul (algebraMap ℂ LineD c) x

lemma lf_map (f : M →ₗ[LineD] N) (x : M) (hx : x ∈ lf M) : f x ∈ lf N := by
  obtain ⟨U,hU,hu,u⟩ := hx
  refine ⟨U.map (lin f),inferInstance,⟨x,hu,rfl⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact ⟨_,u y hy,f.map_smul E y⟩

lemma length_lf (h : RegularFactors M) {X : Type} [AddCommGroup X] [Module LineD X]
    (l : IsFiniteLength LineD X) (i : X →ₗ[LineD] M) (hi : Function.Injective i) :
    EulerFinite (ModuleCat.of LineD X) := by
  induction l with
  | of_subsingleton =>
    intro x
    have e : x = 0 := Subsingleton.elim _ _
    rw [e]
    exact (lf _).zero_mem
  | @of_simple_quotient X _ _ U hs _ ih =>
    let S : ModD := ModuleCat.of LineD (X ⧸ U)
    let e := LinearEquiv.ofInjective i hi
    have fac : SimpleFactor M S :=
      ⟨hs,LinearMap.range i,U.mkQ.comp e.symm.toLinearMap,
        U.mkQ_surjective.comp e.symm.surjective⟩
    have sl : EulerFinite S := by
      rcases h S fac with p|⟨B,b,r⟩
      · intro x
        obtain ⟨n,hn⟩ := p x
        exact torsion_lf x n hn
      exact regular_lf b.1 r
    have sub := ih (i.comp U.subtype) (hi.comp U.subtype_injective)
    let Y : ModD := ModuleCat.of LineD X
    intro x
    obtain ⟨V,hV,hx,v⟩ := sl (U.mkQ x)
    let : Module ℂ S := scalars S
    refine lift_lf (M := Y) (T S) (lin (M := Y) (N := S) U.mkQ)
      (fun y => U.mkQ.map_smul E y) ?_ x V hx v
    intro y hy
    have hy' : y ∈ U := (Submodule.Quotient.mk_eq_zero U).mp hy
    exact lf_map (M := ModuleCat.of LineD U) (N := Y) U.subtype ⟨y,hy'⟩ (sub _)

theorem localFinite : Specs.GeoVolumeTwo.RhEuler.localFinite := by
  rintro M ⟨h,⟨C,c⟩,r⟩
  exact length_lf r (RhLength.length M C h.1 c).2 LinearMap.id Function.injective_id


lemma bound_lf (l : EulerFinite M) (W : Submodule ℂ M) (h : W.FG) :
    ∃ U : Submodule ℂ M, FiniteDimensional ℂ U ∧ W ≤ U ∧ ∀ y ∈ U, T M y ∈ U := by
  induction W,h using Submodule.fg_induction with
  | singleton x =>
    obtain ⟨U,hU,hx,u⟩ := l x
    exact ⟨_,hU,Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx),u⟩
  | sup A B _ _ ha hb =>
    obtain ⟨U,hU,ha,u⟩ := ha
    obtain ⟨V,hV,hb,v⟩ := hb
    refine ⟨U ⊔ V,inferInstance,sup_le_sup ha hb,?_⟩
    intro x hx
    obtain ⟨y,hy,w,hw,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨_,u _ hy,_,v _ hw,rfl⟩

open RhLattices in
lemma lf_regular (h : Restriction M C) (l : EulerFinite M) :
    RegularSingular C.toGenericConnection := by
  obtain ⟨f,c,u,d,m,k,r⟩ := h
  let a : Action M C := ⟨f,c,u,d,m,k⟩
  obtain ⟨n,b,hb,_⟩ := C.bundle
  choose t ht x hx using fun i => RhLength.represent a r (b i)
  obtain ⟨U,hU,inc,stable⟩ := bound_lf l _ (Submodule.fg_span (Set.finite_range x))
  obtain ⟨s,hs⟩ := (Submodule.fg_top U).mp (Module.Finite.fg_top (R := ℂ) (M := U))
  intro e
  let L := Submodule.span (R e 0) (actMap a '' (s : Set M))
  have inside (y : M) (hy : y ∈ U) : actMap a y ∈ L := by
    rw [← hs] at hy
    induction hy using Submodule.span_induction with
    | mem v hv => exact Submodule.subset_span ⟨_,hv,rfl⟩
    | zero => rw [map_zero]; exact L.zero_mem
    | add _ _ _ _ i j => rw [map_add]; exact L.add_mem i j
    | smul c y _ i => rw [map_smul]; exact sm (cMem e 0 c) i
  apply (logExists e _).mpr
  refine ⟨L,⟨Submodule.fg_span (s.finite_toSet.image _),?_⟩,?_⟩
  · apply top_unique
    rw [← hb]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply (Submodule.smul_mem_iff _ (ht i)).mp
    rw [← hx]
    exact Submodule.subset_span (inside _ (inc (Submodule.subset_span (Set.mem_range_self i))))
  · apply stableSpan _ L _ (euReg e _) Submodule.subset_span
    rintro _ ⟨y,hy,rfl⟩
    rw [← actEuler]
    exact inside _ (stable _ (by rw [← hs]; exact Submodule.subset_span hy))

lemma lf_factor (l : EulerFinite M) (s : SimpleFactor M N) : EulerFinite N := by
  obtain ⟨_,U,f,hf⟩ := s
  let Y : ModD := ModuleCat.of LineD U
  let i := lin (M := Y) (N := M) U.subtype
  intro x
  obtain ⟨y,rfl⟩ := hf x
  apply lf_map (M := Y) (N := N) f
  obtain ⟨V,hV,hy,v⟩ := l y.val
  exact lift_lf (M := Y) (T M) i (fun _ => rfl)
    (fun w hw => by rw [show w = 0 from Subtype.ext hw]; exact (lf Y).zero_mem)
    y V hy v

theorem criterion : Specs.GeoVolumeTwo.RhEuler.criterion := by
  intro M C h r
  refine ⟨fun hm => lf_regular r (localFinite _ hm),fun reg => ⟨h,⟨C,r⟩,?_⟩⟩
  intro S s
  obtain ⟨⟨B,b⟩,k⟩ := RhLength.factors M C r S s
  rcases subsingleton_or_nontrivial B.V with ht|ht
  · left
    obtain ⟨f,_,_,_,_,ker,_⟩ := b
    exact fun x => (ker x).mp (Subsingleton.elim _ _)
  exact Or.inr ⟨B,(k B b ht).1,lf_regular b (lf_factor (regular_lf r reg) s)⟩


abbrev upZ (M : ModD) := lineAction M z
abbrev downD (M : ModD) := lineAction M partialZ

lemma up_down (x : M) : upZ M (downD M x) = T M x := (mul_smul z partialZ x).symm
lemma down_up (x : M) : downD M (upZ M x) = T M x + x := by
  change partialZ • (z • x) = E • x + x
  rw [← mul_smul,dz,add_smul,one_smul,E]

lemma up_comm (x : M) : T M (upZ M x) = upZ M (T M x) + ((1 : ℤ) : ℂ) • upZ M x := by
  rw [← up_down,down_up,map_add,Int.cast_one,one_smul]

lemma down_comm (x : M) :
    T M (downD M x) = downD M (T M x) + ((-1 : ℤ) : ℂ) • downD M x := by
  rw [Int.cast_neg,Int.cast_one,neg_smul,one_smul,← up_down (x := x),down_up]
  abel

def others (M : ModD) (μ : ℂ) := ⨆ ν ≠ μ, weightSpace M ν

def BoundedWeights (P : Submodule ℂ M) : Prop :=
  ∃ s : Finset ℂ, ∀ μ : ℂ, ∃ U : Submodule ℂ M, FiniteDimensional ℂ U ∧
    U ≤ weightSpace M μ ∧ P ≤ U ⊔ others M μ ∧
    (U ≠ ⊥ → ∃ α ∈ s, ∃ k : ℤ, μ = α + k)

lemma combine {P Q : Submodule ℂ M} (p : BoundedWeights P) (q : BoundedWeights Q) :
    BoundedWeights (P ⊔ Q) := by
  classical
  obtain ⟨s,p⟩ := p
  obtain ⟨t,q⟩ := q
  refine ⟨s ∪ t,fun μ => ?_⟩
  obtain ⟨U,hU,u,a,b⟩ := p μ
  obtain ⟨V,hV,v,c,d⟩ := q μ
  refine ⟨U ⊔ V,inferInstance,sup_le u v,sup_le
    (a.trans (sup_le_sup_right le_sup_left _))
    (c.trans (sup_le_sup_right le_sup_right _)),?_⟩
  intro h
  by_cases e : U = ⊥
  · obtain ⟨α,hα,k,hk⟩ := d (fun f => h (by simp [e,f]))
    exact ⟨α,Finset.mem_union_right _ hα,k,hk⟩
  obtain ⟨α,hα,k,hk⟩ := b e
  exact ⟨α,Finset.mem_union_left _ hα,k,hk⟩

def ray (f : End ℂ M) (U : Submodule ℂ M) := ⨆ n : ℕ, U.map (f ^ n)

lemma ray_bound (f : End ℂ M) (k : ℤ) (hk : k ≠ 0)
    (h : ∀ x, T M (f x) = f (T M x) + (k : ℂ) • f x)
    (α : ℂ) (U : Submodule ℂ M) [FiniteDimensional ℂ U] (u : U ≤ weightSpace M α) :
    BoundedWeights (ray f U) := by
  let w (n : ℕ) := α + ((n : ℤ) * k : ℤ)
  have mem (n : ℕ) : U.map (f^n) ≤ weightSpace M (w n) := by
    rintro _ ⟨x,hx,rfl⟩
    induction n with
    | zero => simpa [w] using u hx
    | succ n ih =>
      rw [pow_succ',End.mul_apply,show w (n+1) = w n + k by simp [w,add_mul,add_assoc]]
      exact shift_gen _ _ f k h _ _ ih
  have wi : Function.Injective w := by
    intro i j e
    have he := add_left_cancel (show α + ((i : ℤ) * k : ℤ) = α + ((j : ℤ) * k : ℤ) from e)
    exact_mod_cast mul_right_cancel₀ hk (Int.cast_injective (α := ℂ) he)
  refine ⟨{α},fun μ => ?_⟩
  have other (n : ℕ) (hn : w n ≠ μ) : U.map (f^n) ≤ others M μ :=
    (mem n).trans (le_iSup₂_of_le (w n) hn le_rfl)
  by_cases e : ∃ n, w n = μ
  · obtain ⟨n,rfl⟩ := e
    refine ⟨_,inferInstanceAs (FiniteDimensional ℂ (U.map (f^n))),mem n,
      iSup_le fun j => ?_,fun _ => ⟨α,by simp,(n : ℤ)*k,rfl⟩⟩
    by_cases ej : j = n
    · subst j; exact le_sup_left
    exact (other j (wi.ne ej)).trans le_sup_right
  exact ⟨⊥,inferInstance,bot_le,iSup_le fun n =>
    (other n (fun h => e ⟨n,h⟩)).trans le_sup_right,fun h => (h rfl).elim⟩

lemma start_ray (f : End ℂ M) (U : Submodule ℂ M) : U ≤ ray f U := by
  exact le_iSup_of_le 0 (fun x hx => ⟨x,hx,by simp⟩)

lemma ray_forward (f : End ℂ M) (U : Submodule ℂ M) :
    ∀ x ∈ ray f U, f x ∈ ray f U := by
  suffices ray f U ≤ (ray f U).comap f from fun _ h => this h
  apply iSup_le
  rintro n _ ⟨x,hx,rfl⟩
  exact (le_iSup (fun j : ℕ => U.map (f^j)) (n+1))
    ⟨x,hx,by rw [pow_succ',End.mul_apply]⟩

lemma ray_back (f g : End ℂ M) (U : Submodule ℂ M)
    (stable : ∀ x ∈ U, T M x ∈ U) (k c : ℂ)
    (h : ∀ x, T M (f x) = f (T M x) + k • f x)
    (e : ∀ x, g (f x) = T M x + c • x) :
    ∀ x ∈ ray f U, g x ∈ ray f U ⊔ ray g U := by
  have st (n : ℕ) (x : M) (hx : x ∈ U) : T M ((f^n) x) ∈ ray f U := by
    induction n with
    | zero => rw [pow_zero,End.one_apply]; exact start_ray f U (stable _ hx)
    | succ n ih =>
      rw [pow_succ',End.mul_apply,h]
      exact Submodule.add_mem _ (ray_forward f U _ ih)
        (Submodule.smul_mem _ _ (ray_forward f U _
          ((le_iSup (fun j : ℕ => U.map (f^j)) n) ⟨x,hx,rfl⟩)))
  suffices ray f U ≤ (ray f U ⊔ ray g U).comap g from fun _ h => this h
  apply iSup_le
  rintro n _ ⟨x,hx,rfl⟩
  change g ((f^n) x) ∈ ray f U ⊔ ray g U
  cases n with
  | zero =>
    rw [pow_zero,End.one_apply]
    exact Submodule.mem_sup_right (ray_forward g U _ (start_ray g U hx))
  | succ n =>
    rw [pow_succ',End.mul_apply,e]
    exact Submodule.mem_sup_left (Submodule.add_mem _ (st n x hx)
      (Submodule.smul_mem _ _ ((le_iSup (fun j : ℕ => U.map (f^j)) n) ⟨x,hx,rfl⟩)))


attribute [local instance] RhAffine.tower

lemma closed (P : Submodule ℂ M) (a : ∀ x ∈ P, upZ M x ∈ P)
    (b : ∀ x ∈ P, downD M x ∈ P) (t : LineD) : ∀ x ∈ P, t • x ∈ P := by
  obtain ⟨w,rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (Differential.WeylRel 1) t
  induction w using FreeAlgebra.induction with
  | grade0 c => intro x hx; rw [AlgHom.commutes]; exact P.smul_mem c hx
  | grade1 i =>
    intro x hx
    cases i with
    | inl j => rw [Subsingleton.elim j 0]; exact a x hx
    | inr j => rw [Subsingleton.elim j 0]; exact b x hx
  | mul s t hs ht =>
    intro x hx
    rw [map_mul,mul_smul]
    exact hs _ (ht x hx)
  | add s t hs ht =>
    intro x hx
    rw [map_add,add_smul]
    exact P.add_mem (hs x hx) (ht x hx)

def Good (U : Submodule LineD M) : Prop := BoundedWeights (U.restrictScalars ℂ)

lemma good_sup {U V : Submodule LineD M} (u : Good U) (v : Good V) : Good (U ⊔ V) := by
  unfold Good
  rw [Submodule.restrictScalars_sup]
  exact combine u v

lemma good_mono {U V : Submodule LineD M} (u : Good U) (h : V ≤ U) : Good V := by
  obtain ⟨s,p⟩ := u
  refine ⟨s,fun μ => ?_⟩
  obtain ⟨W,w,i,j,k⟩ := p μ
  exact ⟨W,w,i,(show V.restrictScalars ℂ ≤ U.restrictScalars ℂ from h).trans j,k⟩

lemma good_weight (α : ℂ) (U : Submodule ℂ M) [FiniteDimensional ℂ U]
    (u : U ≤ weightSpace M α) (st : ∀ y ∈ U, T M y ∈ U) (x : M) (hx : x ∈ U) :
    Good (Submodule.span LineD {x}) := by
  let P := ray (upZ M) U ⊔ ray (downD M) U
  have b : BoundedWeights P := combine
    (ray_bound _ 1 one_ne_zero up_comm α U u)
    (ray_bound _ (-1) (by decide) down_comm α U u)
  have a : ∀ y ∈ P, upZ M y ∈ P := by
    intro y hy
    obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add]
    refine P.add_mem (Submodule.mem_sup_left (ray_forward _ _ v hv)) ?_
    rw [show P = ray (downD M) U ⊔ ray (upZ M) U from sup_comm ..]
    exact ray_back _ _ U st _ 0 down_comm (fun y => by simp [up_down]) w hw
  have d : ∀ y ∈ P, downD M y ∈ P := by
    intro y hy
    obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add]
    exact P.add_mem (ray_back _ _ U st _ 1 up_comm (fun y => by simp [down_up]) v hv)
      (Submodule.mem_sup_right (ray_forward _ _ w hw))
  let Q : Submodule LineD M := {
    carrier := P
    zero_mem' := P.zero_mem
    add_mem' := P.add_mem
    smul_mem' := closed P a d }
  exact good_mono (U := Q) b ((Submodule.span_singleton_le_iff_mem ..).mpr
    (show x ∈ P from Submodule.mem_sup_left (start_ray _ U hx)))

def goodVectors (M : ModD) : Submodule ℂ M where
  carrier := {x | Good (Submodule.span LineD {x})}
  zero_mem' := by
    change Good (Submodule.span LineD {(0 : M)})
    rw [Submodule.span_singleton_eq_bot.mpr rfl]
    exact ⟨∅,fun _ => ⟨⊥,inferInstance,bot_le,by simp,fun h => (h rfl).elim⟩⟩
  add_mem' := by
    intro x y hx hy
    apply good_mono (good_sup (U := Submodule.span LineD {x}) (V := Submodule.span LineD {y}) hx hy)
    exact (Submodule.span_singleton_le_iff_mem ..).mpr
      (Submodule.mem_sup.mpr ⟨_,Submodule.subset_span rfl,_,Submodule.subset_span rfl,rfl⟩)
  smul_mem' := by
    intro c x hx
    apply good_mono (U := Submodule.span LineD {x}) hx
    exact (Submodule.span_singleton_le_iff_mem ..).mpr
      (Submodule.smul_mem _ (algebraMap ℂ LineD c) (Submodule.subset_span rfl))

lemma good_fg (l : EulerFinite M) (N : Submodule LineD M) (n : N.FG) : Good N := by
  induction N,n using Submodule.fg_induction with
  | sup _ _ _ _ a b => exact good_sup a b
  | singleton x =>
    obtain ⟨U,hU,hx,u⟩ := l x
    change x ∈ goodVectors M
    refine decompose (T M) U u _ ?_ hx
    intro μ y hy h
    exact good_weight μ (U ⊓ weightSpace M μ) inf_le_right
      (fun v hv => ⟨u _ hv.1,End.mapsTo_maxGenEigenspace_of_comm
        (Commute.refl (T M)) μ hv.2⟩) y ⟨hy,h⟩

theorem weights : Specs.GeoVolumeTwo.RhEuler.weights := by
  intro M hm
  have : Module.Finite LineD M := hm.1.1
  obtain ⟨s,p⟩ := good_fg (localFinite M hm) ⊤ Module.Finite.fg_top
  have eq (μ : ℂ) (U : Submodule ℂ M) (u : U ≤ weightSpace M μ)
      (h : (⊤ : Submodule LineD M).restrictScalars ℂ ≤ U ⊔ others M μ) :
      weightSpace M μ = U := by
    refine le_antisymm ?_ u
    intro x hx
    obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp (h (show x ∈
      (⊤ : Submodule LineD M).restrictScalars ℂ from trivial))
    have d : Disjoint (weightSpace M μ) (others M μ) := by
      apply Disjoint.mono_left (show weightSpace M μ ≤
        ⨆ t ∈ ({μ} : Set ℂ), weightSpace M t from le_iSup₂_of_le μ rfl le_rfl)
      exact (T M).independent_maxGenEigenspace.disjoint_biSup_biSup
        (show Disjoint ({μ} : Set ℂ) {t | t ≠ μ} from Set.disjoint_left.mpr fun _ a b => b a)
    have hw' : w ∈ weightSpace M μ := by
      simpa using (weightSpace M μ).sub_mem hx (u hv)
    rw [Submodule.disjoint_def.mp d w hw' hw,add_zero]
    exact hv
  constructor
  · intro μ
    obtain ⟨U,fin,u,h,_⟩ := p μ
    rw [eq μ U u h]
    exact fin
  refine ⟨s,fun μ hμ => ?_⟩
  obtain ⟨U,_,u,h,k⟩ := p μ
  rw [eq μ U u h] at hμ
  exact k hμ


lemma separate_weight {μ ν : ℂ} (hne : μ ≠ ν) (x : M) (hx : x ∈ weightSpace M μ)
    (he : T M x = ν • x) : x = 0 := by
  apply Submodule.disjoint_def.mp ((T M).disjoint_genEigenspace hne ⊤ ⊤) x hx
  exact (End.mem_maxGenEigenspace _ _ _).mpr ⟨1,by simp [he]⟩

theorem adjacent : Specs.GeoVolumeTwo.RhEuler.adjacent := by
  intro M hm μ hμ
  refine ⟨?_,?_,?_⟩
  · intro x hx
    simpa using shift_gen (T M) (T M) (upZ M) 1 up_comm μ x hx
  · intro x hx y hy e
    have h : upZ M (x-y) = 0 := by rw [map_sub,sub_eq_zero]; exact e
    have m := down_up (x-y)
    rw [h,map_zero] at m
    apply sub_eq_zero.mp
    apply separate_weight hμ _ ((weightSpace M μ).sub_mem hx hy)
    rw [neg_smul,one_smul]
    exact eq_neg_of_add_eq_zero_left m.symm
  · intro x hx
    let W := weightSpace M (μ+1)
    have : FiniteDimensional ℂ W := (weights M hm).1 _
    let g : End ℂ W := (T M).restrict (p := W) (fun _ h =>
      End.mapsTo_maxGenEigenspace_of_comm (Commute.refl (T M)) _ h)
    have inj : Function.Injective g := by
      intro a b hab
      have h : g (a-b) = 0 := by rw [map_sub,hab,sub_self]
      apply sub_eq_zero.mp
      apply Subtype.ext
      apply separate_weight (show μ+1 ≠ 0 from fun e => hμ (eq_neg_of_add_eq_zero_left e))
        _ (a-b).property
      rw [zero_smul]
      exact congrArg Subtype.val h
    obtain ⟨y,hy⟩ := LinearMap.surjective_of_injective inj ⟨x,hx⟩
    refine ⟨downD M y.val,?_,?_⟩
    · have k := shift_gen (T M) (T M) (downD M) (-1) down_comm (μ+1) y.val y.property
      simpa using k
    · change upZ M (downD M y.val) = x
      rw [up_down]
      exact congrArg Subtype.val hy

end GeoVolumeTwo.RhEuler

