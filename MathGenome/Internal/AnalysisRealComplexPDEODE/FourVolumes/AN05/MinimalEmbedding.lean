import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.MinimalEmbedding
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.SpaceCharts
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C01_IMPLICIT

noncomputable section
open TopologicalSpace TopCat.Presheaf Filter Topology CategoryTheory
universe u
namespace FourVolumes.AN05.Minimal
open SpaceCharts
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false
variable {X : TopCat.{u}} {A : ComplexSpace X} {x : X} {m n : ℕ}

lemma scalar_eq (A : ComplexSpace X) (x : X) (U : Opens X) (hx : x ∈ U) (c : ℂ) :
    scalar A x c = germ A.ring.obj U x hx (A.scalar U c) := by
  rw [← A.natural (homOfLE (show U ≤ ⊤ from le_top)) c, germ_res_apply]
  rfl

lemma finite_dimension (A : ComplexSpace X) (x : X) : ∃ d, Dimension A x d := by
  classical
  obtain ⟨n,e,h⟩ := A.cover x
  let y : e.domain := ⟨x,h⟩
  let p := (e.proj y).comp (translateGerm 0 (e.coord y))
  let s := fun i => p (coordinateGerm i)
  obtain ⟨_,v,_,hv,hc,hu,hk⟩ := chartAlgebra e y
  have hs (i) : ¬ IsUnit (s i) := by
    apply (hu _).mp
    change v (e.proj y _) = 0
    rw [hv,value_translate]
    rfl
  have H : Spans A x s := by
    refine ⟨hs,fun t ht => ?_⟩
    have ht' : t ∈ Ideal.span (Set.range s) := hk ▸ (show t ∈ RingHom.ker v from (hu t).mpr ht)
    obtain ⟨r,hr⟩ := Ideal.mem_span_range_iff_exists_fun.mp ht'
    refine ⟨fun i => v (r i),n,fun i => r i - scalar A x (v (r i)),s,?_,hs,?_⟩
    · intro i
      apply (hu _).mp
      rw [map_sub,scalar_eq A x e.domain h,hc,sub_self]
    · simp only [sub_mul,Finset.sum_sub_distrib,hr]
  have ex : ∃ k : ℕ, ∃ t : Fin k → St A x, Spans A x t := ⟨n,s,H⟩
  exact ⟨Nat.find ex,Nat.find_spec ex,fun _ ha => Nat.find_min' ex ha⟩

lemma minimal_of_tuple (H : Expected.tuple.{u}) : Expected.minimal.{u} := by
  intro X A x
  obtain ⟨d,hd⟩ := finite_dimension A x
  obtain ⟨s,hs⟩ := hd.1
  obtain ⟨e,h,_⟩ := H A x s 0 (by simpa using hs)
  exact ⟨d,hd,e,h⟩

variable {a : Cn n}
def D {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (a : Cn n) (f : Cn n → E) :=
  ∀ᶠ z in 𝓝 a, DifferentiableAt ℂ f z

lemma D.atPt {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : Cn n → E}
    (h : D a f) : DifferentiableAt ℂ f a := h.self_of_nhds

lemma D.comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : Cn m → E}
    {g : Cn n → Cn m} (hf : D (g a) f) (hg : D a g) : D a (f ∘ g) := by
  filter_upwards [hg,hg.atPt.continuousAt.eventually hf] with z h k
  exact k.comp z h

lemma D.ofHolo {V : Set (Cn n)} {f : Cn n → ℂ} (o : IsOpen V) (ha : a ∈ V)
    (h : HolomorphicOn f V) : D a f := by
  filter_upwards [o.mem_nhds ha] with z hz
  exact (powerDifferentiable h).differentiableAt (o.mem_nhds hz)

def rg (f : Cn n → ℂ) (h : D a f) : germRing a :=
  ⟨f,f,by
    obtain ⟨V,hv,o,k⟩ := mem_nhds_iff.mp h
    exact ⟨V,o,k,(holomorphicIff o).mpr fun z hz =>
      (show DifferentiableAt ℂ f z from hv hz).differentiableWithinAt⟩,rfl⟩

lemma rep (g : germRing a) : ∃ f, ∃ h : D a f, rg f h = g := by
  obtain ⟨_,f,⟨V,o,h,H⟩,rfl⟩ := g
  exact ⟨f,D.ofHolo o h H,rfl⟩

lemma lift_zero (e : AnalyticChart A.toLocalComplexSheaf n) (y : e.domain)
    (t : St A y.val) (ht : ¬ IsUnit t) :
    ∃ f, ∃ h : D (e.coord y) f, f (e.coord y) = 0 ∧ e.proj y (rg f h) = t := by
  obtain ⟨g,rfl⟩ := e.onto y t
  obtain ⟨f,h,rfl⟩ := rep g
  obtain ⟨_,v,_,hv,_,hu,_⟩ := chartAlgebra e y
  exact ⟨f,h,(hv _).symm.trans ((hu _).mpr ht),rfl⟩

lemma lift_square (e : AnalyticChart A.toLocalComplexSheaf n) (y : e.domain)
    (t : St A y.val) (ht : Square A y.val t) :
    ∃ f, ∃ h : D (e.coord y) f, f (e.coord y) = 0 ∧
      HasFDerivAt f (0 : Cn n →L[ℂ] ℂ) (e.coord y) ∧ e.proj y (rg f h) = t := by
  obtain ⟨k,p,q,hp,hq,rfl⟩ := ht
  choose P dP zP eP using fun i => lift_zero e y (p i) (hp i)
  choose Q dQ zQ eQ using fun i => lift_zero e y (q i) (hq i)
  let f := fun z => ∑ i, P i z * Q i z
  have df : D (e.coord y) f := by
    filter_upwards [eventually_all.mpr dP,eventually_all.mpr dQ] with z hp hq
    exact DifferentiableAt.fun_sum fun i _ => (hp i).mul (hq i)
  refine ⟨f,df,by simp [f,zP],?_,?_⟩
  · have H (i : Fin k) : HasFDerivAt (fun z => P i z * Q i z)
        (0 : Cn n →L[ℂ] ℂ) (e.coord y) := by
      convert (dP i).atPt.hasFDerivAt.mul (dQ i).atPt.hasFDerivAt using 1
      ext z
      simp [zP,zQ]
    simpa [f] using HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => H i)
  · have he : rg f df = ∑ i, rg (P i) (dP i) * rg (Q i) (dQ i) := by
      apply Subtype.ext
      change _ = (germRing _).subtype _
      rw [map_sum]
      change Germ.coeRingHom (𝓝 (e.coord y)) f = _
      have ef : f = ∑ i, P i * Q i := by ext z; simp [f]
      rw [ef,map_sum]
      rfl
    rw [he,map_sum]
    simp only [map_mul,eP,eQ]

lemma D.pi {f : Cn n → Cn m} (h : ∀ i, D a (fun z => f z i)) : D a f := by
  filter_upwards [eventually_all.mpr h] with z hz
  exact differentiableAt_pi.mpr hz

lemma D.eval {f : Cn n → Cn m} (h : D a f) (i : Fin m) : D a (fun z => f z i) := by
  filter_upwards [h] with z hz
  exact differentiableAt_pi.mp hz i

lemma sub_inverse {P : Cn n → Cn n} (dP : D a P) (zP : P a = 0)
    (hP : ∀ i, HasFDerivAt (fun z => P z i) (0 : Cn n →L[ℂ] ℂ) a) :
    ∃ g : Cn n → Cn n, D a g ∧ ∀ᶠ z in 𝓝 a, g (z - P z) = z := by
  let f := fun z => z - P z
  have df : D a f := by
    filter_upwards [dP] with z hz
    exact (differentiableAt_id.sub hz)
  have H : HasFDerivAt P (0 : Cn n →L[ℂ] Cn n) a := by
    convert hasFDerivAt_pi.mpr hP using 1
    ext z i
    rfl
  have hf : fderiv ℂ f a = ContinuousLinearMap.id ℂ (Cn n) := by
    change fderiv ℂ (id - P) a = _
    simp only [((hasFDerivAt_id a).sub H).fderiv,sub_zero]
  obtain ⟨V,hv,o,k⟩ := mem_nhds_iff.mp df
  have h : HolomorphicMapOn f V := (holomorphicMapIff o).mpr
    fun z hz => (show DifferentiableAt ℂ f z from hv hz).differentiableWithinAt
  obtain ⟨U,W,g,hu,_,hw,ho,hg,_,_,hl,_⟩ := holomorphicInverse h k (by rw [hf]; exact Function.bijective_id)
  have e : f a = a := by simp [f,zP]
  rw [e] at hw
  exact ⟨g,D.pi fun i => D.ofHolo hg.1 hw (hg.2 i),
    (ho.1.eventually_mem hu).mono fun z hz => hl hz⟩

open GermSeries in
lemma factor_zero (f : Cn n → ℂ) (h : D 0 f) (i : Fin n)
    (H : ∀ᶠ z in 𝓝 (0 : Cn n), z i = 0 → f z = 0) :
    ∃ g : Cn n → ℂ, D 0 g ∧ ∀ᶠ z in 𝓝 (0 : Cn n), f z = g z * z i := by
  let u := rg f h
  obtain ⟨v,hv⟩ := divide u i
  let w := u - v * coordinateGerm i
  have hw (α : MultiIndex n) (hα : α i ≠ 0) : coeff n w α = 0 := by
    have l := (step_le (i := i) (α := α)).mpr (Nat.pos_of_ne_zero hα)
    simp only [w,map_sub,Pi.sub_apply,coeff_mul,if_pos l,hv,show α - step i + step i = α by ext j; exact Nat.sub_add_cancel (l j),sub_self]
  obtain ⟨g,dg,eg⟩ := rep v
  obtain ⟨r,er,hr⟩ := GermSeries.rep w
  have eq : r =ᶠ[𝓝 0] fun z => f z - g z * z i := by
    apply Germ.coe_eq.mp
    rw [er]
    unfold w
    rw [← eg]
    rfl
  let p := fun z : Cn n => Function.update z i (0 : ℂ)
  have hp : Tendsto p (𝓝 0) (𝓝 0) := by
    have hc : Continuous p := continuous_pi fun j => by
      by_cases e : j = i
      · subst j; simp [p]; exact continuous_const
      · simp [p,Function.update_of_ne e,continuous_apply]
    simpa [p] using hc.tendsto 0
  refine ⟨g,dg,?_⟩
  filter_upwards [hr,eq,hp.eventually hr,hp.eventually eq,hp.eventually H] with z hz ez hpz epz Hz
  have E : r z = r (p z) := hz.unique (hpz.congr_fun fun α => by
    by_cases e : α i = 0
    · congr 1
      apply Finset.prod_congr rfl
      intro j _
      by_cases b : j = i
      · subst j; simp [e]
      · simp [p,Function.update_of_ne b]
    · simp [hw α e])
  have pi : p z i = 0 := by simp [p]
  exact sub_eq_zero.mp (ez.symm.trans (E.trans (by rw [epz,Hz pi,pi,mul_zero,sub_zero])))

lemma D.sub {f g : Cn n → ℂ} (h : D a f) (k : D a g) : D a (f - g) := by
  filter_upwards [h,k] with z h k
  exact h.sub k

lemma D.compAt {f : Cn m → ℂ} {g : Cn n → Cn m} {b : Cn m} (hf : D b f)
    (hg : D a g) (e : g a = b) : D a (f ∘ g) := D.comp (e.symm ▸ hf) hg

lemma diff_factor {F G : Cn n → Cn m} (dF : D a F) (dG : D a G) (e : G a = F a)
    (i : Fin m) (h : ∀ z j, j ≠ i → G z j = F z j)
    {f : Cn m → ℂ} (df : D (F a) f) :
    ∃ g : Cn n → ℂ, D a g ∧ ∀ᶠ z in 𝓝 a, f (G z) - f (F z) = g z * (G z i - F z i) := by
  let P : Cn (m+1) → Cn m := fun w j => w j.succ + F a j
  let Q : Cn (m+1) → Cn m := fun w j => P w j + if j = i then w 0 else 0
  have dp : D 0 P := D.pi fun j => Eventually.of_forall fun z => by unfold P; fun_prop
  have dq : D 0 Q := D.pi fun j => by
    by_cases b : j = i
    · filter_upwards [dp.eval j] with z hz
      simp only [Q,if_pos b]
      exact hz.add (differentiableAt_apply _ _)
    · simpa [Q,b] using dp.eval j
  have p0 : P 0 = F a := by ext j; simp [P]
  have q0 : Q 0 = F a := by ext j; simp [Q,p0]
  obtain ⟨r,dr,hr⟩ := factor_zero _ ((df.compAt dq q0).sub (df.compAt dp p0)) 0
    (Eventually.of_forall fun z hz => by
      have b : Q z = P z := by ext j; simp [Q,hz]
      simp [b])
  let T : Cn n → Cn (m+1) := fun z => Fin.cons (G z i - F z i) (F z - F a)
  have dt : D a T := by
    apply D.pi
    intro j
    cases j using Fin.cases with
    | zero => simp only [T,Fin.cons_zero]; exact (dG.eval i).sub (dF.eval i)
    | succ j =>
      filter_upwards [dF.eval j] with z hz
      simp only [T,Fin.cons_succ,Pi.sub_apply]
      exact hz.sub_const _
  have t0 : T a = 0 := by
    ext j
    cases j using Fin.cases <;> simp [T,e]
  refine ⟨r ∘ T,dr.compAt dt t0,?_⟩
  have ht : Tendsto T (𝓝 a) (𝓝 0) := t0 ▸ dt.atPt.continuousAt
  filter_upwards [ht.eventually hr] with z hz
  have p : P (T z) = F z := by ext j; simp [P,T]
  have q : Q (T z) = G z := by
    ext j
    by_cases b : j = i
    · subst j; simp [Q,p,T]
    · simp [Q,p,b,h z j b]
  simpa only [Pi.sub_apply,Function.comp_apply,p,q,show T z 0 = G z i - F z i from Fin.cons_zero _ _] using hz

variable {R : Type*} [Ring R]
lemma comp_eq (p : germRing a →+* R) {F G : Cn n → Cn m} (dF : D a F) (dG : D a G)
    (e : G a = F a) (h : ∀ i, p (rg _ (dG.eval i)) = p (rg _ (dF.eval i)))
    {f : Cn m → ℂ} (df : D (F a) f) :
    p (rg _ (df.compAt dG e)) = p (rg _ (df.comp dF)) := by
  suffices ∀ s : Finset (Fin m), (∀ z j, j ∉ s → G z j = F z j) →
      p (rg _ (df.compAt dG e)) = p (rg _ (df.comp dF)) from
    this Finset.univ (by simp)
  intro s
  induction s using Finset.induction_on generalizing G with
  | empty =>
    intro H
    have b : G = F := by ext z j; exact H z j (by simp)
    subst G
    rfl
  | @insert i s hi ih =>
    intro H
    let M := fun z j => if j = i then F z j else G z j
    have dm : D a M := D.pi fun j => by
      by_cases b : j = i
      · simpa [M,b] using dF.eval i
      · simpa [M,b] using dG.eval j
    have em : M a = F a := by ext j; simp [M,e]
    have hm (j) : p (rg _ (dm.eval j)) = p (rg _ (dF.eval j)) := by
      by_cases b : j = i
      · congr 1; apply Subtype.ext; exact Germ.coe_eq.mpr (Eventually.of_forall fun z => if_pos b)
      · refine Eq.trans ?_ (h j)
        congr 1; apply Subtype.ext; exact Germ.coe_eq.mpr (Eventually.of_forall fun z => if_neg b)
    refine Eq.trans ?_ (ih dm em hm (by
      intro z j hj
      by_cases b : j = i
      · exact if_pos b
      · exact (if_neg b).trans (H z j (by simp [b,hj]))))
    obtain ⟨g,dg,hg⟩ := diff_factor dm dG (e.trans em.symm) i
      (fun z j b => (if_neg b).symm) (f := f) (em.symm ▸ df)
    have E : rg _ (df.compAt dG e) - rg _ (df.compAt dm em) =
        rg g dg * (rg _ (dG.eval i) - rg _ (dm.eval i)) := Subtype.ext (Germ.coe_eq.mpr hg)
    rw [← sub_eq_zero,← map_sub,E,map_mul,map_sub,h,hm,sub_self,mul_zero]

def pull {b : Cn m} {F : Cn n → Cn m} (dF : D a F) (e : F a = b) :
    germRing b →+* germRing a where
  toFun u := ⟨u.val.compTendsto F (e ▸ dF.atPt.continuousAt), by
    obtain ⟨f,h,rfl⟩ := rep u
    exact (rg _ (h.compAt dF e)).property⟩
  map_one' := Subtype.ext rfl
  map_zero' := Subtype.ext rfl
  map_mul' := by
    rintro ⟨_,f,_,rfl⟩ ⟨_,g,_,rfl⟩
    exact Subtype.ext rfl
  map_add' := by
    rintro ⟨_,f,_,rfl⟩ ⟨_,g,_,rfl⟩
    exact Subtype.ext rfl

lemma pull_rg {b : Cn m} {F : Cn n → Cn m} (dF : D a F) (e : F a = b)
    {f : Cn m → ℂ} (h : D b f) : pull dF e (rg f h) = rg _ (h.compAt dF e) := rfl

lemma transport {F : Cn n → Cn m} {G : Cn m → Cn n} (dF : D a F)
    (dG : D (F a) G) (e : G (F a) = a) (p : germRing a →+* R)
    (hp : Function.Surjective p)
    (inv : ∀ t, p (pull dF rfl (pull dG e t)) = p t)
    {k : ℕ} (u : Fin k → germRing a) (ker : RingHom.ker p = Ideal.span (Set.range u)) :
    let q := p.comp (pull dF rfl)
    let H := F ∘ G
    let dH := D.comp (f := F) (e.symm ▸ dF) dG
    let di : D (F a) (@id (Cn m)) := Eventually.of_forall fun _ => differentiableAt_id
    let v := fun i => rg _ (dH.eval i) - rg _ (di.eval i)
    Function.Surjective q ∧ RingHom.ker q =
      Ideal.span (Set.range (Fin.append (fun i => pull dG e (u i)) v)) := by
  intro q H dH di v
  let J := Ideal.span (Set.range (Fin.append (fun i => pull dG e (u i)) v))
  have le : RingHom.ker p ≤ Ideal.comap (pull dG e) J := by
    rw [ker,Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    exact Ideal.subset_span ⟨Fin.castAdd m i, Fin.append_left _ _ _⟩
  constructor
  · intro r
    obtain ⟨t,rfl⟩ := hp r
    exact ⟨_, inv t⟩
  apply le_antisymm
  · intro t ht
    have h : pull dG e (pull dF rfl t) ∈ J := le (show pull dF rfl t ∈ RingHom.ker p from ht)
    let π := Ideal.Quotient.mk J
    have hv (i) : π (rg _ (dH.eval i)) = π (rg _ (di.eval i)) := by
      rw [← sub_eq_zero,← map_sub]
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span
        ⟨Fin.natAdd k i,Fin.append_right _ _ _⟩)
    obtain ⟨f,df,rfl⟩ := rep t
    have he : H (F a) = id (F a) := congrArg F e
    have E : π (pull dG e (pull dF rfl (rg f df))) = π (rg f df) :=
      comp_eq π di dH he hv df
    exact Ideal.Quotient.eq_zero_iff_mem.mp (E.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr h))
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    cases i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact (inv _).trans (show u i ∈ RingHom.ker p by rw [ker]; exact Ideal.subset_span ⟨i,rfl⟩)
    | right i =>
      rw [Fin.append_right]
      change q (_ - _) = 0
      rw [map_sub,sub_eq_zero]
      exact inv (pull dF rfl (rg _ (di.eval i)))

lemma const_proj (e : AnalyticChart A.toLocalComplexSheaf n) (y : e.domain) (c : ℂ)
    (g : germRing (e.coord y)) (h : g.val = ((fun _ : Cn n => c) : Germ (𝓝 (e.coord y)) ℂ)) :
    e.proj y g = scalar A y.val c :=
  (e.constants y c g h).trans (scalar_eq A y.val e.domain y.property c).symm

def con (a : Cn n) (c : ℂ) := rg (a := a) (fun _ => c)
  (Eventually.of_forall fun _ => differentiableAt_const _)

lemma affine (e : AnalyticChart A.toLocalComplexSheaf n) (y : e.domain)
    {F : Cn n → Cn m} (dF : D (e.coord y) F) (b c : Cn m) (r : ℂ)
    (h : D (e.coord y) (fun z => r + ∑ i, c i * (F z i - b i))) :
    e.proj y (rg _ h) = scalar A y.val r + ∑ i, scalar A y.val (c i) *
      (e.proj y (rg _ (dF.eval i)) - scalar A y.val (b i)) := by
  let a := e.coord y
  have H : rg _ h = con a r + ∑ i, con a (c i) * (rg _ (dF.eval i) - con a (b i)) := by
    apply Subtype.ext
    change _ = (germRing (e.coord y)).subtype (con a r + ∑ i, con a (c i) * (rg _ (dF.eval i) - con a (b i)))
    rw [map_add,map_sum]
    let t := fun i (z : Cn n) => c i * (F z i - b i)
    have E : (fun z => r + ∑ i, c i * (F z i - b i)) = (fun _ => r) + ∑ i, t i := by
      ext z; simp [t]
    change Germ.coeRingHom (𝓝 a) (fun z => r + ∑ i, c i * (F z i - b i)) = _
    rw [E,map_add,map_sum]
    rfl
  have C (s : ℂ) : e.proj y (con a s) = scalar A y.val s := const_proj e y s _ rfl
  rw [H,map_add,map_sum]
  simp only [map_mul,map_sub,C]

lemma retract (e : AnalyticChart A.toLocalComplexSheaf n) (y : e.domain)
    {F : Cn n → Cn m} (dF : D (e.coord y) F)
    (hs : Spans A y.val (fun i => e.proj y (rg _ (dF.eval i)) - scalar A y.val (F (e.coord y) i))) :
    ∃ G : Cn m → Cn n, ∃ dG : D (F (e.coord y)) G, ∃ h : G (F (e.coord y)) = e.coord y,
      ∀ t, e.proj y (pull dF rfl (pull dG h t)) = e.proj y t := by
  let a := e.coord y
  let b := F a
  let p := e.proj y
  let t := fun j => translateGerm 0 a (coordinateGerm j)
  have ht (j) : ¬ IsUnit (p (t j)) := by
    obtain ⟨_,_,_,hv,_,hu,_⟩ := chartAlgebra e y
    apply (hu _).mp
    exact (hv _).trans (value_translate _ _ _)
  choose c hc using fun j => hs.2 _ (ht j)
  choose P dP zP hP ep using fun j => lift_square e y _ (hc j)
  let Q := fun z j => P j z
  have dq : D a Q := D.pi dP
  obtain ⟨g,dg,hg⟩ := sub_inverse dq (funext zP) hP
  let U := fun z => z - Q z
  have du : D a U := by
    filter_upwards [dq] with z hz
    exact differentiableAt_id.sub hz
  have ua : U a = a := sub_eq_self.mpr (funext zP)
  let L := fun w : Cn m => fun j => a j + ∑ i, c j i * (w i - b i)
  have dl : D b L := D.pi fun j => Eventually.of_forall fun z => by unfold L; fun_prop
  have lb : L b = a := by ext j; simp [L]
  have dv := dl.comp dF
  have eq (j) : p (rg _ (dv.eval j)) = p (rg _ (du.eval j)) := by
    have E : rg _ (du.eval j) = con a (a j) + (t j - rg _ (dP j)) := by
      apply Subtype.ext
      apply Germ.coe_eq.mpr
      exact Eventually.of_forall fun z => show z j - P j z = a j + ((z - a + 0) j - P j z) by
        simp; abel
    rw [E,map_add,map_sub]
    change e.proj y _ = e.proj y _ + (p (t j) - e.proj y _)
    erw [affine e y dF b (c j) (a j) (dv.eval j),const_proj e y (a j) (con a (a j)) rfl,ep,
      sub_sub_cancel]
  have ga : g a = a := by
    have k : g (U a) = a := hg.self_of_nhds
    rwa [ua] at k
  have dg' : D (L b) g := lb.symm ▸ dg
  refine ⟨g ∘ L,dg'.comp dl,(congrArg g lb).trans ga,?_⟩
  intro r
  obtain ⟨f,df,rfl⟩ := rep r
  have dh : D (U a) (f ∘ g) := ua.symm ▸ df.compAt dg ga
  refine (comp_eq p du dv (lb.trans ua.symm) eq dh).trans ?_
  congr 1
  apply Subtype.ext
  exact Germ.coe_eq.mpr (hg.mono fun z hz => congrArg f hz)

lemma spread (e : AnalyticChart A.toLocalComplexSheaf n) (y : e.domain)
    {f g : Cn n → ℂ} (df : D (e.coord y) f) (dg : D (e.coord y) g)
    (H : e.proj y (rg _ df) = e.proj y (rg _ dg)) :
    ∀ᶠ z in 𝓝 y, ∀ (hf : D (e.coord z) f) (hg : D (e.coord z) g),
      e.proj z (rg _ hf) = e.proj z (rg _ hg) := by
  obtain ⟨V,hv,o,k⟩ := mem_nhds_iff.mp (df.and dg)
  obtain ⟨U,i,s,hu,hs⟩ := e.sections ⟨V,o⟩ f ((holomorphicIff o).mpr fun z hz =>
    (show DifferentiableAt ℂ f z from (hv hz).1).differentiableWithinAt) y k
  obtain ⟨W,j,t,hw,ht⟩ := e.sections ⟨V,o⟩ g ((holomorphicIff o).mpr fun z hz =>
    (show DifferentiableAt ℂ g z from (hv hz).2).differentiableWithinAt) y k
  obtain ⟨_,es⟩ := hs ⟨y.val,hu⟩
  obtain ⟨_,et⟩ := ht ⟨y.val,hw⟩
  obtain ⟨L,hl,a,b,E⟩ := germ_eq A.ring.obj _ hu hw s t (es.trans (H.trans et.symm))
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
    (L.isOpen.mem_nhds hl)] with z hz
  intro hf hg
  obtain ⟨_,ez⟩ := hs (a ⟨z.val,hz⟩)
  obtain ⟨_,fz⟩ := ht (b ⟨z.val,hz⟩)
  exact ez.symm.trans ((germ_ext A.ring.obj L hz a b E).trans fz)

def Split (e : AnalyticChart A.toLocalComplexSheaf n) (y : e.domain)
    (F : Cn n → Cn m) (G : Cn m → Cn n) :=
  ∃ dF : D (e.coord y) F, ∃ dG : D (F (e.coord y)) G, ∃ h : G (F (e.coord y)) = e.coord y,
    ∀ t, e.proj y (pull dF rfl (pull dG h t)) = e.proj y t

lemma split_near (e : AnalyticChart A.toLocalComplexSheaf n) (y : e.domain)
    (F : Cn n → Cn m) (G : Cn m → Cn n) (S : Split e y F G) :
    ∀ᶠ z in 𝓝 y, Split e z F G := by
  obtain ⟨dF,dG,h,H⟩ := S
  have di (z : Cn n) : D z (@id (Cn n)) := Eventually.of_forall fun _ => differentiableAt_id
  have E (i) := spread e y ((dG.comp dF).eval i) ((di _).eval i) (H (rg _ ((di _).eval i)))
  have C := e.embedding.continuous.continuousAt (x := y)
  filter_upwards [eventually_all.mpr E,C.eventually (Eventually.eventually_nhds dF),
    (dF.atPt.continuousAt.comp C).eventually (Eventually.eventually_nhds dG)] with z hz df dg
  have Df : D (e.coord z) F := df
  have Dg : D (F (e.coord z)) G := dg
  have eq (i) := hz i ((Dg.comp Df).eval i) ((di _).eval i)
  have u : G (F (e.coord z)) = e.coord z := by
    obtain ⟨_,v,_,hv,_⟩ := chartAlgebra e z
    ext i
    exact (hv _).symm.trans ((congrArg v (eq i)).trans (hv _))
  refine ⟨Df,Dg,u,fun t => ?_⟩
  obtain ⟨f,d,rfl⟩ := rep t
  exact comp_eq (e.proj z) (di _) (Dg.comp Df) u eq d

structure Patch (e : AnalyticChart A.toLocalComplexSheaf n)
    (F : Cn n → Cn m) (G : Cn m → Cn n) where
  U : Opens (Cn n)
  V : Opens (Cn m)
  sub : U ≤ e.ambient
  df : ∀ z ∈ U, D z F
  dg : ∀ z ∈ V, D z G
  maps : Set.MapsTo G V U
  split : ∀ z, e.coord z ∈ U → Split e z F G

variable {e : AnalyticChart A.toLocalComplexSheaf n} {F : Cn n → Cn m} {G : Cn m → Cn n}

lemma patch_exists (y : e.domain) (s : Split e y F G) :
    ∃ P : Patch e F G, e.coord y ∈ P.U ∧ F (e.coord y) ∈ P.V := by
  have H := split_near e y F G s
  rw [e.embedding.isInducing.nhds_eq_comap] at H
  obtain ⟨W,hW,w⟩ := mem_comap.mp H
  obtain ⟨dF,dG,h,_⟩ := s
  obtain ⟨U,hU,o,k⟩ := mem_nhds_iff.mp (inter_mem hW
    (inter_mem (e.ambient.isOpen.mem_nhds (e.inside y)) (Eventually.eventually_nhds dF)))
  obtain ⟨V,hV,o',k'⟩ := mem_nhds_iff.mp (inter_mem
    (dG.atPt.continuousAt.preimage_mem_nhds (o.mem_nhds (h.symm ▸ k)))
    (Eventually.eventually_nhds dG))
  exact ⟨⟨⟨U,o⟩,⟨V,o'⟩,fun _ hz => (hU hz).2.1,fun _ hz => (hU hz).2.2,
    fun _ hz => (hV hz).2,fun _ hz => (hV hz).1,fun z hz => w (show z ∈ e.coord ⁻¹' W from
      (hU hz).1)⟩,k,k'⟩

namespace Patch
variable (P : Patch e F G)
lemma fc : ContinuousOn F P.U := fun z h => (P.df z h).atPt.continuousAt.continuousWithinAt
lemma gc : ContinuousOn G P.V := fun z h => (P.dg z h).atPt.continuousAt.continuousWithinAt

def dom : Opens X :=
  ⟨Subtype.val '' (e.coord ⁻¹' (↑P.U ∩ F ⁻¹' ↑P.V)),
    e.domain.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ ((P.fc.isOpen_inter_preimage P.U.isOpen P.V.isOpen).preimage
      e.embedding.continuous)⟩

lemma mem (x : X) : x ∈ P.dom ↔ ∃ h : x ∈ e.domain,
    e.coord ⟨x,h⟩ ∈ P.U ∧ F (e.coord ⟨x,h⟩) ∈ P.V := by
  constructor
  · rintro ⟨z,h,rfl⟩
    exact ⟨z.property,h⟩
  · rintro ⟨h,k⟩
    exact ⟨⟨x,h⟩,k,rfl⟩

def inc (x : P.dom) : e.domain := ⟨x.val,((P.mem _).mp x.property).choose⟩
lemma inside (x : P.dom) : e.coord (P.inc x) ∈ P.U ∧ F (e.coord (P.inc x)) ∈ P.V :=
  ((P.mem _).mp x.property).choose_spec
lemma back (x : P.dom) : G (F (e.coord (P.inc x))) = e.coord (P.inc x) := by
  obtain ⟨_,_,h,_⟩ := P.split _ (P.inside x).1
  exact h

lemma emb : IsEmbedding (fun x : P.dom => F (e.coord (P.inc x))) := by
  have hi : IsEmbedding P.inc := IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal
  let f : P.dom → P.V := fun x => ⟨_,(P.inside x).2⟩
  have hf : Continuous f := (P.fc.comp_continuous (e.embedding.continuous.comp hi.continuous)
    (fun x => (P.inside x).1)).subtype_mk _
  refine IsEmbedding.subtypeVal.comp (show IsEmbedding f from
    IsEmbedding.of_comp hf P.gc.domRestrict ?_)
  have E : Set.domRestrict (↑P.V) G ∘ f = e.coord ∘ P.inc := funext P.back
  rw [E]
  exact e.embedding.comp hi

def equations (e : AnalyticChart A.toLocalComplexSheaf n) (F : Cn n → Cn m) (G : Cn m → Cn n) :=
  Fin.append (fun i => e.eqn i ∘ G) (fun i w => F (G w) i - w i)

lemma holo (i) : HolomorphicOn (equations e F G i) P.V := by
  apply (holomorphicIff P.V.isOpen).mpr
  intro w hw
  have d := P.dg _ hw
  have h := P.maps hw
  cases i using Fin.addCases with
  | left i =>
    rw [equations,Fin.append_left]
    exact ((D.comp (D.ofHolo e.ambient.isOpen (P.sub h) (e.holo i)) d).atPt).differentiableWithinAt
  | right i =>
    rw [equations,Fin.append_right]
    exact ((((P.df _ h).comp d).eval i).atPt.sub
      (differentiableAt_apply i w)).differentiableWithinAt

lemma image : Set.range (fun x : P.dom => F (e.coord (P.inc x))) =
    {w | w ∈ P.V ∧ ∀ i, equations e F G i w = 0} := by
  ext w
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨(P.inside x).2,fun i => ?_⟩
    have h := (Set.ext_iff.mp e.image _).mp (Set.mem_range_self (P.inc x))
    cases i using Fin.addCases with
    | left i => simp only [equations,Fin.append_left,Function.comp_apply,P.back]; exact h.2 i
    | right i => simp [equations,P.back]
  · rintro ⟨hw,h⟩
    have he : G w ∈ Set.range e.coord := by
      rw [e.image]
      exact ⟨P.sub (P.maps hw),fun i => by simpa [equations] using h (Fin.castAdd m i)⟩
    have E : F (G w) = w := by
      ext i
      exact sub_eq_zero.mp (by simpa only [equations,Fin.append_right] using h (Fin.natAdd e.count i))
    obtain ⟨y,hy⟩ := he
    have H : y.val ∈ P.dom := (P.mem _).mpr ⟨y.property,by
      change e.coord y ∈ P.U ∧ F (e.coord y) ∈ P.V
      rw [hy,E]; exact ⟨P.maps hw,hw⟩⟩
    exact ⟨⟨y.val,H⟩,(congrArg F hy).trans E⟩

def proj (x : P.dom) := (e.proj (P.inc x)).comp (pull (P.df _ (P.inside x).1) rfl)

lemma algebra (x : P.dom) :
    Function.Surjective (P.proj x) ∧ RingHom.ker (P.proj x) =
      Ideal.span (Set.range fun i => ambientGerm (equations e F G i) P.V.isOpen
        (P.holo i) _ (P.inside x).2) := by
  let y := P.inc x
  obtain ⟨df,dg,h,H⟩ := P.split y (P.inside x).1
  let u := fun i => ambientGerm (e.eqn i) e.ambient.isOpen (e.holo i) _ (e.inside y)
  have K : RingHom.ker (e.proj y) = Ideal.span (Set.range u) := Ideal.ext (e.kernel y)
  obtain ⟨s,k⟩ := transport df dg h (e.proj y) (e.onto y) H u K
  refine ⟨s,k.trans ?_⟩
  apply congrArg Ideal.span
  apply congrArg Set.range
  funext i
  apply Subtype.ext
  cases i using Fin.addCases with
  | left i =>
    simp only [Fin.append_left,ambientGerm,equations]
    rfl
  | right i =>
    simp only [Fin.append_right,ambientGerm,equations]
    rfl

def chart : AnalyticChart A.toLocalComplexSheaf m where
  domain := P.dom
  coord := fun x => F (e.coord (P.inc x))
  embedding := P.emb
  ambient := P.V
  count := e.count + m
  eqn := equations e F G
  holo := P.holo
  image := P.image
  inside := fun x => (P.inside x).2
  proj := P.proj
  onto := fun x => (P.algebra x).1
  kernel := fun x g => show g ∈ RingHom.ker (P.proj x) ↔ _ by rw [(P.algebra x).2]
  constants := by
    intro x c g hg
    have eq : g = con _ c := Subtype.ext hg
    rw [eq,← scalar_eq]
    exact const_proj e (P.inc x) c _ rfl
  sections := by
    intro V f hf x hx
    let L : Opens (Cn n) := ⟨↑P.U ∩ F ⁻¹' ↑V,P.fc.isOpen_inter_preimage P.U.isOpen V.isOpen⟩
    have h : HolomorphicOn (f ∘ F) L := (holomorphicIff L.isOpen).mpr fun z hz =>
      ((D.comp (D.ofHolo V.isOpen hz.2 hf) (P.df z hz.1)).atPt).differentiableWithinAt
    obtain ⟨W,i,s,hw,hs⟩ := e.sections L _ h (P.inc x) ⟨(P.inside x).1,hx⟩
    let j := Opens.infLELeft W P.dom
    refine ⟨W ⊓ P.dom,inf_le_right,A.ring.obj.map j.op s,⟨hw,x.property⟩,fun y => ?_⟩
    obtain ⟨hy,ey⟩ := hs (j y)
    refine ⟨hy.2,?_⟩
    rw [germ_res_apply]
    exact ey

end Patch

lemma chart_coords (P : Patch e F G) (x : P.dom) (i : Fin m) :
    coords A x.val P.chart x.property i =
      e.proj (P.inc x) (rg _ ((P.df _ (P.inside x).1).eval i)) := by
  let y := P.inc x
  let a := e.coord y
  let b := F a
  let t := translateGerm 0 b (coordinateGerm i)
  change e.proj y (pull (P.df _ (P.inside x).1) rfl t) + scalar A y.val (b i) = _
  rw [← const_proj e y (b i) (con a (b i)) rfl,← map_add]
  apply congrArg (e.proj y)
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun z => show (F z - b + 0) i + b i = F z i by simp

theorem tuple : Expected.tuple.{u} := by
  intro X A x m s b hs
  obtain ⟨n,e,h⟩ := A.cover x
  let y : e.domain := ⟨x,h⟩
  choose f df ef using fun i => show ∃ f, ∃ d : D (e.coord y) f,
      e.proj y (rg f d) = s i by
    obtain ⟨g,hg⟩ := e.onto y (s i)
    obtain ⟨f,d,rfl⟩ := rep g
    exact ⟨f,d,hg⟩
  let F := fun z i => f i z
  have dF : D (e.coord y) F := D.pi df
  have fb : F (e.coord y) = b := by
    obtain ⟨_,v,_,hv,hc,hu,_⟩ := chartAlgebra e y
    ext i
    have E := (hu _).mpr (hs.1 i)
    rw [map_sub,← ef i,hv,scalar_eq A x e.domain h,hc] at E
    exact sub_eq_zero.mp E
  have H : Spans A y.val (fun i => e.proj y (rg _ (dF.eval i)) -
      scalar A y.val (F (e.coord y) i)) := by
    change Spans A x (fun i => e.proj y (rg (f i) (df i)) - scalar A x (F (e.coord y) i))
    simp only [ef,fb]
    exact hs
  obtain ⟨G,dG,hG,inv⟩ := retract e y dF H
  obtain ⟨P,hu,hv⟩ := patch_exists (F := F) (G := G) y ⟨dF,dG,hG,inv⟩
  have hx : x ∈ P.dom := (P.mem x).mpr ⟨h,hu,hv⟩
  exact ⟨P.chart,hx,funext fun i => (chart_coords P ⟨x,hx⟩ i).trans (ef i),fb⟩

theorem minimal : Expected.minimal.{u} := minimal_of_tuple tuple

end FourVolumes.AN05.Minimal
