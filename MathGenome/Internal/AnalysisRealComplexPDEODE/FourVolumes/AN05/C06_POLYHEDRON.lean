import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C06_POLYHEDRON
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.ProperImmersion

noncomputable section
open CategoryTheory TopologicalSpace Opposite Filter Topology TopCat.Presheaf
universe u
namespace FourVolumes.AN05.Polyhedron
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency.types false
variable {X : TopCat.{u}} {A : ComplexSpace X} {n m : ℕ}

lemma residue (A : ComplexSpace X) (x : X) :
    ∃ v : analyticStalk A.ring x →+* ℂ,
      (∀ s, globalValue A s x = v (globalGerm A s x)) ∧
      (∀ c, v (globalGerm A (A.scalar ⊤ c) x) = c) ∧
      ∀ t, v t = 0 ↔ ¬ IsUnit t := by
  let h := (A.cover x).choose_spec
  let e := h.choose
  let y : e.domain := ⟨x,h.choose_spec⟩
  obtain ⟨v,_,hv,hc,hu,_⟩ := (SpaceCharts.chartAlgebra e y).2
  refine ⟨v,fun s => ?_,fun c => ?_,hu⟩
  · exact (hv _).symm.trans (congrArg v (e.onto y (globalGerm A s x)).choose_spec)
  · refine Eq.trans ?_ (hc c)
    apply congrArg v
    unfold globalGerm
    rw [← A.natural (homOfLE (show e.domain ≤ ⊤ from le_top)) c]
    exact (germ_res_apply A.ring.obj (homOfLE (show e.domain ≤ ⊤ from le_top)) x y.property (A.scalar ⊤ c)).symm

lemma value (e : AnalyticChart A.toLocalComplexSheaf m) (y : e.domain)
    (s : GlobalHolomorphic A) (g : germRing (e.coord y))
    (hg : e.proj y g = globalGerm A s y.val) :
    globalValue A s y.val = germValue _ g := by
  obtain ⟨v,hv,hc,hu⟩ := residue A y.val
  obtain ⟨w,_,hw,hd,ht,_⟩ := (SpaceCharts.chartAlgebra e y).2
  rw [hv, ← hg, ← hw]
  let c := w (e.proj y g)
  have h : w (globalGerm A (A.scalar ⊤ c) y.val) = c := by
    refine Eq.trans ?_ (hd c)
    apply congrArg w
    unfold globalGerm
    rw [← A.natural (homOfLE (show e.domain ≤ ⊤ from le_top)) c]
    exact (germ_res_apply A.ring.obj (homOfLE (show e.domain ≤ ⊤ from le_top)) y.val y.property (A.scalar ⊤ c)).symm
  have z := (hu _).mpr ((ht (e.proj y g - globalGerm A (A.scalar ⊤ c) y.val)).mp
    (by rw [map_sub,h]; exact sub_self _))
  rw [map_sub,hc] at z
  exact sub_eq_zero.mp z

lemma cont (s : GlobalHolomorphic A) : Continuous (globalValue A s) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨m,e,hx⟩ := A.cover x
  obtain ⟨V,f,hf,W,h,i,hw,r⟩ := SpaceCharts.sectionExtension e ⟨x,hx⟩ ⊤ (by trivial) s
  let p : W → Cn m := fun y => e.coord ⟨y.val,h y.property⟩
  have cp : Continuous p := e.embedding.continuous.comp (continuous_subtype_val.subtype_mk _)
  have eq : globalValue A s ∘ (Subtype.val : W → X) = f ∘ p := by
    funext y
    obtain ⟨hy,ey⟩ := r y
    exact value e _ s _ ey.symm
  unfold ContinuousAt
  have E := W.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨x,hw⟩
  change map _ _ = 𝓝 x at E
  rw [← E,tendsto_map'_iff]
  change ContinuousAt (globalValue A s ∘ (Subtype.val : W → X)) ⟨x,hw⟩
  rw [eq]
  exact ((powerDifferentiable hf).continuousOn.continuousAt (V.isOpen.mem_nhds (r ⟨x,hw⟩).choose)).comp (f := p) cp.continuousAt

def scale (s : GlobalHolomorphic A) (c : ℂ) : GlobalHolomorphic A := A.scalar ⊤ c * s

lemma scale_val (s : GlobalHolomorphic A) (c : ℂ) (x : X) :
    globalValue A (scale s c) x = c * globalValue A s x := by
  obtain ⟨v,hv,hc,_⟩ := residue A x
  rw [hv,hv s]
  refine Eq.trans ?_ (congrArg (fun t => t * v (globalGerm A s x)) (hc c))
  unfold globalGerm scale
  simp only [map_mul]

variable {K : Set X}
def Small (K : Set X) (s : GlobalHolomorphic A) := ∀ x ∈ K, ‖globalValue A s x‖ < 1

lemma shrink (hk : IsCompact K) (s : GlobalHolomorphic A) :
    ∃ c : ℂ, c ≠ 0 ∧ Small K (scale s c) := by
  obtain ⟨b,hb⟩ := hk.bddAbove_image (cont s).norm.continuousOn
  obtain ⟨r,hr⟩ := exists_gt (max b 0)
  have p := (le_max_right _ _).trans_lt hr
  refine ⟨(r : ℂ)⁻¹,inv_ne_zero (by exact_mod_cast p.ne'),fun x hx => ?_⟩
  rw [scale_val,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p,
    inv_mul_lt_iff₀ p,mul_one]
  exact (hb (Set.mem_image_of_mem _ hx)).trans_lt ((le_max_left _ _).trans_lt hr)

lemma boundary (hk : IsCompact K) (he : K = A.holomorphicHull K) (x : X) (hx : x ∉ K) :
    ∃ s : GlobalHolomorphic A, Small K s ∧ 1 < ‖globalValue A s x‖ := by
  by_cases en : K.Nonempty
  · rw [he] at hx
    obtain ⟨s,hs⟩ := not_forall.mp (fun h => hx ⟨en,h⟩)
    obtain ⟨r,hr,ht⟩ := exists_between (lt_of_not_ge hs)
    have a (y) (hy : y ∈ K) : ‖globalValue A s y‖ < r :=
      (le_csSup (hk.bddAbove_image (cont s).norm.continuousOn)
        (Set.mem_image_of_mem _ hy)).trans_lt hr
    have p := (norm_nonneg _).trans_lt (a _ en.choose_spec)
    refine ⟨scale s (r : ℂ)⁻¹,fun y hy => ?_,?_⟩
    · rw [scale_val,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p,
        inv_mul_lt_iff₀ p,mul_one]
      exact a y hy
    · rw [scale_val,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p,
        lt_inv_mul_iff₀ p,mul_one]
      exact ht
  · obtain ⟨v,hv,hc,_⟩ := residue A x
    refine ⟨A.scalar ⊤ 2,fun y hy => (en ⟨y,hy⟩).elim,?_⟩
    rw [hv,hc]
    norm_num

open scoped Classical
lemma collect {Y : Type*} [TopologicalSpace Y] {L : Set Y} (hl : IsCompact L)
    (P : Y → Finset (GlobalHolomorphic A) → Prop)
    (mono : ∀ y s t, s ⊆ t → P y s → P y t)
    (loc : ∀ y ∈ L, ∃ s, (∀ f ∈ s, Small K f) ∧ ∀ᶠ z in 𝓝 y, P z s) :
    ∃ s, (∀ f ∈ s, Small K f) ∧ ∀ y ∈ L, P y s := by
  choose s hs he using fun y : L => loc y.val y.property
  obtain ⟨t,ht⟩ := hl.elim_finite_subcover (fun i => interior {y | P y (s i)})
    (fun _ => isOpen_interior) (fun y hy => Set.mem_iUnion.mpr
      ⟨⟨y,hy⟩,mem_interior_iff_mem_nhds.mpr (he ⟨y,hy⟩)⟩)
  refine ⟨t.biUnion s,fun f hf => ?_,fun y hy => ?_⟩
  · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hf
    exact hs i f hi
  · obtain ⟨i,hi,hi'⟩ := Set.mem_iUnion₂.mp (ht hy)
    exact mono y (s i) _ (fun _ h => Finset.mem_biUnion.mpr ⟨i,hi,h⟩) (interior_subset (s := {y | P y (s i)}) hi')

def ContainsChart (A : ComplexSpace X) (x y : X) (s : Finset (GlobalHolomorphic A)) :=
  ∃ m, ∃ e : AnalyticChart A.toLocalComplexSheaf m, x ∈ e.domain ∧ y ∈ e.domain ∧
    ∃ G : Fin m → GlobalHolomorphic A,
      (∀ z : e.domain, ∀ j, ∃ g : germRing (e.coord z),
        g.val = ((fun w : Cn m => w j) : Germ (𝓝 (e.coord z)) ℂ) ∧
        e.proj z g = globalGerm A (G j) z.val) ∧
      ∀ j, ∃ c, c ≠ 0 ∧ scale (G j) c ∈ s

lemma selectTuple (st : IsStein A) (hk : IsCompact K) (he : K = A.holomorphicHull K)
    {V : Set X} (hv : IsCompact (closure V)) (kv : K ⊆ interior V) :
    ∃ n, ∃ F : Fin n → GlobalHolomorphic A,
      (∀ j, Small K (F j)) ∧
      (∀ x ∈ frontier V, ∃ j, 1 < ‖tupleValue A F x j‖) ∧
      Set.InjOn (tupleValue A F) (closure V) ∧
      ∀ x ∈ closure V, ContainsChart A x x (Finset.univ.image F) := by
  let P := fun (p : X × X) (s : Finset (GlobalHolomorphic A)) =>
    ContainsChart A p.1 p.2 s ∨ ∃ f ∈ s, globalValue A f p.1 ≠ globalValue A f p.2
  have mono (p) (s t) (h : s ⊆ t) (a : P p s) : P p t := by
    rcases a with ⟨m,e,u,v,G,g,r⟩|⟨f,i,b⟩
    · left
      refine ⟨m,e,u,v,G,g,fun j => ?_⟩
      obtain ⟨c,hc,hj⟩ := r j
      exact ⟨c,hc,h hj⟩
    · exact Or.inr ⟨f,h i,b⟩
  have loc (p : X × X) (_ : p ∈ closure V ×ˢ closure V) :
      ∃ s, (∀ f ∈ s, Small K f) ∧ ∀ᶠ z in 𝓝 p, P z s := by
    rcases p with ⟨x,y⟩
    by_cases h : x = y
    · subst y
      obtain ⟨m,e,u,G,g⟩ := st.2.2.2.2 x
      choose c hc r using fun j => shrink hk (G j)
      refine ⟨Finset.univ.image fun j => scale (G j) (c j),?_,?_⟩
      · intro f hf
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hf
        exact r j
      · filter_upwards [(e.domain.isOpen.prod e.domain.isOpen).mem_nhds
          (show (x,x) ∈ (e.domain : Set X) ×ˢ (e.domain : Set X) from ⟨u,u⟩)] with z hz
        exact Or.inl ⟨m,e,hz.1,hz.2,G,g,fun j => ⟨c j,hc j,
          Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩⟩
    · obtain ⟨f,hf⟩ := st.2.2.2.1 x y h
      obtain ⟨c,hc,r⟩ := shrink hk f
      let g := scale f c
      have o := isOpen_ne_fun ((cont g).comp (continuous_fst (Y := X)))
        ((cont g).comp continuous_snd)
      refine ⟨{g},by simpa using r,?_⟩
      have ne : globalValue A g x ≠ globalValue A g y := by
        simp only [g,scale_val]
        exact fun eq => hf (mul_left_cancel₀ hc eq)
      filter_upwards [o.mem_nhds (show (x,y) ∈ _ from ne)] with z hz
      exact Or.inr ⟨g,Finset.mem_singleton_self _,hz⟩
  obtain ⟨s,hs,ps⟩ := collect (hv.prod hv) P mono loc
  let B := fun (x : X) (t : Finset (GlobalHolomorphic A)) =>
    ∃ f ∈ t, 1 < ‖globalValue A f x‖
  have bl (x) (hx : x ∈ frontier V) : ∃ t, (∀ f ∈ t, Small K f) ∧ ∀ᶠ y in 𝓝 x, B y t := by
    obtain ⟨f,hf,h⟩ := boundary hk he x (fun i => hx.2 (kv i))
    refine ⟨{f},by simpa using hf,?_⟩
    filter_upwards [(isOpen_lt continuous_const (cont f).norm).mem_nhds h] with y hy
    exact ⟨f,Finset.mem_singleton_self _,hy⟩
  obtain ⟨t,ht,bt⟩ := collect (hv.of_isClosed_subset isClosed_frontier frontier_subset_closure)
    B (by rintro y a b l ⟨f,h,i⟩; exact ⟨f,l h,i⟩) bl
  let l := s ∪ t
  let E := l.equivFin.symm
  let F := fun i => (E i).val
  have eq : Finset.univ.image F = l := by
    ext f
    refine ⟨fun h => ?_,fun h => ?_⟩
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact (E i).property
    · exact Finset.mem_image.mpr ⟨E.symm ⟨f,h⟩,Finset.mem_univ _,by simp [F]⟩
  refine ⟨_,F,fun j => (Finset.mem_union.mp (E j).property).elim (hs _) (ht _),?_,?_,?_⟩
  · intro x hx
    obtain ⟨f,h,a⟩ := bt x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (show f ∈ Finset.univ.image F by
      rw [eq]; exact Finset.mem_union_right _ h)
    exact ⟨j,a⟩
  · intro x hx y hy h
    have same (f) (hf : f ∈ s) : globalValue A f x = globalValue A f y := by
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (show f ∈ Finset.univ.image F by
        rw [eq]; exact Finset.mem_union_left _ hf)
      exact congrFun h j
    rcases ps (x,y) ⟨hx,hy⟩ with ⟨m,e,u,v,G,g,r⟩|⟨f,i,b⟩
    · refine congrArg Subtype.val (show (⟨x,u⟩ : e.domain) = ⟨y,v⟩ from ?_)
      apply e.embedding.injective
      funext j
      have a (z : e.domain) : globalValue A (G j) z.val = e.coord z j := by
        obtain ⟨w,hw,ew⟩ := g z j
        rw [value e z _ _ ew]
        change Germ.valueRingHom w.val = _
        rw [hw]
        rfl
      obtain ⟨c,hc,hj⟩ := r j
      have b := same _ hj
      rw [scale_val,scale_val] at b
      rw [← a,← a]
      exact mul_left_cancel₀ hc b
    · exact (b (same f i)).elim
  · intro x hx
    rw [eq]
    exact (mono (x,x) s l Finset.subset_union_left (ps _ ⟨hx,hx⟩)).resolve_right
      (by rintro ⟨f,_,h⟩; exact h rfl)

def disk (n : ℕ) : Set (Cn n) := {z | ∀ i, ‖z i‖ < 1}

lemma diskOpen : IsOpen (disk n) := by
  simp only [disk,Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i).norm continuous_const

lemma topologyPart {V : Set X} (_o : IsOpen V) (c : IsCompact (closure V))
    {T : X → Cn n} (ct : Continuous T) (hi : Set.InjOn T (closure V))
    (gap : ∀ x ∈ frontier V, ∃ i, 1 < ‖T x i‖) :
    let W := V ∩ T ⁻¹' disk n
    closure W ⊆ V ∧
    ∃ f : W → disk n, (∀ x, (f x).val = T x.val) ∧ IsClosedEmbedding f ∧
      (∀ K, IsCompact K → IsCompact (f ⁻¹' K)) := by
  intro W
  have inV (x) (h : x ∈ closure V) (b : ∀ i, ‖T x i‖ ≤ 1) : x ∈ V := by
    by_contra a
    obtain ⟨i,r⟩ := gap x ⟨h,fun u => a (interior_subset u)⟩
    exact (b i).not_gt r
  constructor
  · intro x hx
    refine inV x (closure_mono (show W ⊆ V from Set.inter_subset_left) hx) (fun i => ?_)
    exact closure_minimal (s := W) (fun y hy => (hy.2 i).le)
      (isClosed_le ((continuous_apply i).comp ct).norm continuous_const) hx
  let f : W → disk n := fun x => ⟨T x.val,x.property.2⟩
  have cf : Continuous f := (ct.comp continuous_subtype_val).subtype_mk _
  have inj : Function.Injective f := fun x y h => Subtype.ext
    (hi (subset_closure x.property.1) (subset_closure y.property.1) (congrArg Subtype.val h))
  have hp (L : Set (disk n)) (hl : IsCompact L) : IsCompact (f ⁻¹' L) := by
    rw [IsEmbedding.subtypeVal.isCompact_iff]
    have eq : Subtype.val '' (f ⁻¹' L) = closure V ∩ T ⁻¹' (Subtype.val '' L) := by
      ext x
      constructor
      · rintro ⟨y,h,rfl⟩
        exact ⟨subset_closure y.property.1,f y,h,rfl⟩
      · rintro ⟨h,z,hz,e⟩
        have b : T x ∈ disk n := e ▸ z.property
        let y : W := ⟨x,inV x h (fun i => (b i).le),b⟩
        exact ⟨y,show f y ∈ L from (show z = f y from Subtype.ext e) ▸ hz,rfl⟩
    rw [eq]
    exact c.inter_right ((hl.image continuous_subtype_val).isClosed.preimage ct)
  have p : IsProperMap f := isProperMap_iff_isCompact_preimage.mpr ⟨cf,fun {_} => hp _⟩
  exact ⟨f,fun _ => rfl,.of_continuous_injective_isClosedMap cf inj p.isClosedMap,hp⟩

variable {a : Cn n} {b : Cn m}
def Near (a : Cn n) (p : Cn n → Cn m) := ∀ᶠ x in 𝓝 a, DifferentiableAt ℂ p x

lemma Near.tend {p : Cn n → Cn m} (h : Near a p) (e : p a = b) :
    Tendsto p (𝓝 a) (𝓝 b) := e ▸ h.self_of_nhds.continuousAt

def pull {p : Cn n → Cn m} (h : Near a p) (e : p a = b) :
    germRing b →+* germRing a where
  toFun g := ⟨g.val.compTendsto p (h.tend e),by
    obtain ⟨f,⟨U,o,k,F⟩,hu⟩ := g.property
    rw [← hu]
    obtain ⟨V,i,r,v⟩ := _root_.mem_nhds_iff.mp (inter_mem h (h.tend e (o.mem_nhds k)))
    exact ⟨f ∘ p,⟨V,r,v,(holomorphicIff r).2 fun z hz =>
      (((powerDifferentiable F).differentiableAt (o.mem_nhds (i hz).2)).comp z
        (i hz).1).differentiableWithinAt⟩,rfl⟩⟩
  map_zero' := Subtype.ext rfl
  map_one' := Subtype.ext rfl
  map_add' := by
    rintro ⟨_,f,_,rfl⟩ ⟨_,g,_,rfl⟩
    exact Subtype.ext rfl
  map_mul' := by
    rintro ⟨_,f,_,rfl⟩ ⟨_,g,_,rfl⟩
    exact Subtype.ext rfl

def coord (a : Cn n) (j : Fin n) := ambientGerm (fun z : Cn n => z j) isOpen_univ
  ((holomorphicIff isOpen_univ).2 (by fun_prop)) a (Set.mem_univ _)

open Polynomial in
lemma divVar (g : Rn (n+1)) : ∃ q : Rn (n+1), ∃ r : Rn n,
    g = coordinateGerm (Fin.last n) * q + adjoinLast n r := by
  have d : Distinguished Polynomial.X (n := n) 1 := by
    refine ⟨monic_X,natDegree_X,fun j hj => ?_⟩
    have : j = 0 := by omega
    simp [this]
  obtain ⟨⟨q,r⟩,⟨hr,h⟩,_⟩ := weierstrassDivision _ g le_rfl d
  have e : r = C (r.coeff 0) := by
    ext j
    cases j with
    | zero => simp
    | succ j =>
      rw [(degree_lt_iff_coeff_zero _ _).mp hr _ (Nat.succ_pos j)]
      simp
  change g = evalLast n Polynomial.X * q + evalLast n r at h
  rw [e,show evalLast n Polynomial.X = coordinateGerm (Fin.last n) from eval₂_X _ _,
    show evalLast n (C (r.coeff 0)) = adjoinLast n (r.coeff 0) from eval₂_C _ _] at h
  exact ⟨q,_,h⟩

lemma changeOne {p q : Cn n → Cn m} (hp : Near a p) (ep : p a = b)
    (hq : Near a q) (eq : q a = b) (i : Fin m) (same : ∀ j, j ≠ i → ∀ z, p z j = q z j)
    (g : germRing b) :
    ∃ r : germRing a, pull hq eq g - pull hp ep g =
      (pull hq eq (coord b i) - pull hp ep (coord b i)) * r := by
  let u : Cn (n+1) → Cn n := fun w j => w j.castSucc + a j
  have du : Differentiable ℂ u := by unfold u; fun_prop
  have u0 : u 0 = a := by ext; simp [u]
  let H : Cn (n+1) → Cn m := fun w j =>
    if j = i then p (u w) j + w (Fin.last n) else p (u w) j
  have hH : Near 0 H := by
    have t : Tendsto u (𝓝 0) (𝓝 a) := u0 ▸ du.continuous.continuousAt
    filter_upwards [t.eventually hp] with w hw
    have dp := hw.comp w (du w)
    apply differentiableAt_pi.mpr
    intro j
    change DifferentiableAt ℂ (fun w => if j = i then _ else _) w
    by_cases h : j = i
    · simp only [ite_eq_left h]
      exact ((differentiableAt_pi.mp dp) j).add (by fun_prop)
    · simp only [ite_eq_right h]
      exact (differentiableAt_pi.mp dp) j
  have H0 : H 0 = b := by ext; simp [H,u0,ep]
  obtain ⟨Q,R,d⟩ := divVar (pull hH H0 g)
  let k : (Cn n → Cn m) → Cn n → Cn (n+1) :=
    fun f z => Fin.snoc (z-a) (f z i - p z i)
  have aux (f : Cn n → Cn m) (hf : Near a f) (ef : f a = b)
      (hs : ∀ j, j ≠ i → ∀ z, p z j = f z j) :
      ∃ r, pull hf ef g = (pull hf ef (coord b i) - pull hp ep (coord b i)) * r +
        translateGerm 0 a R := by
    have hk : Near a (k f) := by
      filter_upwards [hf,hp] with z dz dp
      apply differentiableAt_pi.mpr
      intro j
      induction j using Fin.lastCases with
      | last =>
        simp only [k,Fin.snoc_last]
        exact (differentiableAt_pi.mp dz i).sub (differentiableAt_pi.mp dp i)
      | cast j => simp only [k,Fin.snoc_castSucc]; fun_prop
    have ek : k f a = 0 := by
      funext j
      induction j using Fin.lastCases <;> simp [k,ep,ef]
    have uk (z) : u (k f z) = z := by funext j; simp [u,k]
    have Hk : H ∘ k f = f := by
      funext z j
      by_cases h : j = i
      · simp [Function.comp,H,h,k,u]
      · simp [Function.comp,H,uk,h,hs j h]
    have E : pull hk ek (pull hH H0 g) = pull hf ef g := by
      rcases g with ⟨_,v,_,rfl⟩
      apply Subtype.ext
      change ((v ∘ H ∘ k f : Cn n → ℂ) : Germ (𝓝 a) ℂ) = _
      rw [Hk]
      rfl
    have D : pull hk ek (coordinateGerm (Fin.last n)) =
        pull hf ef (coord b i) - pull hp ep (coord b i) := by
      apply Subtype.ext
      apply Germ.coe_eq.mpr
      exact Eventually.of_forall fun z => show k f z (Fin.last n) = f z i - p z i by simp [k]
    have T : pull hk ek (adjoinLast n R) = translateGerm 0 a R := by
      rcases R with ⟨_,v,_,rfl⟩
      apply Subtype.ext
      apply Germ.coe_eq.mpr
      exact Eventually.of_forall fun z => show v (fun j : Fin n => k f z j.castSucc) =
        v (z-a+0) by simp [k]; rfl
    rw [← E,d,map_add,map_mul,D,T]
    exact ⟨_,rfl⟩
  obtain ⟨r,hr⟩ := aux q hq eq (fun j h => same j h)
  obtain ⟨s,hs⟩ := aux p hp ep (by intros; rfl)
  rw [sub_self,zero_mul,zero_add] at hs
  exact ⟨r,by rw [hr,hs,add_sub_cancel_right]⟩

lemma congrPull {p q : Cn n → Cn m} (hp : Near a p) (ep : p a = b)
    (hq : Near a q) (eq : q a = b) (I : Ideal (germRing a))
    (h : ∀ j, pull hq eq (coord b j) - pull hp ep (coord b j) ∈ I)
    (g : germRing b) : pull hq eq g - pull hp ep g ∈ I := by
  let f := fun (s : Finset (Fin m)) z j => if j ∈ s then q z j else p z j
  have d (s) : Near a (f s) := by
    filter_upwards [hp,hq] with z dp dq
    apply differentiableAt_pi.mpr
    intro j
    by_cases hj : j ∈ s
    · simp only [f,ite_eq_left hj]; exact differentiableAt_pi.mp dq j
    · simp only [f,ite_eq_right hj]; exact differentiableAt_pi.mp dp j
  have e (s) : f s a = b := by funext j; simp [f,ep,eq]
  have step (s) : pull (d s) (e s) g - pull hp ep g ∈ I := by
    induction s using Finset.induction_on with
    | empty =>
      have E : f ∅ = p := by funext z j; simp [f]
      have C : pull (d ∅) (e ∅) = pull hp ep := by congr 1
      rw [C,sub_self]; exact I.zero_mem
    | @insert i s hi ih =>
      obtain ⟨r,hr⟩ := changeOne (d s) (e s) (d (insert i s)) (e _) i
        (fun j hj => fun z => by simp [f,hj]) g
      have E : pull (d (insert i s)) (e _) (coord b i) = pull hq eq (coord b i) := by
        apply Subtype.ext
        apply Germ.coe_eq.mpr
        exact Eventually.of_forall fun z => show f (insert i s) z i = q z i by simp [f]
      have D : pull (d s) (e _) (coord b i) = pull hp ep (coord b i) := by
        apply Subtype.ext
        apply Germ.coe_eq.mpr
        exact Eventually.of_forall fun z => show f s z i = p z i by simp [f,hi]
      rw [← sub_add_sub_cancel _ (pull (d s) (e s) g),hr,E,D]
      exact I.add_mem (Ideal.mul_mem_right _ _ (h i)) ih
  have E : f Finset.univ = q := by funext z j; simp [f]
  have C : pull (d Finset.univ) (e _) = pull hq eq := by congr 1
  rw [← C]
  exact step _

lemma pull_comp {l : ℕ} {c : Cn l} {p : Cn n → Cn m} {q : Cn m → Cn l}
    (hp : Near a p) (ep : p a = b) (hq : Near b q) (eq : q b = c) :
    ∃ (d : Near a (q ∘ p)) (e : (q ∘ p) a = c),
      pull d e = (pull hp ep).comp (pull hq eq) := by
  refine ⟨?_,by simp [ep,eq],?_⟩
  · filter_upwards [hp,(hp.tend ep).eventually hq] with z dz dw
    exact dw.comp z dz
  · apply RingHom.ext
    rintro ⟨_,f,_,rfl⟩
    exact Subtype.ext rfl

lemma splitKer {R : Type*} [Ring R] (v : germRing a →+* R)
    {H : Cn n → Cn m} {P : Cn m → Cn n}
    (dh : Near a H) (eh : H a = b) (dp : Near b P) (ep : P b = a)
    (h : ∀ j, v (pull dh eh (pull dp ep (coord a j))) = v (coord a j)) :
    (∀ g, v (pull dh eh (pull dp ep g)) = v g) ∧
    (∀ (g : germRing b) (I : Ideal (germRing b)),
      (∀ j, coord b j - pull dp ep (pull dh eh (coord b j)) ∈ I) →
      g - pull dp ep (pull dh eh g) ∈ I) := by
  have di {k : ℕ} (z : Cn k) : Near z id := Eventually.of_forall fun _ => differentiableAt_id
  have pi {k : ℕ} (z : Cn k) (g : germRing z) : pull (di z) rfl g = g := by
    rcases g with ⟨_,f,_,rfl⟩
    exact Subtype.ext rfl
  constructor
  · obtain ⟨d,e,E⟩ := pull_comp dh eh dp ep
    intro g
    have l := congrPull (di a) rfl d e (RingHom.ker v) (fun j => by
      rw [E,pi,RingHom.mem_ker,map_sub,RingHom.comp_apply,sub_eq_zero]; exact h j) g
    rw [E,pi,RingHom.mem_ker,map_sub,sub_eq_zero] at l
    exact l
  · obtain ⟨d,e,E⟩ := pull_comp dp ep dh eh
    intro g I hi
    have l := congrPull d e (di b) rfl I (fun j => by rw [E,pi]; exact hi j) g
    rw [pi,E] at l
    exact l

lemma graphKernel {R : Type*} [Ring R] {k : ℕ} (v : germRing a →+* R)
    (D : germRing b →+* germRing a) (E : germRing a →+* germRing b)
    (s : Fin k → germRing a) (t : Fin m → germRing b)
    (vk : ∀ g, v g = 0 ↔ g ∈ Ideal.span (Set.range s))
    (split : ∀ g, v (D (E g)) = v g)
    (diff : ∀ g (I : Ideal (germRing b)), (∀ j, t j ∈ I) → g - E (D g) ∈ I)
    (zero : ∀ j, v (D (t j)) = 0)
    (g : germRing b) :
    v (D g) = 0 ↔ g ∈ Ideal.span (Set.range (Sum.elim (E ∘ s) t)) := by
  let I := Ideal.span (Set.range (Sum.elim (E ∘ s) t))
  constructor
  · intro h
    have le : Ideal.span (Set.range s) ≤ Ideal.comap E I := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Ideal.subset_span (s := Set.range (Sum.elim (E ∘ s) t)) ⟨Sum.inl i,rfl⟩
    have he : E (D g) ∈ I := le ((vk _).mp h)
    have hd := diff g I (fun j => Ideal.subset_span ⟨Sum.inr j,rfl⟩)
    exact (I.sub_mem_iff_left he).mp hd
  · intro h
    suffices I ≤ RingHom.ker (v.comp D) from this h
    apply Ideal.span_le.mpr
    rintro _ ⟨i|j,rfl⟩
    · change v (D (E (s i))) = 0
      rw [split,vk]
      exact Ideal.subset_span (Set.mem_range_self i)
    · exact zero j

variable {F : Fin n → GlobalHolomorphic A}

lemma projection {x : X} (hc : ContainsChart A x x (Finset.univ.image F)) :
    ∃ m, ∃ (e : AnalyticChart A.toLocalComplexSheaf m) (P : Cn n → Cn m),
      x ∈ e.domain ∧ Differentiable ℂ P ∧
      (∀ y : e.domain, P (tupleValue A F y.val) = e.coord y) ∧
      ∀ (y : e.domain) (H : Cn m → Cn n) (dh : Near (e.coord y) H)
        (eh : H (e.coord y) = tupleValue A F y.val)
        (dp : Near (tupleValue A F y.val) P)
        (ep : P (tupleValue A F y.val) = e.coord y),
        (∀ j, e.proj y (pull dh eh (coord _ j)) = globalGerm A (F j) y.val) →
        ∀ i, e.proj y (pull dh eh (pull dp ep (coord _ i))) = e.proj y (coord _ i) := by
  obtain ⟨m,e,hx,_,G,g,r⟩ := hc
  choose c hc h using r
  choose j _ hj using fun i => Finset.mem_image.mp (h i)
  let P := fun z : Cn n => fun i => (c i)⁻¹ * z (j i)
  have a (y : e.domain) (i) : e.proj y (coord _ i) = globalGerm A (G i) y.val := by
    obtain ⟨t,ht,et⟩ := g y i
    exact (congrArg (e.proj y) (show coord _ i = t from Subtype.ext ht.symm)).trans et
  refine ⟨m,e,P,hx,by unfold P; fun_prop,?_,?_⟩
  · intro y
    funext i
    change (c i)⁻¹ * globalValue A (F (j i)) y.val = _
    rw [hj,scale_val,inv_mul_cancel_left₀ (hc i),value e y _ _ (a y i)]
    rfl
  · intro y H dh eh dp ep lift i
    let t := ambientGerm (fun _ : Cn m => (c i)⁻¹) isOpen_univ
      ((holomorphicIff isOpen_univ).2 (by fun_prop)) (e.coord y) (Set.mem_univ _)
    have E : pull dh eh (pull dp ep (coord _ i)) = t * pull dh eh (coord _ (j i)) :=
      Subtype.ext rfl
    have C : e.proj y t = globalGerm A (A.scalar ⊤ (c i)⁻¹) y.val := by
      rw [e.constants y (c i)⁻¹ t rfl]
      unfold globalGerm
      rw [← A.natural (homOfLE (show e.domain ≤ ⊤ from le_top)) (c i)⁻¹]
      exact germ_res_apply A.ring.obj _ _ _ _
    rw [E,map_mul,C,lift,hj,a]
    unfold globalGerm scale
    rw [← map_mul,← mul_assoc,← map_mul,inv_mul_cancel₀ (hc i),map_one,one_mul]

lemma extend (e : AnalyticChart A.toLocalComplexSheaf m) (x : e.domain)
    {W : Set X} (ow : IsOpen W) (hx : x.val ∈ W) (F : Fin n → GlobalHolomorphic A) :
    ∃ (U : Set (Cn m)) (H : Cn m → Cn n), IsOpen U ∧ e.coord x ∈ U ∧
      U ⊆ e.ambient ∧ DifferentiableOn ℂ H U ∧
      ∀ y : e.domain, e.coord y ∈ U → y.val ∈ W ∧
        ∃ (dh : Near (e.coord y) H) (eh : H (e.coord y) = tupleValue A F y.val),
          ∀ j, e.proj y (pull dh eh (coord _ j)) = globalGerm A (F j) y.val := by
  choose V f hf L l i h r using fun j =>
    SpaceCharts.sectionExtension e x ⊤ (by trivial) (F j)
  let S := {y : e.domain | y.val ∈ W ∧ ∀ j, y.val ∈ L j}
  have os : IsOpen S := by
    change IsOpen ((Subtype.val ⁻¹' W : Set e.domain) ∩ {y : e.domain | ∀ j, y.val ∈ L j})
    refine (ow.preimage continuous_subtype_val).inter ?_
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => (L j).isOpen.preimage continuous_subtype_val
  obtain ⟨D,oD,E⟩ := e.embedding.isInducing.isOpen_iff.mp os
  let U := D ∩ (e.ambient : Set (Cn m)) ∩ ⋂ j, (V j : Set (Cn m))
  let H := fun z j => f j z
  have o : IsOpen U := (oD.inter e.ambient.isOpen).inter
    (isOpen_iInter_of_finite fun j => (V j).isOpen)
  have d : DifferentiableOn ℂ H U := differentiableOn_pi.mpr fun j =>
    (powerDifferentiable (hf j)).mono fun z hz => Set.mem_iInter.mp hz.2 j
  refine ⟨U,H,o,⟨⟨?_,e.inside x⟩,Set.mem_iInter.mpr fun j =>
    (r j ⟨x.val,h j⟩).choose⟩,fun z hz => hz.1.2,d,fun y hy => ?_⟩
  · change x ∈ e.coord ⁻¹' D
    rw [E]
    exact ⟨hx,h⟩
  · have ys : y ∈ S := E ▸ (show y ∈ e.coord ⁻¹' D from hy.1.1)
    have eq (j) : e.proj y (ambientGerm (f j) (V j).isOpen (hf j) (e.coord y)
        (Set.mem_iInter.mp hy.2 j)) = globalGerm A (F j) y.val :=
      (r j ⟨y.val,ys.2 j⟩).choose_spec.symm
    have eh : H (e.coord y) = tupleValue A F y.val :=
      funext fun j => (value e y _ _ (eq j)).symm
    exact ⟨ys.1,(o.eventually_mem hy).mono fun z hz => d.differentiableAt (o.mem_nhds hz),
      eh,fun j => eq j⟩

lemma graphSections (e : AnalyticChart A.toLocalComplexSheaf m) (D : Opens X) (l : D ≤ e.domain)
    {H : Cn m → Cn n} {U : Set (Cn m)} (o : IsOpen U) (d : DifferentiableOn ℂ H U)
    (inside : ∀ y : D, e.coord ⟨y.val,l y.property⟩ ∈ U)
    (dh : ∀ y : D, Near (e.coord ⟨y.val,l y.property⟩) H)
    (eh : ∀ y : D, H (e.coord ⟨y.val,l y.property⟩) = tupleValue A F y.val)
    (V : Opens (Cn n)) (f : Cn n → ℂ) (hf : HolomorphicOn f V)
    (x : D) (hx : tupleValue A F x.val ∈ V) :
    ∃ (W : Opens X) (h : W ≤ D) (s : Scalars A.ring W), x.val ∈ W ∧
      ∀ y : W, ∃ hy : tupleValue A F y.val ∈ V,
        germ A.ring.obj W y.val y.property s =
          e.proj ⟨y.val,l (h y.property)⟩ (pull (dh ⟨y.val,h y.property⟩)
            (eh ⟨y.val,h y.property⟩) (ambientGerm f V.isOpen hf _ hy)) := by
  let B : Opens (Cn m) := ⟨U ∩ H ⁻¹' (V : Set (Cn n)),
    d.continuousOn.isOpen_inter_preimage o V.isOpen⟩
  have hB : HolomorphicOn (f ∘ H) B := (holomorphicIff B.isOpen).mpr
    ((powerDifferentiable hf).comp (d.mono Set.inter_subset_left) fun _ hz => hz.2)
  obtain ⟨L,r,s,z,t⟩ := e.sections B _ hB ⟨x.val,l x.property⟩
    ⟨inside x,show H _ ∈ V by rw [eh x]; exact hx⟩
  let i := Opens.infLELeft L D
  refine ⟨L ⊓ D,inf_le_right,A.ring.obj.map i.op s,⟨z,x.property⟩,fun y => ?_⟩
  obtain ⟨b,g⟩ := t ⟨y.val,y.property.1⟩
  have p : tupleValue A F y.val ∈ V := by rw [← eh ⟨y.val,y.property.2⟩]; exact b.2
  exact ⟨p,(germ_res_apply A.ring.obj i _ _ s).trans g⟩

lemma localChart {W : Set X} (ow : IsOpen W) (x : X) (hx : x ∈ W)
    (hc : ContainsChart A x x (Finset.univ.image F))
    (emb : IsEmbedding (fun y : W => tupleValue A F y.val))
    (small : tupleValue A F x ∈ disk n) :
    ∃ e : AnalyticChart A.toLocalComplexSheaf n,
      x ∈ e.domain ∧ (∀ z ∈ e.ambient, ∀ j, ‖z j‖ < 1) ∧
      (e.domain : Set X) = W ∩ tupleValue A F ⁻¹' (e.ambient : Set (Cn n)) ∧
      (∀ y, e.coord y = tupleValue A F y.val) ∧
      ∀ (y : e.domain) (j : Fin n), ∃ g : germRing (e.coord y),
        g.val = ((fun z : Cn n => z j) : Germ (𝓝 (e.coord y)) ℂ) ∧
        e.proj y g = globalGerm A (F j) y.val := by
  obtain ⟨m,e,P,xe,dP,pe,pr⟩ := projection hc
  obtain ⟨U,H,oU,xU,ua,dH,extH⟩ := extend e ⟨x,xe⟩ ow hx F
  obtain ⟨O,oO,eqO⟩ := emb.isInducing.isOpen_iff.mp
    (e.domain.isOpen.preimage (continuous_subtype_val (p := fun x => x ∈ W)))
  let B : Opens (Cn n) := ⟨disk n ∩ O ∩ P ⁻¹' U,
    (diskOpen.inter oO).inter (oU.preimage dP.continuous)⟩
  let T := tupleValue A F
  have ct : Continuous T := continuous_pi fun j => cont (F j)
  let D : Opens X := ⟨W ∩ T ⁻¹' (B : Set (Cn n)),ow.inter (B.isOpen.preimage ct)⟩
  have l : D ≤ e.domain := by
    intro y hy
    change (⟨y,hy.1⟩ : W) ∈ Subtype.val ⁻¹' (e.domain : Set X)
    rw [← eqO]
    exact hy.2.1.2
  have xd : x ∈ D := by
    refine ⟨hx,⟨small,?_⟩,?_⟩
    · exact (Set.ext_iff.mp eqO (⟨x,hx⟩ : W)).mpr xe
    · change P (tupleValue A F x) ∈ U
      rw [pe ⟨x,xe⟩]
      exact xU
  let y' : D → e.domain := fun y => ⟨y.val,l y.property⟩
  have inside (y : D) : e.coord (y' y) ∈ U := by
    rw [← pe]; exact y.property.2.2
  choose dh eh hl using fun y : D => (extH (y' y) (inside y)).2
  have dp (y : D) : Near (T y.val) P := Eventually.of_forall dP
  let ep := fun y : D => pe (y' y)
  let R := fun y : D => pull (dh y) (eh y)
  let S := fun y : D => pull (dp y) (ep y)
  let v := fun y : D => e.proj (y' y)
  have sp (y : D) := splitKer (v y) (dh y) (eh y) (dp y) (ep y)
    (pr _ H _ _ _ _ (hl y))
  let J := Fin e.count ⊕ Fin n
  let E := (Fintype.equivFin J).symm
  let g : J → Cn n → ℂ := Sum.elim (fun i => e.eqn i ∘ P) (fun j z => z j - H (P z) j)
  have hg (i) : HolomorphicOn (g i) B := by
    apply (holomorphicIff B.isOpen).mpr
    cases i with
    | inl i =>
      exact (powerDifferentiable (e.holo i)).comp dP.differentiableOn (fun _ hz => ua hz.2)
    | inr j =>
      have d : DifferentiableOn ℂ (H ∘ P) B := dH.comp dP.differentiableOn fun _ hz => hz.2
      exact (show DifferentiableOn ℂ (fun z : Cn n => z j) B by fun_prop).sub
        (differentiableOn_pi.mp d j)
  have image : Set.range (fun y : D => T y.val) =
      {z | z ∈ B ∧ ∀ i, g (E i) z = 0} := by
    ext z
    constructor
    · rintro ⟨y,rfl⟩
      refine ⟨y.property.2,fun i => ?_⟩
      have yz := Set.ext_iff.mp e.image (e.coord (y' y)) |>.mp (Set.mem_range_self _)
      cases E i with
      | inl j =>
        change e.eqn j (P (T y.val)) = 0
        rw [show P (T y.val) = _ from ep y]
        exact yz.2 j
      | inr j =>
        change T y.val j - H (P (T y.val)) j = 0
        rw [show P (T y.val) = _ from ep y,eh y]
        exact sub_self _
    · rintro ⟨b,h⟩
      have hz (j : J) : g j z = 0 := by simpa using h (E.symm j)
      obtain ⟨y,hy⟩ := (Set.ext_iff.mp e.image (P z)).mpr
        ⟨ua b.2,fun i => hz (Sum.inl i)⟩
      obtain ⟨yw,_,he,_⟩ := extH y (hy.symm ▸ b.2)
      have ty : T y.val = z := by
        change tupleValue A F y.val = z
        rw [← he,hy]
        exact funext fun j => (sub_eq_zero.mp (hz (Sum.inr j))).symm
      exact ⟨⟨y.val,yw,show T y.val ∈ B by rw [ty]; exact b⟩,ty⟩
  have embedding : IsEmbedding (fun y : D => T y.val) := by
    let k : D → W := fun y => ⟨y.val,y.property.1⟩
    have ek : IsEmbedding k := IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _)
      continuous_subtype_val IsEmbedding.subtypeVal
    exact emb.comp ek
  have onto (y : D) : Function.Surjective ((v y).comp (R y)) := by
    intro t
    obtain ⟨w,rfl⟩ := e.onto (y' y) t
    exact ⟨S y w,(sp y).1 w⟩
  have kernel (y : D) (w : germRing (T y.val)) :
      v y (R y w) = 0 ↔ w ∈ Ideal.span (Set.range fun i =>
        ambientGerm (g (E i)) B.isOpen (hg (E i)) (T y.val) y.property.2) := by
    let s := fun i => ambientGerm (e.eqn i) e.ambient.isOpen (e.holo i)
      (e.coord (y' y)) (e.inside (y' y))
    let t := fun j => coord (T y.val) j - S y (R y (coord _ j))
    have eq : (fun i => ambientGerm (g (E i)) B.isOpen (hg (E i)) (T y.val) y.property.2) =
        (Sum.elim (S y ∘ s) t) ∘ E := by
      funext i
      change ambientGerm (g (E i)) _ (hg (E i)) _ _ = Sum.elim _ _ (E i)
      generalize E i = j
      cases j <;> exact Subtype.ext rfl
    rw [eq,E.surjective.range_comp]
    refine graphKernel (v y) (R y) (S y) s t (e.kernel _) (sp y).1 (sp y).2 ?_ w
    intro j
    unfold t
    rw [map_sub,map_sub]
    exact sub_eq_zero.mpr ((sp y).1 _).symm
  have constants (y : D) (c : ℂ) (w : germRing (T y.val))
      (hw : w.val = ((fun _ : Cn n => c) : Germ (𝓝 (T y.val)) ℂ)) :
      v y (R y w) = germ A.ring.obj D y.val y.property (A.scalar D c) := by
    have eq : (R y w).val = ((fun _ : Cn m => c) : Germ (𝓝 (e.coord (y' y))) ℂ) := by
      change w.val.compTendsto H ((dh y).tend (eh y)) = _
      rw [hw]
      rfl
    refine (e.constants (y' y) c _ eq).trans ?_
    rw [← A.natural (homOfLE l) c]
    exact (germ_res_apply A.ring.obj (homOfLE l) _ _ _).symm
  let chart : AnalyticChart A.toLocalComplexSheaf n :=
    { domain := D
      coord := fun y => T y.val
      embedding := embedding
      ambient := B
      count := Fintype.card J
      eqn := fun i => g (E i)
      holo := fun i => hg (E i)
      image := image
      inside := fun y => y.property.2
      proj := fun y => (v y).comp (R y)
      onto := onto
      kernel := kernel
      constants := constants
      sections := graphSections e D l oU dH inside dh eh }
  exact ⟨chart,xd,fun _ hz => hz.1.1,rfl,fun _ => rfl,fun y j => ⟨coord _ j,rfl,hl y j⟩⟩

theorem polyhedron : Expected.polyhedron.{u} := by
  intro X A st K U hk he ou ku
  letI := A.hausdorff
  letI := SpaceCharts.compactCharts A
  obtain ⟨L,c,k,l⟩ := exists_compact_between hk ou ku
  let V := interior L
  have vl : closure V ⊆ L := closure_minimal interior_subset c.isClosed
  have cv := c.of_isClosed_subset isClosed_closure vl
  obtain ⟨n,F,s,g,i,h⟩ := selectTuple st hk he cv (by simpa [V] using k)
  have ct : Continuous (tupleValue A F) := continuous_pi fun j => cont (F j)
  let W := V ∩ tupleValue A F ⁻¹' disk n
  have ow : IsOpen W := isOpen_interior.inter (diskOpen.preimage ct)
  obtain ⟨w,f,ef,emb,p⟩ := topologyPart isOpen_interior cv ct i g
  refine ⟨V,W,n,F,isOpen_interior,ow,fun x hx => ⟨k hx,fun j => s j x hx⟩,
    w,cv,vl.trans l,rfl,g,f,ef,emb,p,fun x hx => ?_⟩
  have E : IsEmbedding (fun y : W => tupleValue A F y.val) := by
    rw [show (fun y : W => tupleValue A F y.val) = Subtype.val ∘ f from
      funext fun y => (ef y).symm]
    exact IsEmbedding.subtypeVal.comp emb.isEmbedding
  exact localChart ow x hx (h x (subset_closure hx.1)) E hx.2

end FourVolumes.AN05.Polyhedron
