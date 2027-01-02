import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.BottSeamDisk
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EquivariantIndex

noncomputable section
namespace IndexGeometry.GEO12.Support.BottGridExcision
open Equivariant.Relative Set Psi.Summand
open scoped _root_.Manifold ContDiff Topology
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 400000

namespace Filling
open Equivariant Filter

variable {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {I : ModelWithCorners ℝ L H} {U : Manifold}
  [MulAction G U] [ContMDiffSMul I U.model ∞ G U]
  {D T : Psi.Summand U}
  {a : SummandAction (G := G) I D} {b : SummandAction (G := G) I T}

private lemma weighted {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℂ E] {A B : Set X} {f : X → E} {w : X → ℂ}
    (hw : Continuous w) (hf : ContinuousOn f (A ∩ B)) (ho : IsOpen B)
    (hz : ∀ x ∉ B, ∀ᶠ y in 𝓝 x, w y = 0) :
    ContinuousOn (fun x => w x • f x) A := by
  intro x hx
  by_cases h : x ∈ B
  · exact hw.continuousWithinAt.smul ((hf x ⟨hx,h⟩).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin _ (ho.mem_nhds h)))
  · apply (continuousWithinAt_const (b := (0 : E))).congr_of_eventuallyEq_of_mem _ hx
    filter_upwards [(hz x h).filter_mono nhdsWithin_le_nhds] with y hy
    simp [hy]

def ramp (r : ℝ) := max (2*r-1) 0
private lemma linear {A B C D : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C] [AddCommGroup D] [Module ℂ D]
    (l : C →ₗ[ℂ] D) (f g : B →ₗ[ℂ] C) (m : A →ₗ[ℂ] B) (z w : ℂ) :
    l.comp ((z • f + w • g).comp m) =
    z • l.comp (f.comp m) + w • l.comp (g.comp m) := by
  ext v
  simp


def fill (χ : U → ℝ) (s : ℝ → D.Symb T) (r : ℝ) : D.Symb T :=
  fun x ξ => ((1 - χ x : ℝ) : ℂ) • s r x ξ + ((χ x * ramp r : ℝ) : ℂ) • s 1 x ξ

lemma continuous {K : Set U} (hk : IsCompact K) {χ : U → ℝ}
    (hc : Continuous χ) (one : K ⊆ interior {x | χ x = 1})
    {s : ℝ → ℝ → D.Symb T} (hs : ContinuousSeam K s) :
    ContinuousSeam ∅ (fun t => fill χ (s t)) := by
  intro u v
  let X := ℝ × U × ℝ × (Fin U.dim → ℝ)
  let A : Set X := {z | z.1 ∈ Icc (0:ℝ) 1 ∧ z.2.1 ∈ operatorPatch D.B T.B u ∧
    Edge ∅ z.2.1 z.2.2.1 (cov u z.2.1 z.2.2.2)}
  let F := fun z : X => T.B.coord u z.2.1 (extendSym (s z.1 z.2.2.1) z.2.1
    (cov u z.2.1 z.2.2.2) ((D.B.coord u z.2.1).symm v))
  let P := fun z : X => (z.1,z.2.1,(1:ℝ),z.2.2.2)
  have hx : Continuous (fun z : X => z.2.1) := continuous_snd.fst
  have hr : Continuous (fun z : X => z.2.2.1) := continuous_snd.snd.fst
  have h₁ : ContinuousOn (fun z : X => ((1 - χ z.2.1 : ℝ) : ℂ) • F z) A := by
    apply weighted (B := {z : X | z.2.1 ∉ K})
      (Complex.continuous_ofReal.comp (continuous_const.sub (hc.comp hx))) _
      (hk.isClosed.isOpen_compl.preimage hx)
    · intro z hz
      have hz' : z.2.1 ∈ K := by simpa using hz
      filter_upwards [hx.continuousAt (isOpen_interior.mem_nhds (one hz'))] with y hy
      have eq : χ y.2.1 = 1 := show y.2.1 ∈ {x | χ x = 1} from interior_subset hy
      simp [eq]
    · apply (hs u v).mono
      exact fun z hz => ⟨hz.1.1,hz.1.2.1,hz.1.2.2.1,Or.inr hz.2,hz.1.2.2.2.2⟩
  have h₂ : ContinuousOn (fun z : X => ((χ z.2.1 * ramp z.2.2.1 : ℝ) : ℂ) • F (P z)) A := by
    have cr : Continuous ramp := by unfold ramp; fun_prop
    apply weighted (B := {z : X | 0 < z.2.2.1})
      (Complex.continuous_ofReal.comp ((hc.comp hx).mul (cr.comp hr))) _
      (isOpen_lt continuous_const hr)
    · intro z hz
      have hz' : z.2.2.1 < 1/2 := lt_of_le_of_lt (le_of_not_gt hz) (by norm_num)
      filter_upwards [hr.continuousAt (gt_mem_nhds hz')] with y hy
      have lt : y.2.2.1 < 1/2 := hy
      simp [ramp,max_eq_right (show 2*y.2.2.1-1 ≤ 0 by linarith)]
    · have cp : Continuous P := by unfold P; fun_prop
      apply (hs u v).comp cp.continuousOn
      exact fun z hz => ⟨hz.1.1,hz.1.2.1,⟨zero_le_one,le_rfl⟩,Or.inl rfl,
        Or.inr (hz.1.2.2.2.2.resolve_left (ne_of_gt hz.2))⟩
  apply (h₁.add h₂).congr
  intro z _
  simp [fill, F, P, extendSym]


lemma agree {C : Set U} {χ : U → ℝ} (zero : ∀ x ∉ C, χ x = 0)
    (s : ℝ → D.Symb T) {x r ξ} (he : Edge C x r ξ) :
    fill χ s r x ξ = s r x ξ := by
  rcases he.2.1 with rfl | h
  · have h1 : ramp 1 = 1 := by norm_num [ramp]
    rw [fill,h1,mul_one,← add_smul,← Complex.ofReal_add,sub_add_cancel,
      Complex.ofReal_one,one_smul]
  · simp [fill,zero x h]

variable {K C : Set U} {χ : U → ℝ}

lemma small_edge (one : K ⊆ interior {x | χ x = 1}) {x r ξ}
    (he : Edge (∅ : Set U) x r ξ) (h : χ x ≠ 1) : Edge K x r ξ :=
  ⟨he.1, Or.inr (fun hx => h (show x ∈ {x | χ x = 1} from interior_subset (one hx))),he.2.2⟩

lemma outer_edge {x r ξ} (he : Edge (∅ : Set U) x r ξ) (h : ramp r ≠ 0) :
    Edge K x 1 ξ := by
  refine ⟨⟨zero_le_one,le_rfl⟩,Or.inl rfl,Or.inr (he.2.2.resolve_left ?_)⟩
  rintro rfl
  exact h (by norm_num [ramp])

def build (hk : IsCompact K) (hc : Continuous χ) (one : K ⊆ interior {x | χ x = 1})
    (inv : ∀ (g : G) x, χ (g • x) = χ x)
    (hC : IsCompact C) (stable : ∀ g : G, ∀ x ∈ C, g • x ∈ C)
    (zero : ∀ x ∉ C, χ x = 0)
    (h : ℝ → Seam a b) (joint : ContinuousSeam K (fun t => (h t).s))
    (sub : ∀ t ∈ Icc (0:ℝ) 1, (h t).K ⊆ K) : Disk a b where
  C := C
  compact := hC
  stable := stable
  s t := fill χ (h t).s
  joint := continuous hk hc one joint
  iso := by
    intro t ht x r ξ he
    rw [agree zero _ he]
    apply (h t).iso
    apply he.mono
    refine (sub t ht).trans ?_
    intro y hy
    by_contra hn
    exact zero_ne_one ((zero y hn).symm.trans (show y ∈ {x | χ x = 1} from interior_subset (one hy)))
  rays := by
    intro t ht x r ξ he c hpos
    unfold fill
    congr 1
    · by_cases hc' : χ x = 1
      · simp [hc']
      rw [(h t).rays _ _ _ ((small_edge one he hc').mono (sub t ht)) c hpos]
    · by_cases hr : ramp r = 0
      · simp [hr]
      rw [(h t).rays _ _ _ (outer_edge he hr) c hpos]
  center := by
    intro t ht x ξ
    have h0 : ramp 0 = 0 := by norm_num [ramp]
    simp only [fill,h0,mul_zero,Complex.ofReal_zero,zero_smul,add_zero]
    by_cases hx : x ∈ K
    · have h1 : χ x = 1 := show x ∈ {x | χ x = 1} from interior_subset (one hx)
      simp [h1]
    rw [(h t).center x (mt (@sub t ht x) hx) ξ]
  invariant := by
    intro t ht g x r ξ he
    have eq : χ ((backMap I g).f x) = χ x := inv g⁻¹ x
    have lin : symbolOrbit a b (fill χ (h t).s r) g x ξ =
        ((1 - χ x : ℝ) : ℂ) • symbolOrbit a b ((h t).s r) g x ξ +
        ((χ x * ramp r : ℝ) : ℂ) • symbolOrbit a b ((h t).s 1) g x ξ := by
      simp only [Equivariant.symbolOrbit,fill,eq]
      exact linear _ _ _ _ _ _
    rw [lin,fill]
    congr 1
    · by_cases hx : χ x = 1
      · simp [hx]
      rw [(h t).invariant g _ _ _ ((small_edge one he hx).mono (sub t ht))]
    · by_cases hr : ramp r = 0
      · simp [hr]
      rw [(h t).invariant g _ _ _ (outer_edge he hr)]


section
variable [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G]
    [BoundarylessManifold U.model U] [LocallyCompactSpace U]

theorem path_disk {p q : Seam a b} (hp : Path p q) : ∃ F : Disk a b, Tracks F p q := by
  obtain ⟨K,hk,_,sp,sq,h,ch,sub,ends⟩ := hp
  obtain ⟨χ,C,reg,_,inv,one,hc,_,st,zero⟩ :=
    Equivariant.cutoff (G := G) I U.model K univ hk isOpen_univ (subset_univ _) (fun _ _ _ => mem_univ _)
  have hkc : K ⊆ C := by
    intro x hx
    by_contra hn
    exact zero_ne_one ((zero x hn).symm.trans (show x ∈ {x | χ x = 1} from interior_subset (one hx)))
  refine ⟨build hk reg.continuous one inv hc st zero h ch sub,sp.trans hkc,sq.trans hkc,?_⟩
  intro x r ξ he
  exact ⟨(agree zero _ he).trans (ends x r ξ (he.mono hkc)).1,
    (agree zero _ he).trans (ends x r ξ (he.mono hkc)).2⟩

theorem seam_disk (p : Seam a b) {W : Set U} (ho : IsOpen W) (hw : p.K ⊆ W)
    (st : ∀ g : G, ∀ x ∈ W, g • x ∈ W) :
    ∃ F : Disk a b, F.C ⊆ W ∧ p.K ⊆ F.C ∧
      ∀ t x r ξ, Edge F.C x r ξ → F.s t r x ξ = p.s r x ξ := by
  obtain ⟨χ,C,reg,_,inv,one,hc,sc,stable,zero⟩ :=
    Equivariant.cutoff (G := G) I U.model p.K W p.compact ho hw st
  refine ⟨build p.compact reg.continuous one inv hc stable zero (fun _ => p)
    p.continuous (fun _ _ => Subset.rfl),sc,?_,fun _ _ _ _ he => agree zero _ he⟩
  intro x hx
  by_contra hn
  exact zero_ne_one ((zero x hn).symm.trans (show x ∈ {x | χ x = 1} from interior_subset (one hx)))

end

def Disk.seam (F : Disk a b) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : Seam a b where
  K := F.C
  compact := F.compact
  stable := F.stable
  s := F.s t
  continuous := by
    intro u v
    apply (F.joint u v).comp (show Continuous (fun z : ℝ × U × ℝ × (Fin U.dim → ℝ) =>
      (t,z.2)) by fun_prop).continuousOn
    exact fun z hz => ⟨ht,hz.2.1,hz.2.2.mono (empty_subset _)⟩
  iso := F.iso t ht
  center := fun x _ => F.center t ht x
  rays := fun x r ξ he => F.rays t ht x r ξ (he.mono (empty_subset _))
  invariant := fun g x r ξ he => F.invariant t ht g x r ξ (he.mono (empty_subset _))

lemma path_of_edge {p q : Seam a b} (sub : p.K ⊆ q.K)
    (eq : ∀ x r ξ, Edge q.K x r ξ → q.s r x ξ = p.s r x ξ) : Path p q :=
  ⟨q.K,q.compact,q.stable,sub,Subset.rfl,fun _ => q,q.continuous,
    fun _ _ => Subset.rfl,fun x r ξ he => ⟨eq x r ξ he,rfl⟩⟩

section
open Excision
variable {M : Manifold} [MulAction G M] [ContMDiffSMul I M.model ∞ G M]
    {S R : Psi.Summand M} {c : SummandAction (G := G) I S} {e : SummandAction (G := G) I R}
    {p : Seam a b} {q : Seam c e} {i : D01_02.Inclusion U M}

def enlarge (E : Extension i p q) (p' : Seam a b) (q' : Seam c e)
    (sp : p.K ⊆ p'.K) (sw : p'.K ⊆ E.W) (im : q'.K = i.f '' p'.K)
    (ep : ∀ x r ξ, Edge p'.K x r ξ → p'.s r x ξ = p.s r x ξ)
    (eq : ∀ x r ξ, Edge q'.K x r ξ → q'.s r x ξ = q.s r x ξ) :
    Extension i p' q' where
  W := E.W
  opened := E.opened
  stable := E.stable
  core := sw
  image := im
  src := E.src
  dst := E.dst
  back := E.back
  retract := E.retract
  continuous := E.continuous
  equiv := E.equiv
  extra := E.extra
  regular := E.regular
  intertwine := E.intertwine
  target := E.target
  block := by
    intro x hx r ξ he v w
    have him : Edge q'.K (i.f x) r (push i x ξ) := by
      rw [im]
      refine ⟨he.1,he.2.1.imp_right ?_,he.2.2.imp_right ?_⟩
      · rintro hn ⟨y,hy,hyx⟩
        exact hn (i.embedding.injective hyx ▸ hy)
      · exact (map_ne_zero_iff _ (pushEquiv i x).injective).mpr
    rw [eq _ _ _ him,ep _ _ _ he]
    exact E.block x hx r ξ (he.mono sp) v w


/-- Filling on both sides with the same cutoff preserves the principal block.
The complementary block acquires the displayed scalar in the disk interior. -/
lemma filled_block (E : Extension i p q) (ψ : M → ℝ)
    (one : p.K ⊆ interior {x | ψ (i.f x) = 1}) (x : U) (hx : x ∈ E.W)
    (r : ℝ) (ξ : Cotangent U x) (he : Edge ∅ x r ξ)
    (v : D.fiber x) (w : LinearMap.ker (E.back x)) :
    fill ψ q.s r (i.f x) (push i x ξ) (E.src.f x v + w.val) =
    E.dst.f x (fill (ψ ∘ i.f) p.s r x ξ v) +
      (((1 - ψ (i.f x)) + ψ (i.f x) * ramp r : ℝ) : ℂ) • E.extra x w.val := by
  let z := E.src.f x v + w.val
  have part (t : ℝ) (c : ℝ) (h : c ≠ 0 → Edge p.K x t ξ) :
      (c : ℂ) • q.s t (i.f x) (push i x ξ) z =
        (c : ℂ) • E.dst.f x (p.s t x ξ v) + (c : ℂ) • E.extra x w.val := by
    by_cases hc : c = 0
    · simp [hc]
    unfold z
    rw [E.block x hx _ _ (h hc),smul_add]
  have fst := part r (1 - ψ (i.f x)) (fun hc =>
    small_edge (χ := ψ ∘ i.f) one he (fun h => hc (sub_eq_zero.mpr h.symm)))
  have snd := part 1 (ψ (i.f x) * ramp r) (fun hc => outer_edge he (right_ne_zero_of_mul hc))
  unfold z at fst snd
  simp only [fill,LinearMap.add_apply,LinearMap.smul_apply,Function.comp_apply,fst,snd]
  simp only [map_add,map_smul,Complex.ofReal_add,add_smul]
  abel

def complement (E : Extension i p q) (x : U) :=
  (E.extra x).comp (LinearMap.id - (E.src.f x).comp (E.back x))

lemma complement_apply (E : Extension i p q) (x : U) (hx : x ∈ E.W)
    (v : D.fiber x) (w : LinearMap.ker (E.back x)) :
    complement E x (E.src.f x v + w.val) = E.extra x w.val := by
  change E.extra x (_ - E.src.f x (E.back x _)) = _
  rw [map_add (E.back x),E.retract x hx v,show E.back x w.val = 0 from w.property,
    add_zero,LinearMap.id_apply,add_sub_cancel_left]

lemma corrected_block (E : Extension i p q) (ψ : M → ℝ)
    (one : p.K ⊆ interior {x | ψ (i.f x) = 1}) (x : U) (hx : x ∈ E.W)
    (r : ℝ) (ξ : Cotangent U x) (he : Edge ∅ x r ξ)
    (v : D.fiber x) (w : LinearMap.ker (E.back x)) :
    (fill ψ q.s r (i.f x) (push i x ξ) +
      ((ψ (i.f x) * (1 - ramp r) : ℝ) : ℂ) • complement E x) (E.src.f x v + w.val) =
    E.dst.f x (fill (ψ ∘ i.f) p.s r x ξ v) + E.extra x w.val := by
  rw [LinearMap.add_apply,LinearMap.smul_apply,filled_block E ψ one x hx r ξ he v w,
    complement_apply E x hx v w,add_assoc,← add_smul,← Complex.ofReal_add]
  rw [show 1 - ψ (i.f x) + ψ (i.f x) * ramp r + ψ (i.f x) * (1 - ramp r) = 1 by ring,
    Complex.ofReal_one,one_smul]

variable [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G]
    [BoundarylessManifold M.model M] [LocallyCompactSpace M]

theorem matched (E : Extension i p q) (hi : ∀ (g : G) x, i.f (g • x) = g • i.f x) :
    ∃ (F : Disk a b) (H : Disk c e) (ψ : M → ℝ),
      F.C ⊆ E.W ∧ H.C = i.f '' F.C ∧
      Tracks F p p ∧ Tracks H q q ∧
      (∀ t, F.s t = fill (ψ ∘ i.f) p.s) ∧ (∀ t, H.s t = fill ψ q.s) ∧
      p.K ⊆ interior {x | ψ (i.f x) = 1} ∧
      Continuous ψ ∧ (∀ g : G, ∀ x, ψ (g • x) = ψ x) ∧ (∀ x ∉ H.C, ψ x = 0) := by
  have hs : q.K ⊆ i.f '' E.W := E.image ▸ image_mono E.core
  have st : ∀ g : G, ∀ y ∈ i.f '' E.W, g • y ∈ i.f '' E.W := by
    rintro g _ ⟨x,hx,rfl⟩
    exact ⟨_,E.stable g x hx,hi g x⟩
  obtain ⟨ψ,B,reg,_,inv,one,hB,sB,stable,zero⟩ :=
    Equivariant.cutoff (G := G) I M.model q.K _ q.compact (i.embedding.isOpenMap _ E.opened) hs st
  have sub : q.K ⊆ B := by
    intro x hx
    by_contra hn
    exact zero_ne_one ((zero x hn).symm.trans (show x ∈ {x | ψ x = 1} from interior_subset (one hx)))
  have pre : p.K ⊆ i.f ⁻¹' q.K := by rw [E.image]; exact subset_preimage_image _ _
  have one' : p.K ⊆ interior {x | ψ (i.f x) = 1} := by
    apply (pre.trans (preimage_mono one)).trans
    exact interior_maximal (preimage_mono interior_subset)
      (isOpen_interior.preimage i.embedding.continuous)
  have br : B ⊆ range i.f := sB.trans (image_subset_range _ _)
  have hC := (i.embedding.isEmbedding.isInducing.isCompact_preimage_iff br).mpr hB
  have stable' : ∀ g : G, ∀ x ∈ i.f ⁻¹' B, g • x ∈ i.f ⁻¹' B := by
    intro g x hx
    change i.f (g • x) ∈ B
    rw [hi]
    exact stable g _ hx
  have inv' : ∀ g : G, ∀ x, (ψ ∘ i.f) (g • x) = (ψ ∘ i.f) x := by
    intro g x
    simp [hi,inv]
  have zero' : ∀ x ∉ i.f ⁻¹' B, (ψ ∘ i.f) x = 0 := fun x hx => zero _ hx
  have sc := pre.trans (preimage_mono sub)
  refine ⟨build p.compact (reg.continuous.comp i.embedding.continuous) one' inv' hC stable' zero'
    (fun _ => p) p.continuous (fun _ _ => Subset.rfl),
    build q.compact reg.continuous one inv hB stable zero (fun _ => q) q.continuous
      (fun _ _ => Subset.rfl), ψ,?_,(image_preimage_eq_of_subset br).symm,
    ⟨sc,sc,fun _ _ _ he => ⟨agree zero' _ he,agree zero' _ he⟩⟩,
    ⟨sub,sub,fun _ _ _ he => ⟨agree zero _ he,agree zero _ he⟩⟩,
    fun _ => rfl,fun _ => rfl,one',reg.continuous,inv,zero⟩
  intro x hx
  obtain ⟨y,hy,hyx⟩ := sB hx
  exact i.embedding.injective hyx ▸ hy

open Exterior Conjugation
lemma complement_cont (E : Extension i p q) (u v : M) (w : Exterior.V S.B.rank)
    (x : U) (hx : x ∈ E.W) (hu : i.f x ∈ S.B.patch u) (hv : i.f x ∈ R.B.patch v) :
    ContinuousAt (fun y => incl R v (i.f y)
      (complement E y (Exterior.proj S u (i.f y) w))) x := by
  let f : PatchMap i (identityBase U) E.W c a := ⟨E.back,E.continuous,E.equiv⟩
  let h : PatchMap (identityBase U) i E.W a c := ⟨E.src.f,E.src.continuous,E.src.equiv⟩
  have cp := PatchApprox.compCont f h E.opened u w x hx hu
  let L (y : U) := ((incl R v (i.f y)).comp
    ((E.extra y).comp (Exterior.proj S u (i.f y)))).toContinuousLinearMap
  have cl : ContinuousAt L x :=
    continuousAt_clm_apply.mpr fun z => (E.regular u v z).continuousAt
      ((E.opened.inter (((S.B.opened u).preimage i.embedding.continuous).inter
        ((R.B.opened v).preimage i.embedding.continuous))).mem_nhds ⟨hx,hu,hv⟩)
  apply ((cl.clm_apply (continuousAt_const (y := w))).sub
    (cl.clm_apply cp)).congr_of_eventuallyEq
  filter_upwards with y
  let z := Exterior.proj S u (i.f y) w
  let t := E.src.f y (E.back y z)
  change incl R v (i.f y) (E.extra y (z - t)) =
    incl R v (i.f y) (E.extra y z) -
    incl R v (i.f y) (E.extra y (Exterior.proj S u (i.f y) (incl S u (i.f y) t)))
  rw [retract,map_sub,map_sub]

lemma complement_equiv (E : Extension i p q) (g : G) (x : U) (hx : x ∈ E.W)
    (s : ∀ y, S.fiber y) (t : ∀ y, R.fiber y)
    (ht : ∀ y ∈ E.W, t (i.f y) = complement E y (s (i.f y))) :
    complement E x (c.act g (i.f x) (s _)) = e.act g (i.f x) (t _) := by
  let u (y : U) := E.back y (s (i.f y))
  obtain ⟨z,hz⟩ := Generators.sectionAt i (A := S) (fun y => E.src.f y (u y))
  have hv := E.intertwine g x hx (fun y => s y - z y) t (by
    intro y hy
    rw [ht y hy,hz]
    rfl)
  change E.extra x (_ - E.src.f x (E.back x _)) = _
  rw [E.equiv g x hx s u (fun _ _ => rfl),E.src.equiv g x hx u z (fun y _ => hz y)]
  rw [map_sub] at hv
  exact hv

def correction (E : Extension i p q) (ψ : M → ℝ) :=
  i.zeroExtend (V := fun y => S.fiber y →ₗ[ℂ] R.fiber y)
    (fun x => (ψ (i.f x) : ℂ) • complement E x)

lemma on_image (E : Extension i p q) (ψ : M → ℝ) (x : U) :
    correction E ψ (i.f x) = (ψ (i.f x) : ℂ) • complement E x :=
  i.zeroExtend_apply _ x

lemma off_image (E : Extension i p q) {ψ : M → ℝ} {B : Set M}
    (zero : ∀ y ∉ B, ψ y = 0) (y : M) (hy : y ∉ B) : correction E ψ y = 0 := by
  by_cases h : y ∈ range i.f
  · obtain ⟨x,rfl⟩ := h
    rw [on_image,zero _ hy,Complex.ofReal_zero,zero_smul]
  exact i.zeroExtend_off _ h

lemma correction_cont (E : Extension i p q) {ψ : M → ℝ} {B : Set M}
    (hb : IsCompact B) (sub : B ⊆ i.f '' E.W) (hψ : Continuous ψ)
    (zero : ∀ y ∉ B, ψ y = 0) (u v : M) (w : Exterior.V S.B.rank)
    (y : M) (hu : y ∈ S.B.patch u) (hv : y ∈ R.B.patch v) :
    ContinuousAt (fun z => incl R v z (correction E ψ z (Exterior.proj S u z w))) y := by
  by_cases h : y ∈ B
  · obtain ⟨x,hx,rfl⟩ := sub h
    have cp := complement_cont E u v w x hx hu hv
    have hc := (Complex.continuous_ofReal.comp (hψ.comp i.embedding.continuous)).continuousAt.smul cp
    rw [ContinuousAt,← i.embedding.map_nhds_eq x,tendsto_map'_iff]
    apply hc.congr_of_eventuallyEq
    filter_upwards with t
    simp only [Function.comp_apply,on_image,LinearMap.smul_apply,map_smul]
    rfl
  · apply (continuousAt_const (y := (0 : Exterior.V R.B.rank))).congr_of_eventuallyEq
    filter_upwards [hb.isClosed.isOpen_compl.mem_nhds h] with t ht
    simp [off_image E zero t ht]


lemma correction_equiv (E : Extension i p q) (hi : ∀ (g : G) x, i.f (g • x) = g • i.f x)
    {ψ : M → ℝ} {B : Set M} (sub : B ⊆ i.f '' E.W) (inv : ∀ g : G, ∀ x, ψ (g • x) = ψ x)
    (zero : ∀ y ∉ B, ψ y = 0) (g : G) (y : M) (v : S.fiber (g⁻¹ • y)) :
    correction E ψ y (c.act g y v) = e.act g y (correction E ψ _ v) := by
  classical
  by_cases h : y ∈ i.f '' E.W
  · obtain ⟨x,hx,rfl⟩ := h
    let s : ∀ z, S.fiber z := fun z =>
      if r : g⁻¹ • i.f x = z then moveFiber S r v else 0
    have hs : s (g⁻¹ • i.f x) = v := by simp [s,moveFiber]
    obtain ⟨t,ht⟩ := Generators.sectionAt i (A := R) (fun z => complement E z (s (i.f z)))
    have eq : correction E ψ (g⁻¹ • i.f x) (s _) = (ψ (i.f x) : ℂ) • t (g⁻¹ • i.f x) := by
      rw [← hi,on_image,ht,LinearMap.smul_apply,show ψ (i.f (g⁻¹ • x)) = ψ (i.f x) by rw [hi,inv]]
    rw [← hs,eq,on_image,LinearMap.smul_apply,complement_equiv E g x hx s t (fun y _ => ht y),
      map_smul]
  · have h' : g⁻¹ • y ∉ i.f '' E.W := by
      rintro ⟨x,hx,ex⟩
      exact h ⟨_,E.stable g x hx,by rw [hi,ex,smul_inv_smul]⟩
    rw [off_image E zero y (mt (@sub y) h),off_image E zero _ (mt (@sub _) h')]
    simp

def adjust (H : Disk c e) (Z : ∀ y, S.fiber y →ₗ[ℂ] R.fiber y)
    (hc : ∀ u w y, y ∈ S.B.patch u → y ∈ R.B.patch u →
      ContinuousAt (fun z => incl R u z (Z z (Exterior.proj S u z w))) y)
    (he : ∀ (g : G) y v, Z y (c.act g y v) = e.act g y (Z _ v))
    (hz : ∀ y ∉ H.C, Z y = 0) : Disk c e where
  C := H.C
  compact := H.compact
  stable := H.stable
  s t r y ξ := H.s t r y ξ + ((1 - ramp r : ℝ) : ℂ) • Z y
  joint := by
    intro u w z h
    have cz := (hc u w z.2.1 h.2.1.1.2 h.2.1.2).comp (x := z) (f := fun t : ℝ × M × ℝ × (Fin M.dim → ℝ) => t.2.1)
      (show Continuous (fun t : ℝ × M × ℝ × (Fin M.dim → ℝ) => t.2.1) from continuous_snd.fst).continuousAt
    have cr : Continuous (fun z : ℝ × M × ℝ × (Fin M.dim → ℝ) =>
        ((1 - ramp z.2.2.1 : ℝ) : ℂ)) := by unfold ramp; fun_prop
    apply ((H.joint u w z h).add (cr.continuousAt.smul cz).continuousWithinAt).congr_of_eventuallyEq_of_mem _ h
    filter_upwards with t
    simp only [extendSym,LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,
      map_add,map_smul,Pi.smul_apply,Function.comp_apply]
    rfl
  iso := by
    intro t ht y r ξ h
    have vanish : ((1 - ramp r : ℝ) : ℂ) • Z y = 0 := by
      rcases h.2.1 with rfl | hy
      · norm_num [ramp]
      · rw [hz y hy,smul_zero]
    rw [vanish,add_zero]
    exact H.iso t ht y r ξ h
  rays := by
    intro t ht y r ξ h s hs
    rw [H.rays t ht y r ξ h s hs]
  center := by
    intro t ht y ξ
    rw [H.center t ht y ξ]
  invariant := by
    intro t ht g y r ξ h
    apply LinearMap.ext
    intro v
    let w := inverseAct c g y v
    let z := ((1 - ramp r : ℝ) : ℂ)
    change e.act g y ((H.s t r _ (push (backMap I g) y ξ) + z • Z ((backMap I g).f y)) w) =
      (H.s t r y ξ + z • Z y) v
    let u : R.fiber (g⁻¹ • y) := H.s t r _ (push (backMap I g) y ξ) w
    change e.act g y (u + z • Z (g⁻¹ • y) w) =
      H.s t r y ξ v + z • Z y v
    rw [map_add,map_smul,← he g y w,show c.act g y w = v from Control.act_inverseAct c g y v]
    exact congrArg (fun u => u + z • Z y v) (LinearMap.congr_fun (H.invariant t ht g y r ξ h) v)

theorem compatible_disk (E : Extension i p q) (hi : ∀ (g : G) x, i.f (g • x) = g • i.f x) :
    ∃ (F : Disk a b) (H : Disk c e), F.C ⊆ E.W ∧ H.C = i.f '' F.C ∧
      Tracks F p p ∧ Tracks H q q ∧
      ∀ t x, x ∈ E.W → ∀ r ξ, Edge ∅ x r ξ → ∀ v (w : LinearMap.ker (E.back x)),
        H.s t r (i.f x) (push i x ξ) (E.src.f x v + w.val) =
          E.dst.f x (F.s t r x ξ v) + E.extra x w.val := by
  obtain ⟨F,H,ψ,sub,im,fp,hq,hF,hH,one,hψ,inv,zero⟩ := matched E hi
  have hb : H.C ⊆ i.f '' E.W := im.symm ▸ image_mono sub
  let Z := correction E ψ
  have hz : ∀ y ∉ H.C, Z y = 0 := off_image E zero
  let J := adjust H Z (fun u => correction_cont E H.compact hb hψ zero u u)
    (correction_equiv E hi hb inv zero) hz
  have eq (t : ℝ) (y r ξ) (he : Edge H.C y r ξ) : J.s t r y ξ = H.s t r y ξ := by
    change H.s t r y ξ + ((1 - ramp r : ℝ) : ℂ) • Z y = _
    rcases he.2.1 with rfl | hy
    · norm_num [ramp]
    · rw [hz y hy,smul_zero,add_zero]
  refine ⟨F,J,sub,im,fp,⟨hq.1,hq.2.1,fun y r ξ he =>
    ⟨(eq 0 y r ξ he).trans (hq.2.2 y r ξ he).1,(eq 1 y r ξ he).trans (hq.2.2 y r ξ he).2⟩⟩,?_⟩
  intro t x hx r ξ he v w
  change (H.s t r (i.f x) (push i x ξ) +
    ((1 - ramp r : ℝ) : ℂ) • correction E ψ (i.f x)) _ = _
  rw [hH,hF,on_image,smul_smul,← Complex.ofReal_mul,mul_comm (1 - ramp r)]
  exact corrected_block E ψ one x hx r ξ he v w
end
end Filling
end IndexGeometry.GEO12.Support.BottGridExcision
