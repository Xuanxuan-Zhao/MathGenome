import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SideCancelProduct
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SideProductInterior
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SideProductGlue
import Mathlib.Tactic.Linarith

noncomputable section
namespace IndexGeometry.TOP08.SideMorse.Product
open JointTopology HandleData MorseData Set Topology SmoothManifolds Filter
universe u
variable {d : ℕ} {C : Region.{u} d} {H : Height C} {a c : ℝ}
  {g : C.W.X → ℝ} {S : Set C.W.X}

theorem continuousHeight (h : IsSmoothReal C.W.smooth g) : Continuous g :=
  continuous_iff_continuousAt.mpr fun x =>
    (continuous_apply (0 : Fin 1)).continuousAt.comp (h x).1

theorem fixedLevels (old : MapsTo H.h S (Ioo a c)) (new : MapsTo g S (Ioo a c))
    (eq : EqOn g H.h Sᶜ) :
    slab g a c = slab H.h a c ∧ level g a = level H.h a ∧ level g c = level H.h c := by
  have levels (t : ℝ) (ht : t ∉ Ioo a c) : level g t = level H.h t := by
    ext x
    change g x = t ↔ H.h x = t
    by_cases hx : x ∈ S
    · exact iff_of_false (fun e => ht (e ▸ new hx)) (fun e => ht (e ▸ old hx))
    · rw [eq hx]
  refine ⟨?_,levels a (by simp),levels c (by simp)⟩
  ext x
  change g x ∈ Icc a c ↔ H.h x ∈ Icc a c
  by_cases hx : x ∈ S
  · exact iff_of_true (Ioo_subset_Icc_self (new hx)) (Ioo_subset_Icc_self (old hx))
  · rw [eq hx]

private theorem margins {K : Set ℝ} (ac : a < c) (hk : IsCompact K) (sub : K ⊆ Ioo a c) :
    ∃ L R, a < L ∧ L < R ∧ R < c ∧ K ⊆ Ioo L R := by
  obtain ⟨m,am,mc⟩ := exists_between ac
  have h := hk.insert m
  have b : insert m K ⊆ Ioo a c := insert_subset ⟨am,mc⟩ sub
  obtain ⟨x,hx,low⟩ := h.exists_isMinOn (insert_nonempty _ _) continuousOn_id
  obtain ⟨y,hy,high⟩ := h.exists_isMaxOn (insert_nonempty _ _) continuousOn_id
  obtain ⟨L,aL,Lx⟩ := exists_between (b hx).1
  obtain ⟨R,yR,Rc⟩ := exists_between (b hy).2
  refine ⟨L,R,aL,Lx.trans_le (low hy) |>.trans yR,Rc,?_⟩
  intro t ht
  exact ⟨Lx.trans_le (low (mem_insert_of_mem _ ht)),lt_of_le_of_lt
    (high (mem_insert_of_mem _ ht)) yR⟩

/-- Simultaneous bounds for both heights ensure no point of the support can enter
an end slab from either direction. -/
theorem endBands (ac : a < c) (hk : IsCompact S)
    (old : MapsTo H.h S (Ioo a c)) (new : MapsTo g S (Ioo a c))
    (eq : EqOn g H.h Sᶜ) (smooth : IsSmoothReal C.W.smooth g) (reg : regular C g a c) :
    ∃ L R, a < L ∧ L < R ∧ R < c ∧
      regular C H.h a L ∧ regular C H.h R c ∧
      EqOn g H.h {x | H.h x ∉ Ioo L R ∨ g x ∉ Ioo L R} := by
  let := C.W.smooth.topologicalManifold.hausdorff
  have comp := (hk.image (continuousHeight H.morse.1)).union (hk.image (continuousHeight smooth))
  obtain ⟨L,R,aL,LR,Rc,b⟩ := margins ac comp (union_subset old.image_subset new.image_subset)
  have off (x : C.W.X) (hx : H.h x ∉ Ioo L R ∨ g x ∉ Ioo L R) : x ∉ S := by
    intro hs
    exact hx.elim (fun hn => hn (b (.inl (mem_image_of_mem _ hs))))
      (fun hn => hn (b (.inr (mem_image_of_mem _ hs))))
  have good (x : C.W.X) (hx : H.h x ∈ Icc a c) (ho : H.h x ∉ Ioo L R) :
      ¬ IsCritical C.W.smooth H.h x := by
    have hs := off x (.inl ho)
    have he : H.h =ᶠ[𝓝 x] g :=
      (hk.isClosed.isOpen_compl.eventually_mem hs).mono fun _ h => (eq h).symm
    intro crit
    refine reg x (show g x ∈ Icc a c by rw [eq hs]; exact hx) ?_
    obtain ⟨e,f,⟨he',hx',U,hU,hu,hf,ef⟩,zero⟩ := crit
    exact ⟨e,f,⟨he',hx',U,hU,hu,hf,ef.trans he⟩,zero⟩
  refine ⟨L,R,aL,LR,Rc,?_,?_,fun x h => eq (off x h)⟩
  · intro x hx
    change H.h x ∈ Icc a L at hx
    exact good x ⟨hx.1,hx.2.trans (LR.trans Rc).le⟩ (fun h => hx.2.not_gt h.1)
  · intro x hx
    change H.h x ∈ Icc R c at hx
    exact good x ⟨(aL.trans LR).le.trans hx.1,hx.2⟩ (fun h => hx.1.not_gt h.2)

abbrev Band (C : Region.{u} d) := Gluing.Band C
abbrev glueType : Prop := Gluing.glueType.{u}
abbrev interiorType : Prop := InteriorSpec.interiorType.{u}

theorem oldBand {l r t : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1) (ht : t ∈ Icc l r)
    (reg : regular C H.h l r)
    (same : ∀ x, H.h x ∈ Icc l r ∨ g x ∈ Icc l r → g x = H.h x) :
    Band C g (level H.h t) l r (fun z => H.flow.move z.1.val z.2.val) := by
  obtain ⟨travel,prod⟩ := H.flow.travel l r hl hr reg
  obtain ⟨emb,onto,plots⟩ := prod t ht
  refine ⟨emb,onto.trans ?_,plots,?_,H.width,?_⟩
  · ext x
    change H.h x ∈ Icc l r ↔ g x ∈ Icc l r
    exact ⟨fun h => (same x (.inl h)).symm ▸ h,fun h => (same x (.inr h)) ▸ h⟩
  · intro x u
    have hx : H.h x.val = t := x.property
    have he := (travel x.val (show H.h x.val ∈ Icc l r by rw [hx]; exact ht)
      u.val u.property).1
    exact (same _ (.inl (he.symm ▸ u.property))).trans he
  · intro p hp
    let s : unitInterval := ⟨t,hl.trans ht.1,ht.2.trans hr⟩
    refine ⟨⟨C.side (p,s),(H.side p hp s).1⟩,?_⟩
    intro u v huv
    change H.flow.move (C.side (p,s)) u.val = _
    rw [huv]
    exact (H.side p hp s).2.2 v

/-- The interior interval overlaps both regular end bands. The two gluings
leave the old parametrizations unchanged outside their respective overlaps. -/
theorem assemble (inside : interiorType.{u}) (glue : glueType.{u}) :
    cancelProductType.{u} := by
  intro d C H a c ha ac hc g S hk old new eq sm reg
  obtain ⟨L,R,aL,LR,Rc,low,high,same⟩ := endBands ac hk old new eq sm reg
  obtain ⟨l,al,lL⟩ := exists_between aL
  obtain ⟨r,Rr,rc⟩ := exists_between Rc
  have lr := lL.trans (LR.trans Rr)
  have disj : Disjoint (slab g l r) (boundary C.W.smooth) := by
    rw [← C.ends, ← H.bottom, ← H.top]
    apply disjoint_left.mpr
    intro x hx he
    change g x ∈ Icc l r at hx
    rcases he with zero | one
    · change H.h x = 0 at zero
      have h := same (x := x) (.inl (fun h => by linarith [h.1]))
      linarith [hx.1]
    · change H.h x = 1 at one
      have h := same (x := x) (.inl (fun h => by linarith [h.2]))
      linarith [hx.2]
  have sideG : ∃ w : Radius, ∀ p : C.S.X × Radius, p.2.val < w.val →
      ∀ v : unitInterval, g (C.side (p,v)) = v.val := by
    obtain ⟨w,hw⟩ := C.escape S hk
    refine ⟨min w H.width,fun p hp v => ?_⟩
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (show p.2.val < min w.val H.width.val from hp)
    exact (eq (hw (p,v) h₁)).trans (H.side p h₂ v).1
  obtain ⟨j,bj⟩ := inside (C := C) (ha.trans_lt al) lr (rc.trans_le hc) sm
    (fun x hx => reg x ⟨al.le.trans hx.1,hx.2.trans rc.le⟩) disj sideG
  have left := oldBand (H := H) (g := g) ha ((LR.trans Rc).le.trans hc)
    (left_mem_Icc.mpr aL.le) low (fun x hx => same (hx.imp
      (fun h h' => h.2.not_gt h'.1) (fun h h' => h.2.not_gt h'.1)))
  have right := oldBand (H := H) (g := g) (ha.trans (aL.trans LR).le) hc
    (right_mem_Icc.mpr Rc.le) high (fun x hx => same (hx.imp
      (fun h h' => h.1.not_gt h'.2) (fun h h' => h.1.not_gt h'.2)))
  have cg := continuousHeight sm
  obtain ⟨k,_,bk,_,base,_⟩ := glue cg ha al lL (LR.trans Rr) (rc.le.trans hc) _ _ left bj
  obtain ⟨m,F,⟨emb,onto,plots,time,side⟩,surj,start,finish⟩ :=
    glue cg ha (aL.trans LR) Rr rc hc _ _ bk right
  refine ⟨m,F,emb,onto.trans (fixedLevels old new eq).1,plots,surj,time,
    ⟨l,al,?_⟩,⟨r,rc,?_⟩,side⟩
  · intro x t ht
    let u : Icc a r := ⟨t.val,t.property.1,ht.trans lr.le⟩
    exact (start x t u rfl (ht.trans (lL.trans LR).le)).trans
      (base x u ⟨t.val,t.property.1,ht.trans lL.le⟩ rfl ht)
  · intro x t ht
    exact finish x t ⟨t.val,Rr.le.trans ht,t.property.2⟩ rfl ht

end IndexGeometry.TOP08.SideMorse.Product

namespace IndexGeometry.TOP08.SideMorse
universe u

/-- A regular replacement supported away from the ends gives a product with
the prescribed end germs and side parametrization. -/
theorem cancelProduct : cancelProductType.{u} :=
  Product.assemble Product.interiorBand Product.glueBands

end IndexGeometry.TOP08.SideMorse
