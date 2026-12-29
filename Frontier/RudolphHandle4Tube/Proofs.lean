module

public import Frontier.RudolphHandle4Tube.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphPageH1 Frontier.RudolphSingular Frontier.RudolphHandlePeriods
  Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphMonodromy
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphBookGlue
  Frontier.RudolphBookScale Frontier.RudolphBookActual Frontier.RudolphSeamPaths
open scoped unitInterval Classical

namespace Frontier.RudolphHandle4Tube

open Frontier.RudolphCapCycle Frontier.RudolphCircle Frontier.RudolphBookSatellite
  Frontier.RudolphHandle4Rim Frontier.RudolphHandle4Wind FreeAddCommGroup Set
variable {T : Chart} {r : ℝ}

theorem ring (h : Tube T r) :
    ∃ f : E → E, ContinuousOn f (outside T r ∪ T '' half r) ∧
      (∀ y ∈ outside T r, f y = y) ∧
      ∀ y ∈ outside T r ∪ T '' half r, f y ∈ outside T r := by
  have hp := h.pos
  let f (y : E) := if y ∈ T '' half r then
    T (snap r (Function.invFunOn T (solid r) y)) else y
  have on (x) (hx : x ∈ half r) : f (T x) = T (snap r x) := by
    unfold f
    rw [ite_eq_left (show T x ∈ T '' half r from ⟨x,hx,rfl⟩),
      h.inj.leftInvOn_invFunOn hx.1]
  have fixed (y) (hy : y ∈ outside T r) : f y = y := by
    by_cases q : y ∈ T '' half r
    · obtain ⟨x,hx,rfl⟩ := q
      rw [on x hx]
      have hx' := (rim h hx.1).mp hy
      have nz := norm_pos_iff.mp (hx'.symm ▸ hp : 0 < ‖x.2‖)
      have eq : snap r x = x := by
        refine Prod.ext rfl ?_
        change (r:ℂ) * (direction x.2:ℂ) = x.2
        rw [direction_val nz,hx',mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')]
      rw [eq]
    exact ite_eq_right q
  have rc (x) : ‖(snap r x).2‖ = r := by simp [snap,Real.norm_of_nonneg hp.le]
  have cm : IsCompact (half r) := (solid_compact r).inter_right
    (isClosed_le continuous_const continuous_snd.norm)
  have ct : ContinuousOn T (half r) := h.cont.mono inter_subset_left
  have c0 : ContinuousOn f (outside T r) := continuousOn_id.congr fixed
  have c1 : ContinuousOn f (T '' half r) := by
    let _ : CompactSpace ↥(half r) := isCompact_iff_compactSpace.mp cm
    let g : ↥(half r) → ↥(T '' half r) := fun x => ⟨T x.val,x.val,x.property,rfl⟩
    have cg : Continuous g := (continuousOn_iff_continuous_domRestrict.mp ct).subtype_mk _
    have sur : Function.Surjective g := by
      rintro ⟨_,x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
    have cs : Continuous (fun x : ↥(half r) => snap r x.val) := by
      have nz (x : ↥(half r)) : x.val.2 ≠ 0 :=
        norm_pos_iff.mp ((half_pos hp).trans_le x.property.2)
      exact continuous_subtype_val.fst.prodMk
        (continuous_const.mul ((direction_cont (by fun_prop) nz).subtype_val))
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply (cg.isClosedMap.isQuotientMap cg sur).continuous_iff.mpr
    exact (h.cont.comp_continuous cs (fun x => (rc _).le)).congr (fun x => (on _ x.property).symm)
  refine ⟨f,c0.union_of_isClosed c1 h.compact.isClosed (cm.image_of_continuousOn ct).isClosed,fixed,?_⟩
  rintro y (hy|⟨x,hx,rfl⟩)
  · rwa [fixed _ hy]
  rw [on _ hx]
  exact (rim h (rc x).le).mpr (rc x)

theorem tube : Tube_Stmt := by
  intro T r h
  have hp := h.pos
  let Y := outside T r
  let i : C(↥Y,↥sphere3) := ⟨fun x => ⟨x.val,x.property.1⟩,by fun_prop⟩
  let _ : CompactSpace ↥Y := isCompact_iff_compactSpace.mp h.compact
  let U := {x : ↥sphere3 | x.val ∉ T '' solid (r/2)}
  have sub : solid (r/2) ⊆ solid r := fun _ hx => le_trans hx (by linarith : r/2 ≤ r)
  have op : IsOpen U := ((solid_compact _).image_of_continuousOn
    (h.cont.mono sub)).isClosed.isOpen_compl.preimage continuous_subtype_val
  have m (x : ↥Y) : i x ∈ U := by
    rintro ⟨a,ha,e⟩
    exact x.property.2 ⟨a,lt_of_le_of_lt ha (by linarith : r/2 < r),e⟩
  obtain ⟨f,cf,fixed,good⟩ := ring h
  have inside (x : ↥U) : x.val.val ∈ outside T r ∪ T '' half r := by
    by_cases e : x.val.val ∈ T '' {u | ‖u.2‖ < r}
    · obtain ⟨y,hy,hxy⟩ := e
      refine Or.inr ⟨y,⟨show ‖y.2‖ ≤ r from le_of_lt hy,?_⟩,hxy⟩
      change r/2 ≤ ‖y.2‖
      exact le_of_not_gt fun k => x.property ⟨y,show ‖y.2‖ ≤ r/2 from k.le,hxy⟩
    exact Or.inl ⟨x.val.property,e⟩
  let p : C(↥U,↥Y) := ⟨fun x => ⟨f x.val.val,good _ (inside x)⟩,
    (cf.comp_continuous (by fun_prop) inside).subtype_mk _⟩
  have fix (x : ↥Y) : p ⟨i x,m x⟩ = x := Subtype.ext (fixed _ x.property)
  have center : ((1,0):Point) ∈ solid (r/2) := by simp [solid,(half_pos hp).le]
  let z : ↥sphere3 := ⟨_,h.round (sub center)⟩
  have away (x : ↥sphere3) (e : x.val ∈ T '' solid (r/2)) : x ∉ range i := by
    rintro ⟨y,rfl⟩
    exact m y e
  apply RudolphAvoid.escape _ i U op m p fix z (away _ ⟨_,center,rfl⟩)
  intro y hy
  have e : y.val ∈ T '' solid (r/2) := by by_contra bad; exact hy bad
  obtain ⟨u,hu,he⟩ := e
  let a := PathConnectedSpace.somePath (1:Circle) u.1
  let k (t : I) := (a t,(t:ℝ) • u.2)
  have mem (t : I) : k t ∈ solid (r/2) := by
    change ‖(t:ℝ) • u.2‖ ≤ r/2
    rw [norm_smul,Real.norm_of_nonneg t.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans hu
  let v : C(I,↥sphere3) := ⟨fun t => ⟨T (k t),h.round (sub (mem t))⟩,
    (h.cont.comp_continuous (by unfold k; fun_prop) (fun t => sub (mem t))).subtype_mk _⟩
  refine ⟨⟨v,Subtype.ext (by simp [v,k,z]),Subtype.ext (by simp [v,k,he])⟩,?_⟩
  exact fun t => away (v t) ⟨_,mem t,rfl⟩

theorem fills : Fill_Stmt := by
  intro T r h b D mark v a ha
  obtain ⟨w,hw⟩ := longitude h (tube h) mark v a ha
  refine ⟨⟨w,hw⟩,?_⟩
  intro Y _ i
  exact ⟨push₂ i w,by rw [natural₂,hw];rfl⟩

end Frontier.RudolphHandle4Tube
end
